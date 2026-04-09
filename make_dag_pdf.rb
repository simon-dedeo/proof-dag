# make_dag_pdf.rb
# Renders proof-term DAGs as PDFs using Graphviz + Prawn.
#
# make_dag_pdf        — side-by-side comparison of two theorems
# make_single_dag_pdf — one theorem, full-page width (useful for unfolded terms)
#
# Both accept:
#   name_map: { 'Full.Lean.Name' => 'Display Label', ... }
#     Any const whose full name is a key in name_map gets a blue "proof" box
#     and the mapped string as its label.  Everything else is a grey "machinery" box.
#   unfold:   ['Full.Lean.Name', ...]   — passed through to lean_expr_dag

require 'json'
require 'open3'
require 'prawn'
require 'prawn-svg'
Prawn::Fonts::AFM.hide_m17n_warning = true
require_relative 'lean_expr_dag'

# ---------------------------------------------------------------------------
# DOT label + style
# ---------------------------------------------------------------------------

HYGIENIC_RE = /\._@\.|_hyg\.|_hygCtx\./

def clean_binder(name)
  # Lean generates hygienic binder names like x._@.Analysis.SucEven.246._hygCtx._hyg.22
  # These carry no human-meaningful information — show just "_" for them.
  name =~ HYGIENIC_RE ? '_' : name
end

def node_dot_label(node, name_map)
  case node['kind']
  when 'const'
    name_map[node['name']] || node['name'].split('.').last
  when 'app'
    arity = node['arity'] || (node['children']&.size || 1) - 1
    arity > 1 ? "@#{arity}" : '@'
  when 'lam'
    binders = node['binders'] || [{'name' => node['binder']}]
    names = binders.map { |b| clean_binder(b['name']) }.join(' ')
    "F #{names}"
  when 'forall'
    binders = node['binders'] || [{'name' => node['binder']}]
    names = binders.map { |b| clean_binder(b['name']) }.join(' ')
    "forAll #{names}"
  when 'impl', 'forallE'   # forallE = legacy fallback
    n = (node['binders'] || []).size
    n > 1 ? "-> (x#{n})" : '->'
  when 'letE'
    "let #{node['binder']}"
  when 'bvar'
    tl = node['type_label']
    tl && !tl.empty? ? tl : "var[#{node['bvar_idx']}]"
  when 'sort'
    "Sort #{node['level']}"
  when 'lit'
    node['value'].to_s
  else
    node['kind']
  end
end

def node_dot_attrs(node, name_map, is_shared, is_root)
  kind = node['kind']
  name = node['name'] || ''

  attrs = case kind
  when 'const'
    if name_map.key?(name)
      { shape: 'box', style: 'filled,rounded', fillcolor: '#4a90d9',
        fontcolor: 'white', fontsize: 11, fontname: 'Helvetica-Bold' }
    else
      { shape: 'box', style: 'filled', fillcolor: '#d8dee9',
        fontcolor: '#3b4252', fontsize: 9, fontname: 'Helvetica' }
    end
  when 'app'
    { shape: 'circle', style: 'filled', fillcolor: '#e8e8e8',
      fontcolor: '#666666', fontsize: 8, fontname: 'Helvetica',
      width: 0.28, height: 0.28, fixedsize: true }
  when 'lam', 'letE'
    { shape: 'ellipse', style: 'filled', fillcolor: '#c8e6c9',
      fontcolor: '#1b5e20', fontsize: 9, fontname: 'Helvetica-Oblique' }
  when 'forall'
    { shape: 'ellipse', style: 'filled', fillcolor: '#c8e6c9',
      fontcolor: '#1b5e20', fontsize: 9, fontname: 'Helvetica-Oblique' }
  when 'impl', 'forallE'
    { shape: 'ellipse', style: 'filled', fillcolor: '#e8d5f5',
      fontcolor: '#5b2d8e', fontsize: 9, fontname: 'Helvetica-Oblique' }
  when 'bvar'
    if node['is_arg']
      { shape: 'ellipse', style: 'filled', fillcolor: '#ff4444',
        fontcolor: 'white', fontsize: 9, fontname: 'Helvetica-Bold' }
    else
      { shape: 'ellipse', style: 'filled', fillcolor: '#ffb347',
        fontcolor: '#333333', fontsize: 9, fontname: 'Helvetica' }
    end
  when 'lit'
    { shape: 'box', style: 'filled,rounded', fillcolor: '#f9c74f',
      fontcolor: '#333333', fontsize: 12, fontname: 'Helvetica-Bold' }
  else
    { shape: 'ellipse', style: 'filled', fillcolor: '#e0e0e0',
      fontsize: 9, fontname: 'Helvetica' }
  end

  if is_shared
    attrs[:penwidth] = 2.5
    attrs[:color]    = '#e07b00'
  end

  if is_root
    attrs[:penwidth] = 3
    attrs[:color]    = '#222222'
    attrs[:style]   += ',bold'
  end

  attrs
end

def attrs_to_dot(attrs)
  attrs.map { |k, v|
    val = v.is_a?(String) ? v.inspect : v.to_s
    "#{k}=#{val}"
  }.join(', ')
end

def dag_to_dot(prefix, nodes, root_id, title, name_map)
  all_child_refs = nodes.flat_map { |n| n['children'] || [] }
  shared_ids     = all_child_refs.tally.select { |_, c| c > 1 }.keys.to_set

  lines = []
  lines << "digraph #{prefix} {"
  lines << "  graph [label=#{title.inspect}, labelloc=t, fontsize=12,"
  lines << "         fontname=\"Helvetica-Bold\", bgcolor=\"#fafafa\","
  lines << "         pad=0.4, nodesep=0.35, ranksep=0.55];"
  lines << "  node  [fontname=\"Helvetica\"];"
  lines << "  edge  [arrowsize=0.7, color=\"#555555\"];"
  lines << ""

  nodes.each do |n|
    id    = "#{prefix}_#{n['id']}"
    label = node_dot_label(n, name_map)
    attrs = node_dot_attrs(n, name_map, shared_ids.include?(n['id']), n['id'] == root_id)
    lines << "  #{id} [label=#{label.inspect}, #{attrs_to_dot(attrs)}];"
  end
  lines << ""

  nodes.each do |n|
    pid = "#{prefix}_#{n['id']}"
    (n['children'] || []).each_with_index do |cid, i|
      # For app nodes: children[0] is the function (solid), the rest are arguments (dashed).
      # For all other node kinds every child edge is dashed (type/body/etc).
      edge_style = (n['kind'] == 'app' && i == 0) ? 'style=solid' : 'style=dashed'
      lines << "  #{pid} -> #{prefix}_#{cid} [#{edge_style}];"
    end
  end

  lines << "}"
  lines.join("\n")
end

# ---------------------------------------------------------------------------
# SVG rendering
# ---------------------------------------------------------------------------

def render_dot_to_svg(dot_src)
  stdout, stderr, status = Open3.capture3('dot', '-Tsvg', stdin_data: dot_src)
  raise "Graphviz failed: #{stderr}" unless status.success?
  stdout
end

def parse_svg_dimensions(svg)
  if svg =~ /width="([\d.]+)pt"\s+height="([\d.]+)pt"/
    [$1.to_f, $2.to_f]
  elsif svg =~ /width="([\d.]+)"\s+height="([\d.]+)"/
    [$1.to_f, $2.to_f]
  else
    [400.0, 600.0]
  end
end

# ---------------------------------------------------------------------------
# Legend
# ---------------------------------------------------------------------------

def draw_legend(pdf, x, y, name_map)
  items = [
    { color: '#4a90d9', border: nil,       text: "Named proof component (#{name_map.values.join(', ')})" },
    { color: '#d8dee9', border: nil,       text: 'Internal machinery (unnamed consts, constructors)' },
    { color: '#c8e6c9', border: nil,       text: 'Binder  (F = fun,  forAll = universal,  let)' },
    { color: '#e8d5f5', border: nil,       text: 'Implication  (->) — anonymous forall, body ignores variable' },
    { color: '#e8e8e8', border: nil,       text: 'Application node  (@)  — solid edge: function;  dashed: argument' },
    { color: '#ff4444', border: nil,       text: 'Theorem argument variable (red)' },
    { color: '#ffb347', border: nil,       text: 'Internal bound variable (orange)' },
    { color: nil,       border: '#e07b00', text: 'Orange border = node referenced >1 time (DAG sharing)' },
  ]

  swatch = 11
  gap    = 5
  pdf.font 'Helvetica', size: 7.5

  items.each do |item|
    if item[:color]
      pdf.fill_color item[:color].gsub('#', '')
      pdf.fill_rectangle [x, y], swatch, swatch
      pdf.stroke_color '888888'
      pdf.line_width 0.5
      pdf.stroke_rectangle [x, y], swatch, swatch
    else
      pdf.stroke_color item[:border].gsub('#', '')
      pdf.line_width 2
      pdf.stroke_rectangle [x, y], swatch, swatch
      pdf.line_width 1
    end
    pdf.fill_color '222222'
    pdf.draw_text item[:text], at: [x + swatch + gap, y - 8], size: 7.5
    y -= swatch + 4
  end
end

# ---------------------------------------------------------------------------
# Side-by-side comparison PDF
# ---------------------------------------------------------------------------

def make_dag_pdf(repo_path, output_path, opts = {})
  import_mods = Array(opts[:import])
  raise ArgumentError, "pass :import => ['Module']" if import_mods.empty?
  theorem_a  = opts.fetch(:theorem_a)
  theorem_b  = opts.fetch(:theorem_b)
  title_a    = opts[:title_a] || theorem_a.split('.').last
  title_b    = opts[:title_b] || theorem_b.split('.').last
  heading    = opts[:heading] || 'Elaborated proof-term DAGs'
  name_map   = opts[:name_map] || {}
  unfold_a   = opts[:unfold_a] || []
  unfold_b   = opts[:unfold_b] || []

  $stderr.puts "Starting Lean server…"
  srv    = start_dag_server(repo_path, import_mods)
  data_a = extract_dag_from_server(srv, theorem_a, unfold: unfold_a)
  data_b = extract_dag_from_server(srv, theorem_b, unfold: unfold_b)
  stop_dag_server(srv)
  $stderr.puts "DAGs extracted: #{data_a['node_count']} and #{data_b['node_count']} nodes."

  svg_a = render_dot_to_svg(dag_to_dot('a', data_a['nodes'], data_a['root_id'], title_a, name_map))
  svg_b = render_dot_to_svg(dag_to_dot('b', data_b['nodes'], data_b['root_id'], title_b, name_map))
  wa, ha = parse_svg_dimensions(svg_a)
  wb, hb = parse_svg_dimensions(svg_b)

  page_w = 1190.0; page_h = 842.0; margin = 36.0
  header_h = 52.0; footer_h = 86.0
  graph_h = page_h - margin * 2 - header_h - footer_h
  graph_w = (page_w - margin * 2 - 20) / 2.0

  rw_a, rh_a = scale_to_fit(wa, ha, graph_w, graph_h)
  rw_b, rh_b = scale_to_fit(wb, hb, graph_w, graph_h)

  Prawn::Document.generate(output_path, page_size: [page_w, page_h], margin: margin) do |pdf|
    bw = pdf.bounds.width
    bh = pdf.bounds.height

    pdf.font('Helvetica', style: :bold) { pdf.text_box heading, at: [0, bh], width: bw, height: 24, align: :center, size: 15, valign: :center }
    pdf.font('Helvetica') { pdf.text_box "Post-order nodes.  Solid edge = function;  dashed = argument.  Orange border = shared (DAG).", at: [0, bh - 26], width: bw, height: 14, align: :center, size: 8 }

    graph_top = bh - header_h

    pdf.svg svg_a, at: [centre_offset(rw_a, graph_w), graph_top - (graph_h - rh_a) / 2.0], width: rw_a
    pdf.svg svg_b, at: [graph_w + 20 + centre_offset(rw_b, graph_w), graph_top - (graph_h - rh_b) / 2.0], width: rw_b

    pdf.stroke_color 'cccccc'
    pdf.stroke_line [graph_w + 10, graph_top], [graph_w + 10, graph_top - graph_h]
    pdf.stroke_line [0, footer_h], [bw, footer_h]
    pdf.stroke_color '000000'

    draw_legend(pdf, 0, footer_h - 8, name_map)

    caption = build_caption(data_a, data_b, name_map)
    pdf.font('Helvetica') { pdf.text_box caption, at: [bw / 2.0 + 20, footer_h - 6], width: bw / 2.0 - 20, height: footer_h - 10, size: 7.5, leading: 4, overflow: :truncate }
  end

  $stderr.puts "Written: #{output_path}"
  output_path
end

# ---------------------------------------------------------------------------
# Single-theorem full-page PDF  (used for the unfolded version)
# ---------------------------------------------------------------------------

def make_single_dag_pdf(repo_path, output_path, opts = {})
  import_mods = Array(opts[:import])
  raise ArgumentError, "pass :import => ['Module']" if import_mods.empty?
  theorem   = opts.fetch(:theorem)
  title     = opts[:title]    || theorem.split('.').last
  heading   = opts[:heading]  || 'Elaborated proof-term DAG'
  name_map  = opts[:name_map] || {}
  unfold    = opts[:unfold]   || []

  $stderr.puts "Starting Lean server…"
  srv  = start_dag_server(repo_path, import_mods)
  data = extract_dag_from_server(srv, theorem, unfold: unfold)
  stop_dag_server(srv)
  $stderr.puts "DAG extracted: #{data['node_count']} nodes."

  svg = render_dot_to_svg(dag_to_dot('a', data['nodes'], data['root_id'], title, name_map))
  w, h = parse_svg_dimensions(svg)

  page_w = 1190.0; page_h = 842.0; margin = 36.0
  header_h = 52.0; footer_h = 70.0
  graph_h = page_h - margin * 2 - header_h - footer_h
  graph_w = page_w - margin * 2

  rw, rh = scale_to_fit(w, h, graph_w, graph_h)

  Prawn::Document.generate(output_path, page_size: [page_w, page_h], margin: margin) do |pdf|
    bw = pdf.bounds.width
    bh = pdf.bounds.height

    pdf.font('Helvetica', style: :bold) { pdf.text_box heading, at: [0, bh], width: bw, height: 24, align: :center, size: 15, valign: :center }
    pdf.font('Helvetica') { pdf.text_box "Post-order nodes.  Solid edge = function;  dashed = argument.  Orange border = shared (DAG).", at: [0, bh - 26], width: bw, height: 14, align: :center, size: 8 }

    graph_top = bh - header_h
    pdf.svg svg, at: [centre_offset(rw, bw), graph_top - (graph_h - rh) / 2.0], width: rw

    pdf.stroke_color 'cccccc'
    pdf.stroke_line [0, footer_h], [bw, footer_h]
    pdf.stroke_color '000000'

    stats = dag_stats(data)
    caption = "#{data['theorem']}  —  #{stats[:node_count]} nodes, #{stats[:edge_count]} edges, #{stats[:shared_refs]} shared references.\n" \
              "const deps: #{data['const_deps'].join(', ')}"
    pdf.font('Helvetica') { pdf.text_box caption, at: [0, footer_h - 6], width: bw, height: footer_h - 12, size: 7.5, leading: 4 }
  end

  $stderr.puts "Written: #{output_path}"
  output_path
end

# ---------------------------------------------------------------------------
# Small helpers
# ---------------------------------------------------------------------------

def scale_to_fit(w, h, max_w, max_h)
  s = [max_w / w, max_h / h].min
  [w * s, h * s]
end

def centre_offset(rendered_w, area_w)
  [(area_w - rendered_w) / 2.0, 0].max
end

def build_caption(data_a, data_b, name_map)
  shorten = ->(deps) { deps.map { |n| name_map[n] || n.split('.').last }.sort.join(', ') }
  lines = [
    "v1 (#{data_a['node_count']} nodes):  #{data_a['options']['unfold'].empty? ? 'no unfolding' : 'unfolded: ' + data_a['options']['unfold'].join(', ')}",
    "const deps: #{shorten.(data_a['const_deps'])}",
    "",
    "v2 (#{data_b['node_count']} nodes):  #{data_b['options']['unfold'].empty? ? 'no unfolding' : 'unfolded: ' + data_b['options']['unfold'].join(', ')}",
    "const deps: #{shorten.(data_b['const_deps'])}",
  ]
  lines.join("\n")
end

# ---------------------------------------------------------------------------
# Run directly
# ---------------------------------------------------------------------------

if __FILE__ == $0
  repo = File.expand_path('../test_repo', __FILE__)

  SUCE_MAP = {
    'SucEven.N.Z'          => 'Zero',
    'SucEven.N.S'          => 'Succ',
    'SucEven.IsEven.zero'  => 'Zero Axiom',
    'SucEven.IsEven.step'  => 'Step Axiom',
    'SucEven.even_sum'     => 'Sum Theorem',
  }

  make_single_dag_pdf(repo, File.expand_path('../dag_sum_theorem.pdf', __FILE__),
    import:    ['Analysis.SucEven'],
    theorem:   'SucEven.even_sum',
    title:     'Sum Theorem (even_sum)',
    heading:   'IsEven — Sum Theorem elaborated',
    name_map:  SUCE_MAP)

  # v1 vs v3: chain strategy vs sum strategy with inline two_is_even
  make_dag_pdf(repo, File.expand_path('../proof_dags_eight.pdf', __FILE__),
    import:    ['Analysis.SucEven'],
    theorem_a: 'SucEven.eight_is_even_v1',
    theorem_b: 'SucEven.eight_is_even_v3',
    title_a:   'Proof 1: step(step(step(step(zero))))',
    title_b:   'Proof 3: sum(sum(two,two), sum(two,two))  [two inline]',
    heading:   'IsEven 8 — chain vs sum-of-sums',
    name_map:  SUCE_MAP)

  make_single_dag_pdf(repo, File.expand_path('../proof_dags_eight_unfolded.pdf', __FILE__),
    import:    ['Analysis.SucEven'],
    theorem:   'SucEven.eight_is_even_v3',
    title:     'Proof 3 with Sum Theorem expanded',
    heading:   'IsEven 8 — Proof 3 with Sum Theorem elaborated',
    name_map:  SUCE_MAP,
    unfold:    ['SucEven.even_sum'])
end
