# lean_expr_dag.rb
# Functions for extracting elaborated proof-term DAGs from a Lean 4 repo.
#
# Load in irb:
#   require '/Users/simon/Desktop/ZEPHYR/PROOF_DAG/lean_expr_dag.rb'
#
# Quick start (single theorem):
#   result = extract_dag('/path/to/repo', 'MyTheorem', import: ['Analysis'])
#
# Fast repeated queries (server mode, loads env once):
#   srv = start_dag_server('/path/to/repo', ['Analysis'])
#   r1  = extract_dag_from_server(srv, 'MyTheorem')
#   r2  = extract_dag_from_server(srv, 'OtherTheorem', skeleton: true)
#   stop_dag_server(srv)

require 'json'
require 'open3'
require 'set'

# ---------------------------------------------------------------------------
# extract_dag
#
# One-shot extraction: spawns a new Lean process for each call.
# For many theorems from the same repo, use start_dag_server instead.
#
# repo_path    - absolute path to the lake project directory
# theorem_name - fully-qualified Lean name, e.g. "Chapter2.Nat.succ_ne"
# opts:
#   :import     => ['Analysis']                 modules to import (auto-detected if omitted)
#   :unfold     => ['Function.cantor_surjective']  constants to expand one level
#   :skeleton   => true/false                   suppress Eq.subst / cast / id noise
#   :json_file  => '/tmp/out.json'              write pretty JSON here
#   :lean_script => '/path/to/ProofDagExtract.lean'  override script location
# ---------------------------------------------------------------------------
def extract_dag(repo_path, theorem_name, opts = {})
  raise ArgumentError, "repo_path must be a non-empty string" unless repo_path.is_a?(String) && !repo_path.empty?
  raise ArgumentError, "theorem_name must be a non-empty string" unless theorem_name.is_a?(String) && !theorem_name.empty?
  raise ArgumentError, "repo_path does not exist: #{repo_path}" unless Dir.exist?(repo_path)

  script = resolve_script(opts)
  mods, resolved_name = resolve_import_mods(repo_path, opts, theorem_name: theorem_name)
  ensure_built(repo_path, mods)

  cmd    = lean_cmd(script, mods, theorem_name: resolved_name,
                    unfold: opts[:unfold], skeleton: opts[:skeleton])
  stdout, stderr, status = Open3.capture3(*cmd, chdir: repo_path)

  raise lean_error(resolved_name, status.exitstatus, stderr, stdout) unless status.success?

  data = parse_json_output(stdout, resolved_name)

  if (path = opts[:json_file])
    File.write(path, JSON.pretty_generate(data))
    $stderr.puts "JSON written to #{path}"
  end

  data
end

# ---------------------------------------------------------------------------
# start_dag_server
#
# Starts a persistent Lean process that loads the environment once and then
# handles many theorem requests over stdin/stdout.  Much faster than calling
# extract_dag repeatedly for the same repo.
#
# Returns a server handle (pass to extract_dag_from_server / stop_dag_server).
# Blocks until the Lean process signals it is ready (env fully loaded).
# ---------------------------------------------------------------------------
def start_dag_server(repo_path, import_mods, opts = {})
  raise ArgumentError, "repo_path does not exist: #{repo_path}" unless Dir.exist?(repo_path)
  mods   = import_mods.is_a?(Array) ? import_mods : [import_mods.to_s]
  raise ArgumentError, "import_mods must be non-empty" if mods.empty?

  script = resolve_script(opts)
  ensure_built(repo_path, mods)

  cmd = lean_cmd(script, mods, serve: true)
  stdin_io, stdout_io, wait_thr = Open3.popen2(*cmd, chdir: repo_path)

  ready_line = stdout_io.gets
  if ready_line.nil?
    wait_thr.value
    raise "DAG server process exited before sending ready signal"
  end
  begin
    ready = JSON.parse(ready_line.strip)
  rescue JSON::ParserError
    raise "DAG server sent unexpected ready line: #{ready_line.strip.inspect}"
  end
  raise "DAG server ready message malformed: #{ready.inspect}" unless ready['status'] == 'ready'

  { stdin: stdin_io, stdout: stdout_io, process: wait_thr, repo_path: repo_path }
end

# ---------------------------------------------------------------------------
# extract_dag_from_server
#
# Sends one theorem request to a running server and returns the parsed result.
# opts: same :unfold / :skeleton / :json_file as extract_dag.
# ---------------------------------------------------------------------------
def extract_dag_from_server(server, theorem_name, opts = {})
  raise ArgumentError, "theorem_name must be a non-empty string" unless theorem_name.is_a?(String) && !theorem_name.empty?

  req = {
    theorem:  theorem_name,
    unfold:   Array(opts[:unfold]),
    skeleton: opts[:skeleton] ? true : false
  }
  server[:stdin].puts(req.to_json)
  server[:stdin].flush

  line = server[:stdout].gets
  raise "DAG server closed unexpectedly for '#{theorem_name}'" if line.nil?

  data = parse_json_output(line.strip, theorem_name)

  if (path = opts[:json_file])
    File.write(path, JSON.pretty_generate(data))
    $stderr.puts "JSON written to #{path}"
  end

  data
end

# ---------------------------------------------------------------------------
# stop_dag_server
# ---------------------------------------------------------------------------
def stop_dag_server(server)
  server[:stdin].close rescue nil
  server[:process].value rescue nil
  nil
end

# ---------------------------------------------------------------------------
# ensure_built
#
# Checks whether each module has a built .olean file, and calls
# `lake build <module>` for any that are missing.
# ---------------------------------------------------------------------------
def ensure_built(repo_path, import_mods)
  ensure_mathlib_cache(repo_path)
  Array(import_mods).each do |mod|
    next if olean_exists?(repo_path, mod)
    $stderr.puts "Building #{mod} (may take a moment on first run)..."
    ok = system('lake', 'build', mod, chdir: repo_path)
    raise "lake build #{mod} failed" unless ok
  end
end

# If the repo depends on Mathlib and its oleans aren't cached yet,
# run `lake exe cache get` to fetch them.
def ensure_mathlib_cache(repo_path)
  return unless uses_mathlib?(repo_path)
  return if mathlib_cache_present?(repo_path)
  $stderr.puts "Mathlib detected but oleans not cached — running `lake exe cache get`..."
  ok = system('lake', 'exe', 'cache', 'get', chdir: repo_path)
  raise "`lake exe cache get` failed" unless ok
end

def uses_mathlib?(repo_path)
  lakefile = File.join(repo_path, 'lakefile.lean')
  return false unless File.exist?(lakefile)
  File.read(lakefile).match?(/require\s+mathlib\b/i)
end

# Heuristic: if there are at least 100 mathlib oleans on disk, the cache
# is present.  A fresh checkout with no cache has none at all.
def mathlib_cache_present?(repo_path)
  mathlib_lib = File.join(repo_path, '.lake', 'packages', 'mathlib',
                          '.lake', 'build', 'lib')
  Dir.glob(File.join(mathlib_lib, '**', '*.olean')).take(100).size >= 100
end

# ---------------------------------------------------------------------------
# dag_stats  —  summary of a result hash from extract_dag / extract_dag_from_server
# ---------------------------------------------------------------------------
def dag_stats(data)
  nodes        = data['nodes'] || []
  by_kind      = nodes.group_by { |n| n['kind'] }.transform_values(&:count)
  all_children = nodes.flat_map { |n| n['children'] || [] }

  {
    theorem:     data['theorem'],
    root_id:     data['root_id'],
    node_count:  data['node_count'],
    edge_count:  all_children.size,
    shared_refs: all_children.size - all_children.uniq.size,
    const_deps:  (data['const_deps'] || []).size,
    by_kind:     by_kind,
    options:     data['options']
  }
end

# ---------------------------------------------------------------------------
# compare_dags  —  extract two theorems and report structural similarity
# ---------------------------------------------------------------------------
def compare_dags(repo_path, name_a, name_b, opts = {})
  result_a = extract_dag(repo_path, name_a, opts)
  result_b = extract_dag(repo_path, name_b, opts)
  diff_results(result_a, result_b)
end

def compare_dags_from_server(server, name_a, name_b, opts = {})
  result_a = extract_dag_from_server(server, name_a, opts)
  result_b = extract_dag_from_server(server, name_b, opts)
  diff_results(result_a, result_b)
end

# ---------------------------------------------------------------------------
# Helpers (not intended to be called directly)
# ---------------------------------------------------------------------------

def resolve_script(opts)
  s = opts[:lean_script] || File.join(File.dirname(File.expand_path(__FILE__)), 'ProofDagExtract.lean')
  raise "ProofDagExtract.lean not found at #{s}" unless File.exist?(s)
  s
end

# Returns [mods, resolved_theorem_name].
# If theorem_name is given and not already fully qualified (or unresolvable),
# resolve_declaration_name is used to find the full name and module together.
def resolve_import_mods(repo_path, opts, theorem_name: nil)
  mods = Array(opts[:import])
  resolved_name = theorem_name

  if theorem_name
    begin
      full_name, mod = resolve_declaration_name(repo_path, theorem_name)
      resolved_name = full_name
      mods = [mod] if mods.empty?
    rescue => e
      # Resolution failed — fall through to other detection strategies.
      $stderr.puts "Name resolution: #{e.message}" if mods.empty?
    end
  end

  mods = detect_import_mods(repo_path) if mods.empty?
  raise "Cannot detect import modules; pass :import => ['ModName']" if mods.empty?
  [mods, resolved_name]
end

def lean_cmd(script, import_mods, theorem_name: nil, unfold: nil, skeleton: false, serve: false)
  args = ['--import', import_mods.join(',')]
  if theorem_name
    args += ['--theorem', theorem_name]
  end
  if unfold && !unfold.empty?
    args += ['--unfold', Array(unfold).join(',')]
  end
  args << '--skeleton' if skeleton
  args << '--serve'    if serve
  ['lake', 'env', 'lean', '--run', script] + args
end

def lean_error(theorem_name, exit_code, stderr, stdout)
  parts = ["Lean extraction failed for '#{theorem_name}' (exit #{exit_code})"]
  parts << stderr.strip unless stderr.strip.empty?
  parts << stdout.strip unless stdout.strip.empty?
  parts.join("\n")
end

def parse_json_output(raw, theorem_name)
  data = JSON.parse(raw)
  raise "Lean error for '#{theorem_name}': #{data['error']}" if data['error']
  data
rescue JSON::ParserError => e
  raise "Failed to parse Lean JSON for '#{theorem_name}': #{e.message}\n\nRaw (first 400 chars):\n#{raw[0, 400]}"
end

def detect_import_mods(repo_path)
  lakefile = File.join(repo_path, 'lakefile.lean')
  return [] unless File.exist?(lakefile)
  File.read(lakefile).scan(/lean_lib\s+[«"]([^»"]+)[»"]/).flatten
end

# ---------------------------------------------------------------------------
# resolve_declaration_name
#
# Given a partial or full declaration name (e.g. "lim_of_power_decay" or
# "Sequence.lim_of_power_decay"), search the repo's .lean files, determine
# the enclosing namespace stack, and return the fully-qualified name.
#
# Returns [full_name, module_name] or raises if not found.
# ---------------------------------------------------------------------------
def resolve_declaration_name(repo_path, name)
  short = name.split('.').last
  name_re = /(?:\w+\.)*#{Regexp.escape(short)}\b/
  decl_re = /^[ \t]*(?:noncomputable\s+)?(?:private\s+)?(?:protected\s+)?(?:theorem|def|lemma|abbrev|instance|class|structure|inductive)\s+(#{name_re})/

  Dir.glob(File.join(repo_path, '**', '*.lean')).sort.each do |path|
    next if path.include?('/.lake/')
    lines = File.readlines(path) rescue next

    lines.each_with_index do |line, i|
      next unless line.match?(name_re)
      m = line.match(decl_re)
      next unless m

      # Walk lines 0..i to build the namespace stack.
      ns_stack = namespace_stack_at(lines, i)
      source_name = m[1]  # name as written in source (may include dotted prefix)

      # The full name = enclosing namespaces + source name.
      full = (ns_stack + [source_name]).join('.')

      mod = path.sub(repo_path.chomp('/') + '/', '').sub(/\.lean$/, '').tr('/', '.')
      $stderr.puts "Resolved: #{full}  (module: #{mod}, line #{i + 1})"
      return [full, mod]
    end
  end

  raise "Declaration '#{name}' not found in any .lean file under #{repo_path}"
end

# Build the namespace stack in effect at line_idx by scanning from the top.
# Tracks `namespace X` pushes and `end X` / bare `end` pops.
def namespace_stack_at(lines, line_idx)
  stack = []
  lines[0...line_idx].each do |line|
    # Strip comments
    code = line.sub(/--.*$/, '').strip
    if (m = code.match(/^namespace\s+(\S+)/))
      stack.push(m[1])
    elsif (m = code.match(/^end\s+(\S+)/))
      # Pop the matching namespace (search from top in case of mismatch)
      idx = stack.rindex(m[1])
      stack.delete_at(idx) if idx
    elsif code.match?(/^end\s*$/)
      stack.pop
    end
  end
  stack
end

# Search .lean files in repo_path for a declaration whose short name matches
# the last component of theorem_name.
# Returns the dotted module name derived from the file path.
# Also used internally by resolve_import_mods as a fast path.
def detect_module_for_theorem(repo_path, theorem_name)
  short = theorem_name.split('.').last
  name_re = /(?:\w+\.)*#{Regexp.escape(short)}\b/
  patterns = [
    /\btheorem\s+#{name_re}/,
    /\bdef\s+#{name_re}/,
    /\blemma\s+#{name_re}/,
    /\babbrev\s+#{name_re}/,
    /\bnoncomputable\s+(?:def|theorem|lemma)\s+#{name_re}/,
  ]
  Dir.glob(File.join(repo_path, '**', '*.lean')).sort.each do |path|
    next if path.include?('/.lake/')
    content = File.read(path) rescue next
    if patterns.any? { |re| content.match?(re) }
      rel = path.sub(repo_path.chomp('/') + '/', '').sub(/\.lean$/, '')
      mod = rel.tr('/', '.')
      $stderr.puts "Auto-detected module: #{mod}  (from #{File.basename(path)})"
      return [mod]
    end
  end
  []
end

# The olean lives under .lake/build/lib/lean/<Module/Path>.olean
# (the extra `lean/` subdirectory is added by lake for the active toolchain).
def olean_exists?(repo_path, mod_name)
  rel  = mod_name.tr('.', '/') + '.olean'
  base = File.join(repo_path, '.lake', 'build', 'lib')
  # Try both with and without the toolchain-name subdirectory.
  Dir.glob(File.join(base, '**', rel)).any?
end

def diff_results(result_a, result_b)
  consts_a = const_names(result_a)
  consts_b = const_names(result_b)
  {
    theorem_a:     result_a['theorem'],
    theorem_b:     result_b['theorem'],
    stats_a:       dag_stats(result_a),
    stats_b:       dag_stats(result_b),
    shared_consts: consts_a & consts_b,
    only_in_a:     consts_a - consts_b,
    only_in_b:     consts_b - consts_a,
    jaccard:       jaccard_index(consts_a, consts_b)
  }
end

def const_names(data)
  (data['nodes'] || []).filter_map { |n| n['name'] if n['kind'] == 'const' }.uniq
end

def jaccard_index(set_a, set_b)
  a = set_a.to_set
  b = set_b.to_set
  return 0.0 if (a | b).empty?
  (a & b).size.to_f / (a | b).size
end
