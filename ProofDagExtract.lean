-- ProofDagExtract.lean
-- Extracts elaborated proof-term DAGs from a Lean 4 repo, output as JSON.
--
-- Single-shot mode (one theorem per process invocation):
--   lake env lean --run /path/to/ProofDagExtract.lean \
--       --theorem <Name> --import <Mod1,Mod2> [--unfold C1,C2] [--skeleton]
--
-- Server mode (load env once, handle many requests via stdin/stdout):
--   lake env lean --run /path/to/ProofDagExtract.lean \
--       --import <Mod1,Mod2> --serve
--   # sends {"status":"ready"} when env is loaded, then reads one JSON
--   # request per line and writes one JSON response per line.
--
-- The script loads user modules at runtime via importModules, so only
-- `import Lean` is needed here at elaboration time.

import Lean

open Lean

-- ─── JSON helpers ─────────────────────────────────────────────────────────────

private def jn (n : Nat)    : Json := .num { mantissa := n, exponent := 0 }
private def js (s : String) : Json := .str s
private def jb (b : Bool)   : Json := .bool b
private def jIds (ns : List Nat) : Json := .arr (ns.map jn |>.toArray)

-- ─── DAG build state ──────────────────────────────────────────────────────────

structure BuildState where
  nodes : Array Json  := #[]
  memo  : ExprMap Nat := {}

abbrev BuildM := StateM BuildState

private def lookupMemo (e : Expr) : BuildM (Option Nat) :=
  return (← get).memo.get? e

private def emitNode (e : Expr) (mkJ : Nat → Json) : BuildM Nat := do
  let id := (← get).nodes.size
  modify fun s => { nodes := s.nodes.push (mkJ id), memo := s.memo.insert e id }
  return id

-- Like emitNode but does NOT insert into the memo.
-- Used for bvar nodes: Expr.bvar n is structurally equal at any binding depth,
-- so memoizing by Expr would collapse variables from different enclosing binders
-- into a single node.  Each occurrence must be a distinct leaf.
private def emitNodeNoMemo (mkJ : Nat → Json) : BuildM Nat := do
  let id := (← get).nodes.size
  modify fun s => { s with nodes := s.nodes.push (mkJ id) }
  return id

-- ─── Skeleton noise set ───────────────────────────────────────────────────────

private def noiseConsts : NameHashSet :=
  ([ `Eq.subst, `Eq.mp, `Eq.mpr, `cast, `id
   , `Eq.symm, `Eq.trans, `congrArg, `congrFun
   , `Eq.refl, `rfl, `of_eq_true, `trivial, `propext
   ] : List Name).foldl (·.insert ·) {}

private def getAppHead : Expr → Option Name
  | .app f _   => getAppHead f
  | .const n _ => some n
  | _          => none

private def getAppLastArg : Expr → Expr
  | .app _ a => a
  | e        => e

private def biStr : BinderInfo → String
  | .default        => "default"
  | .implicit       => "implicit"
  | .strictImplicit => "strict"
  | .instImplicit   => "inst"

-- ─── Type label for bvar nodes ────────────────────────────────────────────────
-- Given a type expression, return a short human-readable label.
-- We only need the head — strip all arguments with getAppFn, then show the
-- last component of the constant name, or a short keyword for other heads.

private def typeHeadLabel : Expr → String
  | e =>
    match e.getAppFn with
    | .const nm _      => nm.toString.splitOn "." |>.getLast!
    | .forallE _ _ _ _ => "_->_"
    | .sort .zero      => "Prop"
    | .sort _          => "Type"
    | .bvar idx        => s!"bvar{idx}"
    | .fvar _          => "fvar"
    | _                => "?"

-- Count how many leading lam binders the proof value starts with.
-- This is the theorem's arity — bvars referring to these outermost
-- binders are the theorem's actual arguments.
private def countOuterLams : Expr → Nat
  | .lam _ _ body _ => 1 + countOuterLams body
  | _               => 0

-- ─── Core DAG traversal (mutual with n-ary binder peelers) ───────────────────
-- buildDag:     main traversal
-- peelLams:     peel consecutive lam binders into one n-ary node
-- peelForalls:  peel consecutive forallE binders into one n-ary node
--
-- ctx:   binder-type stack, index 0 = innermost enclosing binder.
-- arity: number of outermost lam binders in the proof (= theorem argument count).
-- A bvar at index idx is a theorem argument iff idx + arity >= ctx.size.

mutual

partial def buildDag
    (env   : Environment)
    (unfld : NameHashSet)
    (skel  : Bool)
    (ctx   : Array Expr)   -- binder type stack, innermost first
    (arity : Nat)          -- number of outermost lam binders = theorem arg count
    (e     : Expr)
    : BuildM Nat := do
  let e := match e with
    | .const nm ls =>
      if unfld.contains nm then
        match env.find? nm with
        | some (.defnInfo di) => di.value.instantiateLevelParams di.levelParams ls
        | some (.thmInfo  ti) => ti.value.instantiateLevelParams ti.levelParams ls
        | _                   => e
      else e
    | _ => e
  -- bvar nodes are never memoized: Expr.bvar n is structurally identical at
  -- any binding depth, so the memo would wrongly merge variables that belong
  -- to different enclosing lambdas.  Emit a fresh leaf for every occurrence.
  -- Use ctx to label each bvar with the head of its binder type.
  -- A bvar is an argument to the theorem iff its De Bruijn index reaches back
  -- past all the internal binders to one of the arity outermost lam binders:
  --   idx >= ctx.size - arity   (where ctx.size >= arity always holds inside body)
  if let .bvar idx := e then
    let typeLabel := match ctx[idx]? with
      | some ty => typeHeadLabel ty
      | none    => "?"
    let isArg : Bool := idx + arity >= ctx.size
    return (← emitNodeNoMemo fun id => Json.mkObj
      [("id", jn id), ("kind", js "bvar"),
       ("bvar_idx", jn idx), ("type_label", js typeLabel),
       ("is_arg", jb isArg),
       ("children", jIds [])])
  if let some id ← lookupMemo e then return id
  if skel then
    if let some h := getAppHead e then
      if noiseConsts.contains h then
        let cid ← buildDag env unfld skel ctx arity (getAppLastArg e)
        modify fun s => { s with memo := s.memo.insert e cid }
        return cid
  match e with
  | .bvar idx =>
    -- Unreachable: handled before the memo check above.
    -- Listed here only because Lean requires exhaustive match arms.
    let typeLabel := match ctx[idx]? with
      | some ty => typeHeadLabel ty
      | none    => "?"
    let isArg : Bool := idx + arity >= ctx.size
    emitNodeNoMemo fun id => Json.mkObj
      [("id", jn id), ("kind", js "bvar"),
       ("bvar_idx", jn idx), ("type_label", js typeLabel),
       ("is_arg", jb isArg),
       ("children", jIds [])]
  | .fvar fid =>
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js "fvar"),
       ("name", js fid.name.toString), ("children", jIds [])]
  | .mvar mid =>
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js "mvar"),
       ("name", js mid.name.toString), ("children", jIds [])]
  | .sort lvl =>
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js "sort"),
       ("level", js (toString lvl)), ("children", jIds [])]
  | .const nm ls =>
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js "const"), ("name", js nm.toString),
       ("levels", .arr (ls.map (js ∘ toString) |>.toArray)),
       ("children", jIds [])]
  | .app _ _ =>
    -- Collapse left-nested application chains into a single n-ary app node.
    let fn     := e.getAppFn
    let args   := e.getAppArgs
    let fnId   ← buildDag env unfld skel ctx arity fn
    let argIds ← args.mapM (buildDag env unfld skel ctx arity)
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js "app"),
       ("arity", jn args.size),
       ("children", jIds (fnId :: argIds.toList))]
  | .lam nm ty body bi =>
    -- Peel consecutive lam binders into a single n-ary node.
    -- children = [ty0, ty1, ..., body]  (all dashed edges)
    let tyId  ← buildDag env unfld skel ctx arity ty
    let binderJ := Json.mkObj [("name", js nm.toString), ("bi", js (biStr bi))]
    let (binders, tyIds, bodyId) ←
      peelLams env unfld skel (#[ty] ++ ctx) arity #[binderJ] #[tyId] body
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js "lam"),
       ("binders", .arr binders),
       ("children", jIds (tyIds.toList ++ [bodyId]))]
  | .forallE nm ty body bi =>
    -- Distinguish genuine universals (body uses the variable) from implications (it doesn't).
    -- body.hasLooseBVar 0 is true iff bvar 0 appears free in body.
    let isUniv  := body.hasLooseBVar 0
    let kind    := if isUniv then "forall" else "impl"
    let tyId    ← buildDag env unfld skel ctx arity ty
    let binderJ := Json.mkObj [("name", js nm.toString), ("bi", js (biStr bi))]
    let (binders, tyIds, bodyId) ←
      peelForalls env unfld skel (#[ty] ++ ctx) arity isUniv #[binderJ] #[tyId] body
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js kind),
       ("binders", .arr binders),
       ("children", jIds (tyIds.toList ++ [bodyId]))]
  | .letE nm ty val body _ =>
    let tyId   ← buildDag env unfld skel ctx arity ty
    let valId  ← buildDag env unfld skel ctx arity val
    let bodyId ← buildDag env unfld skel (#[ty] ++ ctx) arity body
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js "letE"),
       ("binder", js nm.toString),
       ("children", jIds [tyId, valId, bodyId])]
  | .lit (.natVal n) =>
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js "lit"),
       ("lit_kind", js "nat"), ("value", jn n), ("children", jIds [])]
  | .lit (.strVal s) =>
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js "lit"),
       ("lit_kind", js "str"), ("value", js s), ("children", jIds [])]
  | .mdata _ inner =>
    if skel then buildDag env unfld skel ctx arity inner
    else
      let innerId ← buildDag env unfld skel ctx arity inner
      emitNode e fun id => Json.mkObj
        [("id", jn id), ("kind", js "mdata"),
         ("children", jIds [innerId])]
  | .proj tyNm idx inner =>
    let innerId ← buildDag env unfld skel ctx arity inner
    emitNode e fun id => Json.mkObj
      [("id", jn id), ("kind", js "proj"),
       ("proj_type", js tyNm.toString), ("proj_idx", jn idx),
       ("children", jIds [innerId])]

-- Peel consecutive lam binders into a single n-ary node.
partial def peelLams
    (env   : Environment) (unfld : NameHashSet) (skel : Bool)
    (ctx   : Array Expr)  (arity : Nat)
    (bsAcc : Array Json)  (tyAcc : Array Nat)
    (e     : Expr)
    : BuildM (Array Json × Array Nat × Nat) := do
  match e with
  | .lam nm ty body bi =>
    if (← lookupMemo e).isSome then
      let bodyId ← buildDag env unfld skel ctx arity e
      return (bsAcc, tyAcc, bodyId)
    else
      let tyId    ← buildDag env unfld skel ctx arity ty
      let binderJ := Json.mkObj [("name", js nm.toString), ("bi", js (biStr bi))]
      peelLams env unfld skel (#[ty] ++ ctx) arity (bsAcc.push binderJ) (tyAcc.push tyId) body
  | _ =>
    let bodyId ← buildDag env unfld skel ctx arity e
    return (bsAcc, tyAcc, bodyId)

-- Peel consecutive forallE binders of the SAME kind into a single n-ary node.
-- isUniv = true  → collecting genuine universals (variable used in body)
-- isUniv = false → collecting implications (variable NOT used in body)
-- Stops when the next forallE is of the opposite kind, or when any other node kind is seen.
partial def peelForalls
    (env    : Environment) (unfld : NameHashSet) (skel : Bool)
    (ctx    : Array Expr)  (arity : Nat)
    (isUniv : Bool)        -- kind we are collecting
    (bsAcc  : Array Json)  (tyAcc : Array Nat)
    (e      : Expr)
    : BuildM (Array Json × Array Nat × Nat) := do
  match e with
  | .forallE nm ty body bi =>
    let nextIsUniv := body.hasLooseBVar 0
    -- Stop if kind changes, or if inner node is already shared.
    if nextIsUniv != isUniv || (← lookupMemo e).isSome then
      let bodyId ← buildDag env unfld skel ctx arity e
      return (bsAcc, tyAcc, bodyId)
    else
      let tyId    ← buildDag env unfld skel ctx arity ty
      let binderJ := Json.mkObj [("name", js nm.toString), ("bi", js (biStr bi))]
      peelForalls env unfld skel (#[ty] ++ ctx) arity isUniv (bsAcc.push binderJ) (tyAcc.push tyId) body
  | _ =>
    let bodyId ← buildDag env unfld skel ctx arity e
    return (bsAcc, tyAcc, bodyId)

end -- mutual

-- ─── Response assembly ────────────────────────────────────────────────────────
-- Shared by single-shot mode and server mode.

private def constFromNode (j : Json) : Option String :=
  match j.getObjVal? "kind" with
  | .ok (.str "const") =>
    match j.getObjVal? "name" with
    | .ok (.str nm) => some nm
    | _ => none
  | _ => none

def buildResponseJson
    (env         : Environment)
    (thmName     : String)
    (unfldNames  : NameHashSet)
    (skeleton    : Bool)
    : Except String Json := do
  let ci ← match env.find? thmName.toName with
    | none    => .error s!"'{thmName}' not found in environment"
    | some ci => .ok ci
  let value ← match ci with
    | .defnInfo  di  => .ok di.value
    | .thmInfo   ti  => .ok ti.value
    | .opaqueInfo oi => .ok oi.value
    | _ => .error s!"'{thmName}' is an axiom/inductive/ctor (no proof term)"
  let arity := countOuterLams value
  let (rootId, st) : Nat × BuildState := (buildDag env unfldNames skeleton #[] arity value).run {}
  let deps : List Json := st.nodes.foldl (fun acc j =>
    match constFromNode j with
    | some nm => acc.insert nm.toName
    | none    => acc) ({} : NameHashSet) |>.toList.map (js ∘ toString)
  let unfoldList := unfldNames.toList.map (js ∘ toString)
  .ok <| Json.mkObj
    [ ("theorem",    js thmName)
    , ("root_id",    jn rootId)
    , ("node_count", jn st.nodes.size)
    , ("const_deps", .arr deps.toArray)
    , ("nodes",      .arr st.nodes)
    , ("options", Json.mkObj
        [ ("skeleton", jb skeleton)
        , ("unfold", .arr unfoldList.toArray)
        ])
    ]

-- ─── Argument parsing ─────────────────────────────────────────────────────────

structure Config where
  theoremName : String      := ""
  importMods  : List String := []
  unfoldNames : NameHashSet := {}
  skeleton    : Bool        := false
  serverMode  : Bool        := false

private def parseArgs (rawArgs : List String) : Except String Config :=
  let rec go : List String → Config → Except String Config
    | [], cfg => .ok cfg
    | "--theorem" :: nm    :: rest, cfg =>
        go rest { cfg with theoremName := nm }
    | "--import"  :: mods  :: rest, cfg =>
        go rest { cfg with importMods := mods.splitOn "," }
    | "--unfold"  :: names :: rest, cfg =>
        let ns := names.splitOn ","
          |>.foldl (fun s n => s.insert n.toName) cfg.unfoldNames
        go rest { cfg with unfoldNames := ns }
    | "--skeleton" :: rest, cfg =>
        go rest { cfg with skeleton := true }
    | "--serve"   :: rest, cfg =>
        go rest { cfg with serverMode := true }
    | "--dot" :: rest, cfg =>       -- accepted for compat, ignored
        go rest cfg
    | a :: _, _ => .error s!"unknown argument: {a}"
  go rawArgs {}

-- ─── Server mode ──────────────────────────────────────────────────────────────
-- Reads one JSON request per stdin line; writes one JSON response per stdout line.
-- Request: {"theorem":"...","unfold":["..."],"skeleton":false}
-- Response: the standard DAG JSON, or {"error":"..."} on per-request errors.

private def parseRequest (line : String) : Except String (String × NameHashSet × Bool) := do
  let req ← match Json.parse line with
    | .ok j    => .ok j
    | .error e => .error s!"JSON parse error: {e}"
  let thm ← match req.getObjVal? "theorem" with
    | .ok (.str s) => .ok s
    | _ => .error "missing 'theorem' (string)"
  let unfld : NameHashSet :=
    match req.getObjVal? "unfold" with
    | .ok (.arr arr) =>
        arr.foldl (fun s j => match j with | .str nm => s.insert nm.toName | _ => s) {}
    | _ => {}
  let skel : Bool :=
    match req.getObjVal? "skeleton" with
    | .ok (.bool b) => b
    | _ => false
  .ok (thm, unfld, skel)

private partial def serverLoop (env : Environment) (stdin : IO.FS.Stream) : IO Unit := do
  let stdout ← IO.getStdout
  let rec loop : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then return   -- EOF: stdin was closed
    -- getLine includes the trailing '\n'; Json.parse tolerates it.
    -- A line of just "\n" is blank — skip it.
    if line == "\n" || line == "\r\n" then loop
    else
      let resp := match parseRequest line with
        | .error e => Json.mkObj [("error", js e)]
        | .ok (thm, unfld, skel) =>
            match buildResponseJson env thm unfld skel with
            | .ok j    => j
            | .error e => Json.mkObj [("error", js e)]
      stdout.putStrLn resp.compress   -- compact single-line JSON; Ruby reads with gets
      stdout.flush
      loop
  loop

-- ─── Entry point ──────────────────────────────────────────────────────────────

def main : List String → IO UInt32
  | rawArgs => do
    let args := match rawArgs with
      | first :: rest => if first.endsWith ".lean" then rest else rawArgs
      | [] => []
    let cfg ← match parseArgs args with
      | .ok c    => pure c
      | .error e => do
          IO.eprintln s!"Error: {e}"
          IO.eprintln "Usage: lean --run ProofDagExtract.lean \
--theorem <Name> --import <Mod1,Mod2> [--unfold C1,C2] [--skeleton] [--serve]"
          return 1
    if cfg.importMods.isEmpty then
      IO.eprintln "Error: --import is required (e.g. --import Analysis)"; return 1
    if !cfg.serverMode && cfg.theoremName.isEmpty then
      IO.eprintln "Error: --theorem is required (or use --serve)"; return 1
    Lean.initSearchPath (← Lean.findSysroot)
    let imports := cfg.importMods.map fun s => ({ module := s.toName } : Import)
    let env ← Lean.importModules (imports := imports.toArray) (opts := {})
    if cfg.serverMode then
      -- Signal readiness, then loop processing requests.
      IO.println (Json.mkObj [("status", js "ready")]).compress
      (← IO.getStdout).flush
      serverLoop env (← IO.getStdin)
      return 0
    else
      match buildResponseJson env cfg.theoremName cfg.unfoldNames cfg.skeleton with
      | .error e => do IO.eprintln s!"Error: {e}"; return 1
      | .ok j    => do IO.println j.compress; return 0
