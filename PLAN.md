# ProofDagExtract.lean — Code Review Plan

## Status: complete

All items below have been implemented.

---

## The central concern (fixed)

`ExprMap` (alias for `Std.HashMap Expr Nat`) keys on **structural equality of `Expr`**.
That is correct for most node kinds, but it was wrong for `bvar`.

`Expr.bvar 0` is structurally identical wherever it appears, but under
different enclosing lambdas it refers to different bound variables.  The memo
would collapse them into a single node.

**Fix:** `bvar` nodes are never inserted into or read from the memo.
Each occurrence emits a fresh leaf via `emitNodeNoMemo`.

---

## Other issues reviewed

| # | Issue | Verdict |
|---|-------|---------|
| 1 | `fvar` memoisation | Correct — FVarId is unique per declaration |
| 2 | `const` + universe levels | Correct — different levels → different Expr |
| 3 | Unfold logic | Correct — substitution before memo lookup |
| 4 | `mdata` in skeleton mode | Correct — falls through without polluting memo |
| 5 | `app`/`lam`/`forallE` deduplication | Correct — structural equality is right here |
| 6 | Node ordering invariant | Correct — `emitNode` assigns id = nodes.size before push |
| 7 | `const_deps` extraction | Intentional — extracted from emitted nodes, not original Expr |

---

## Completed work

1. **Fixed `bvar` memoisation** — `emitNodeNoMemo` used for all bvar occurrences.

2. **Added `ctx` (binder-type stack)** — threaded through all recursive calls.
   Each `bvar` node now carries `type_label` (head of its binder type) and
   `is_arg` (true if it is one of the theorem's own arguments).

3. **N-ary `app` collapse** — `Expr.getAppFn` / `Expr.getAppArgs` collapse
   left-nested application chains into one node with `arity` and flat
   `children` array.

4. **N-ary `lam` collapse** — `peelLams` accumulates consecutive `lam`
   binders into one node with a `binders` array.  Stops if inner lam is
   already memoised (shared).

5. **`forall` / `impl` split** — `forallE` nodes are split by whether
   `body.hasLooseBVar 0` is true:
   - `forall` — body uses the variable; genuine universal quantifier
   - `impl`   — body ignores the variable; plain implication `T → U`
   Only consecutive binders of the same kind are collapsed; the boundary
   between `∀` and `→` is always preserved.
   Both are peeled via `peelForalls` (in the `mutual` block).

6. **`eight_is_even_v3`** — new theorem using only `IsEven.step`/`IsEven.zero`
   inline (no named helpers) and `even_sum` three times.

7. **PDF generation** — `dag_sum_theorem.pdf`, `proof_dags_eight.pdf`,
   `proof_dags_eight_unfolded.pdf`.

8. **Argument variable colouring** — red for `is_arg = true`, orange for
   internal bound variables.

9. **`F` / `forAll` / `->` labels** — lam nodes labelled `F`, universals
   labelled `forAll`, implications labelled `->`.

---

## What was NOT changed

- The server protocol, `lean_expr_dag.rb` API surface.
- The existing theorems in `SucEven.lean` (only `eight_is_even_v3` was added).
- `fvar`, `const`, `app` memo logic — these are correct.
