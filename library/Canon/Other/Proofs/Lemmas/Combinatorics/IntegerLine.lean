import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Int.SuccPred

/-!
# The line with integer vertices

The integers with `n` joined to `n + 1` form a tree, preserved by translations, none of which
exchanges the ends of an edge.

## Main results

* `Canon.isTree_intLine`, `Canon.intLine_adj_iff`.
-/

namespace Canon

open SimpleGraph

/-- Two integers are joined in the line when they differ by one. -/
theorem intLine_adj_iff {a b : ℤ} : (hasse ℤ).Adj a b ↔ b = a + 1 ∨ a = b + 1 := by
  rw [hasse_adj, ← Order.succ_eq_iff_covBy, ← Order.succ_eq_iff_covBy]
  simp [eq_comm]

/-- The line with integer vertices is a tree. -/
theorem isTree_intLine : (hasse ℤ).IsTree := by
  refine ⟨⟨hasse_preconnected_of_succ ℤ⟩, isAcyclic_iff_forall_adj_isBridge.2 ?_⟩
  suffices ∀ n : ℤ, (hasse ℤ).IsBridge s(n, n + 1) by
    intro v w h
    rcases intLine_adj_iff.1 h with rfl | rfl
    · exact this v
    · rw [Sym2.eq_swap]
      exact this w
  intro n h
  -- the vertices up to `n` are closed under the edges that are left
  have key : ∀ {a b : ℤ}, ((hasse ℤ).deleteEdges {s(n, n + 1)}).Reachable a b → a ≤ n → b ≤ n := by
    rintro a b ⟨p⟩
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro ha
      refine ih ?_
      obtain ⟨h, hne⟩ := deleteEdges_adj.1 h
      rcases intLine_adj_iff.1 h with rfl | rfl
      · refine Int.add_one_le_iff.2 (lt_of_le_of_ne ha fun e => hne ?_)
        rw [e]
        rfl
      · omega
  exact not_le.2 (lt_add_one n) (key h le_rfl)

end Canon
