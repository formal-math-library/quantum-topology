/-
The numbers of vertices and edges of a trivalent graph.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Trivalent graphs

The edges of a graph are given by their ends.  At a trivalent vertex three ends meet.

## Main results

* `Published3.two_mul_card_edges_of_trivalent`: twice the number of edges is three times the number
  of vertices.
-/

namespace Published3

/-- Twice the number of edges of a trivalent graph is three times the number of its vertices. -/
theorem two_mul_card_edges_of_trivalent {nV nE : ℕ} {ends : Fin nE → Bool → Fin nV}
    (h3 : ∀ v, (Finset.univ.filter fun h : Fin nE × Bool => ends h.1 h.2 = v).card = 3) :
    2 * nE = 3 * nV := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun h : Fin nE × Bool => ends h.1 h.2)
    (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  simp only [h3] at h
  simp at h
  omega

end Published3
