import Canon.Lemmas.Port.Notions.Skein.ChekhovFock.Gluing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The skew adjacency matrix under a diagonal exchange

The matrix is a sum over the faces, so exchanging the diagonal of a square changes it by an
explicit bilinear expression in the row of the exchanged edge.

## Main results

* `Port.TriangleGluing.skewAdjacency_row_of_square`
* `Port.TriangleGluing.skewAdjacency_of_exchange`
* `Port.TriangleGluing.isSquare_unique`
-/

namespace Port

variable {E F F' : Type*}

namespace TriangleGluing

variable [DecidableEq E]

/-- The contribution of the corners of one face to `σ h g`. -/
def faceSkew (t : Fin 3 → E) (h g : E) : ℤ :=
  ∑ n, ((if t (n + 1) = h ∧ t n = g then 1 else 0) - if t (n + 1) = g ∧ t n = h then 1 else 0)

variable {G : TriangleGluing E F} {i j k l m : E} {T₁ T₂ : F}

omit [DecidableEq E] in
/-- An edge is a side of at most two darts. -/
theorem incidences_eq_or_eq_or_eq {e : E} {a b c : F × Fin 3} (ha : G.side a.1 a.2 = e)
    (hb : G.side b.1 b.2 = e) (hc : G.side c.1 c.2 = e) : a = b ∨ a = c ∨ b = c := by
  classical
  by_contra! h
  have h3 : ({a, b, c} : Set (F × Fin 3)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨a, b, c, h.1, h.2.1, h.2.2, rfl⟩
  have hsub : ({a, b, c} : Set (F × Fin 3)) ⊆ {p | G.side p.1 p.2 = e} := by
    rintro p (rfl | rfl | rfl) <;> assumption
  have hne : {p : F × Fin 3 | G.side p.1 p.2 = e}.ncard ≠ 0 := by
    rcases G.ncard_incidences e with h' | h' <;> omega
  have := Set.ncard_le_ncard hsub (Set.finite_of_ncard_ne_zero hne)
  rcases G.ncard_incidences e with h' | h' <;> omega

/-- The number of times an edge is one of the sides `k, m`, less twice whether it is `i`. -/
def exchangeShift (i k m h : E) : ℤ :=
  (if k = h then 1 else 0) + (if m = h then 1 else 0) - 2 * if i = h then 1 else 0

end TriangleGluing

end Port
