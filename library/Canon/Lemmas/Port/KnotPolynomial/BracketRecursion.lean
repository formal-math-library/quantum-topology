import Canon.Lemmas.Port.Knot.SmoothingCircles
import Canon.Lemmas.Port.Notions.Knot.Diagram.Smoothing
import Canon.Lemmas.Port.Notions.Knot.Diagram.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Ring.NegOnePow
import Canon.Lemmas.Port.Knot.ClassCount
import Canon.Lemmas.Port.Knot.DiagramIso
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The bracket recursion at a crossing

The states split by the smoothing at one crossing, so a bracket is `A` times that of the
`A`-smoothed diagram plus `A⁻¹` times that of the `B`-smoothed one.
-/

noncomputable section

open LaurentPolynomial Finset

namespace Port.UnorientedDiagram

variable (D : UnorientedDiagram) (c : Fin D.numCrossings)

/-- The crossings other than `c`, as an embedding. -/
def awayEmbedding : Fin (D.numCrossings - 1) ↪ Fin D.numCrossings :=
  (skipEquiv c).symm.toEmbedding.trans (Function.Embedding.subtype _)

/-- A smoothing of a diagram with a crossing is not empty. -/
theorem smooth_numCrossings_ne_zero_or (b : Bool) :
    (D.smooth c b).numCrossings ≠ 0 ∨ (D.smooth c b).numFreeCircles ≠ 0 := by
  by_contra h
  simp only [not_or, ne_eq, not_not] at h
  have hD : 1 ≤ D.stateCircles (D.extendState c b ∅) :=
    D.one_le_stateCircles (Or.inl (Nat.pos_iff_ne_zero.1 c.pos)) _
  rw [← D.stateCircles_smooth c b ∅] at hD
  have hcl : IsEmpty (Fin (D.smooth c b).numCrossings) := by rw [h.1]; infer_instance
  simp [stateCircles, numClassesUnder, univ_eq_empty, h.2] at hD

end Port.UnorientedDiagram
