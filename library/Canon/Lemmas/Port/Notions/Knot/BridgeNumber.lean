import Canon.Lemmas.Port.Knot.Move
import Canon.Lemmas.Port.Notions.FiniteType.Kontsevich.MorseKnot
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The bridge number

The bridge number of a knot is the least number of maxima of the height on a Morse knot isotopic
to it. Every knot is isotopic to a Morse knot, so the minimum is over a non-empty set.
-/

noncomputable section

open Set

namespace Port

namespace Knot

/-- The number of local maxima of the height on one turn of a knot.

-/
def numMaxima (K : Knot) : ℕ :=
  {s ∈ Ico (0 : ℝ) 1 | IsLocalMax (Kontsevich.height ∘ K.curve) s}.ncard

end Knot

end Port
