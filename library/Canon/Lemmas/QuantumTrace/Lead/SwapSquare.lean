/-
The half-square of the plane on which the planar models of the swap charts are controlled.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The half-square of the swap charts

A swap chart of a triangle (`Skein.IsSwapChart`) is built from a map of the plane which is only
controlled on the half-square `[0, 4] × [-4, 4]`: a neighbourhood, in the closed half-plane, of
the standard half-disc `[0, 3] × [-3, 3]`.  This file fixes that set.

## Main definitions

* `Skein.swapSquare`: the half-square `[0, 4] × [-4, 4]` of the plane.
-/

namespace Skein

/-- The half-square `[0, 4] × [-4, 4]` of the plane. -/
def swapSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 4 ∧ |x 1| ≤ 4}

end Skein
