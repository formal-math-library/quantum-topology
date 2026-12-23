/-
The shrinking of space towards the axis of the column.
-/
import Mathlib.Data.Real.Basic

/-!
# Shrinking towards the axis of the column

## Main definitions

* `SkeinStructure.GraphBasis.lateralShrink`: the map that shrinks the horizontal coordinates by
  a factor towards the middle of the unit square and keeps the height.
-/

noncomputable section

namespace SkeinStructure.GraphBasis

/-- The shrinking of space by the factor `η` towards the axis of the column. -/
def lateralShrink (η : ℝ) (p : (ℝ × ℝ × ℝ)) : (ℝ × ℝ × ℝ) :=
  (1 / 2 + η * (p.1 - 1 / 2), 1 / 2 + η * (p.2.1 - 1 / 2), p.2.2)

end SkeinStructure.GraphBasis
