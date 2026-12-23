/-
The matrix of the derivative of a function of parameters and coordinates in the coordinates.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Orientation

/-!
# Derivatives in the coordinate directions

For functions `η` with values in `ℂ^m` on parameters and coordinates, the matrix of the derivative
in the coordinates.

## Main definitions

* `FarTopology.SkeinFloer.coordDerivMatrix`.
-/

open Matrix

noncomputable section

namespace FarTopology.SkeinFloer

variable {d n m : ℕ}

/-- The derivative of `η` in the coordinate directions, as a matrix. -/
def coordDerivMatrix (η : Coord d × Coord n → Fin m → ℂ) (w : Coord d × Coord n) :
    Matrix (Fin m) (Fin n) ℂ :=
  LinearMap.toMatrix'
    ((fderiv ℂ η w).comp (ContinuousLinearMap.inr ℂ (Coord d) (Coord n))).toLinearMap

/-- The matrix applied to a vector. -/
theorem coordDerivMatrix_mulVec (η : Coord d × Coord n → Fin m → ℂ) (w : Coord d × Coord n)
    (a : Coord n) : coordDerivMatrix η w *ᵥ a = fderiv ℂ η w (0, a) := by
  rw [coordDerivMatrix, LinearMap.toMatrix'_mulVec]
  rfl

end FarTopology.SkeinFloer

end
