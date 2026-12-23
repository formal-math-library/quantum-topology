/-
The coordinates in which the twist-spun trefoil is projected.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The coordinates of the model

The model of the twist-spun trefoil is the spun surface with the coordinates `(x, z cos θ,
z sin θ, y)`: the height is the coordinate orthogonal to the plane of the legs.

## Main definitions

* `SurfaceKnot.TwistSpun.modelCoordinates`: the cyclic exchange of three coordinates.
-/

noncomputable section

namespace SurfaceKnot.TwistSpun

/-- The exchange `(a₀, a₁, a₂, a₃) ↦ (a₀, a₂, a₃, a₁)` of coordinates of `ℝ⁴`. -/
def modelCoordinates : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => !₂[a 0, a 2, a 3, a 1]
      invFun := fun a => !₂[a 0, a 3, a 1, a 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun r a => by ext i; fin_cases i <;> simp
      left_inv := fun a => by ext i; fin_cases i <;> simp
      right_inv := fun a => by ext i; fin_cases i <;> simp }

theorem modelCoordinates_apply (a : EuclideanSpace ℝ (Fin 4)) :
    modelCoordinates a = !₂[a 0, a 2, a 3, a 1] := rfl

/-- The exchange preserves orientation. -/
theorem det_modelCoordinates :
    (modelCoordinates : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).det = 1 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (modelCoordinates : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).toLinearMap =
      !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, modelCoordinates_apply]
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

end SurfaceKnot.TwistSpun

end
