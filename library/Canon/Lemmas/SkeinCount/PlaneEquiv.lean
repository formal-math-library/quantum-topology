/-
The complex coordinate of the model plane.
-/
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The complex coordinate of the model plane

* `SkeinsOnBranes.Disc.planeEquiv`
-/

noncomputable section

open Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Disc

/-- The complex coordinate of the model plane. -/
def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { planeCoord.toLinearMap with
      invFun := fun z => WithLp.toLp 2 ![z.im, z.re]
      left_inv := fun w => by
        ext i
        fin_cases i <;> simp [planeCoord_apply]
      right_inv := fun z => by
        apply Complex.ext <;> simp [planeCoord_apply] }

theorem planeEquiv_apply (w : EuclideanSpace ℝ (Fin 2)) : planeEquiv w = planeCoord w := rfl

theorem planeEquiv_symm_apply (z : ℂ) :
    planeEquiv.symm z = WithLp.toLp 2 ![z.im, z.re] := rfl

end SkeinsOnBranes.Disc
