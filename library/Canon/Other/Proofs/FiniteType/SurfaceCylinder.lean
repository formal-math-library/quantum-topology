import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The cylinder over a surface

`Σ × [0, 1]` is a three-dimensional manifold with boundary, modelled on three-space.

## Main definitions

* `Canon.surfaceCylinderModel`: the model in three-space of `Σ × [0, 1]`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- A vector of the plane and one of the line as a vector of space, the line last.
-/
def planeLineEquiv :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1 0, p.1 1, p.2 0]
      invFun := fun x => (!₂[x 0, x 1], !₂[x 2])
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by ext i <;> fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

/-- The model in three-space of the cylinder `Σ × [0, 1]` over a surface: the plane first, then
the height.

-/
abbrev surfaceCylinderModel {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (ModelProd H (EuclideanHalfSpace 1)) :=
  (I.prod (𝓡∂ 1)).transContinuousLinearEquiv planeLineEquiv

end Canon
