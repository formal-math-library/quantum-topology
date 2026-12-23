/-
Relabelling the corners of a tetrahedron.
-/
import Canon.Lemmas.NormalSurface.GluingPieces

/-!
# Relabelled points of a tetrahedron

A permutation of the corners moves the points of a tetrahedron, by their coordinates.

* `NormalSurface.permPoint`: a relabelling of the corners.
-/

namespace NormalSurface

/-- The tetrahedron with its corners relabelled by `σ`. -/
def permPoint (σ : Equiv.Perm (Fin 4)) : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4) where
  toFun x := ⟨fun i => (x : Fin 4 → ℝ) (σ.symm i), fun i => coord_nonneg x _,
    (Equiv.sum_comp σ.symm _).trans (coord_sum x)⟩
  invFun x := ⟨fun i => (x : Fin 4 → ℝ) (σ i), fun i => coord_nonneg x _,
    (Equiv.sum_comp σ _).trans (coord_sum x)⟩
  left_inv x := DFunLike.ext _ _ fun i => congrArg (x : Fin 4 → ℝ) (σ.symm_apply_apply i)
  right_inv x := DFunLike.ext _ _ fun i => congrArg (x : Fin 4 → ℝ) (σ.apply_symm_apply i)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (σ.symm i)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (σ i)).comp continuous_subtype_val

/-- The relabelled coordinates. -/
theorem permPoint_apply (σ : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    (permPoint σ x : Fin 4 → ℝ) (σ i) = (x : Fin 4 → ℝ) i := by
  show (x : Fin 4 → ℝ) (σ.symm (σ i)) = _
  rw [σ.symm_apply_apply]

end NormalSurface
