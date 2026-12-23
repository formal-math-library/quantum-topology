/-
The thickened standard disc of the half-space is a normal thickening.
-/
import Canon.Lemmas.Manifold.HalfSpaceDiscModel
import Canon.Manifold.ImmersedSurface

/-!
# The normal thickening of the standard disc

The thickened standard disc restricts to the standard disc, has bijective differential over the
closed disc and meets the boundary exactly over the circle.

## Main results

* `Manifold.HalfSpace.DiscModel.isNormalThickening_thick`: it is a normal thickening of the disc.
* `Manifold.HalfSpace.DiscModel.isNormalThickening_thick_linear`: so it is in any linear
  coordinates of the normal plane.
-/

open Set Function Filter
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold.HalfSpace.DiscModel

/-- The rescaled standard disc thickens it. -/
theorem isNormalThickening_thick : IsNormalThickening disc thick where
  contMDiffOn := by
    refine contMDiffOn_symm_comp ?_ fun y hy =>
      thickCoord_zero_nonneg (mem_closedBall_zero_iff.1 hy.1)
    exact (contDiff_thickCoord.comp_contMDiff
      (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn
  bijective_mfderivWithin x hx v := by
    have hd : HasMFDerivWithinAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) thickCoord
        (Metric.closedBall 0 1 ×ˢ univ) (x, v) (fderiv ℝ thickCoord (x, v)) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ((contDiff_thickCoord.differentiable (by simp)) (x, v)).hasFDerivAt.hasFDerivWithinAt
        |>.hasMFDerivWithinAt
    have h : mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) thick
        (Metric.closedBall 0 1 ×ˢ univ) (x, v) = fderiv ℝ thickCoord (x, v) :=
      (hasMFDerivWithinAt_symm_comp hd (thickCoord_zero_nonneg (mem_closedBall_zero_iff.1 hx))
        fun y hy => thickCoord_zero_nonneg (mem_closedBall_zero_iff.1 hy.1)).mfderivWithin
        (uniqueMDiffWithinAt_closedDisc_prod hx)
    rw [h]
    exact bijective_fderiv_thickCoord (p := (x, v)) (mem_closedBall_zero_iff.1 hx)
  apply_zero _ _ := rfl
  mem_boundary_iff x hx v := by
    rw [HalfSpace.mem_boundary_iff, val_thick (p := (x, v)) (mem_closedBall_zero_iff.1 hx),
      mem_sphere_zero_iff_norm]
    exact thickCoord_zero_eq_zero_iff

/-- In linear coordinates of the normal plane the thickened disc still thickens it. -/
theorem isNormalThickening_thick_linear
    (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsNormalThickening disc fun p => thick (p.1, A p.2) where
  contMDiffOn := by
    refine isNormalThickening_thick.contMDiffOn.comp
      (contMDiffOn_fst.prodMk (A.contDiff.contMDiff.comp contMDiff_snd).contMDiffOn) ?_
    exact fun p hp => ⟨hp.1, mem_univ _⟩
  bijective_mfderivWithin x hx v := by
    let B : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.id ℝ _).prodMap (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] _)
    have hd : HasMFDerivWithinAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (thickCoord ∘ B) (Metric.closedBall 0 1 ×ˢ univ) (x, v)
        ((fderiv ℝ thickCoord (x, A v)).comp B) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (((contDiff_thickCoord.differentiable (by simp)) (x, A v)).hasFDerivAt.comp (x, v)
        B.hasFDerivAt).hasFDerivWithinAt.hasMFDerivWithinAt
    have h : mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (fun p => thick (p.1, A p.2))
        (Metric.closedBall 0 1 ×ˢ univ) (x, v) = (fderiv ℝ thickCoord (x, A v)).comp B :=
      (hasMFDerivWithinAt_symm_comp hd
        (thickCoord_zero_nonneg (p := (x, A v)) (mem_closedBall_zero_iff.1 hx))
        fun y hy => thickCoord_zero_nonneg (p := (y.1, A y.2))
          (mem_closedBall_zero_iff.1 hy.1)).mfderivWithin
        (uniqueMDiffWithinAt_closedDisc_prod hx)
    rw [h]
    exact (bijective_fderiv_thickCoord (p := (x, A v)) (mem_closedBall_zero_iff.1 hx)).comp
      (Bijective.prodMap bijective_id A.bijective)
  apply_zero x _ := by
    simp only [map_zero]
    rfl
  mem_boundary_iff x hx v := isNormalThickening_thick.mem_boundary_iff x hx (A v)

end Manifold.HalfSpace.DiscModel

end
