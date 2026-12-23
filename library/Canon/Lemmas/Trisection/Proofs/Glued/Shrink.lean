/-
The radial map of the plane onto a disc.
-/
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.HandleCalculus.Corner.SectorTube
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The radial map onto a disc

The radial diffeomorphism of the plane onto a disc preserves orientation, angles and the half
plane.

## Main results

* `HandleCalculus.preserves_shrink`, `HandleCalculus.shrink_polar`,
  `HandleCalculus.shrink_mem_halfDisc`.
-/

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Trisection (polar halfDisc)

/-- The radial diffeomorphism onto a ball preserves orientation. -/
theorem preserves_shrink {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    (Manifold.Orientation.euclidean n).Preserves (Manifold.Orientation.euclidean n)
      (shrink ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  have hc : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin n) => ρ * (√(1 + ‖w‖ ^ 2))⁻¹) 0 :=
    (((differentiableAt_id.norm_sq ℝ).const_add 1).sqrt (by simp)).inv (by simp) |>.const_mul ρ
  have h0 : HasFDerivAt (shrink ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 :=
    (hc.hasFDerivAt.smul (hasFDerivAt_id 0)).congr_fderiv (by simp)
  refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun w =>
    Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => isLocalDiffeomorph_shrink hρ x) (mem_univ 0)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_) (mem_univ w)
  rw [h0.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
  exact pow_pos hρ _

theorem shrink_polar {ρ r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    shrink ρ (polar r θ) = polar (ρ * (√(1 + r ^ 2))⁻¹ * r) θ := by
  rw [shrink, smul_polar, norm_polar hr]

theorem shrink_mem_halfDisc {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ halfDisc) : shrink ρ w ∈ halfDisc :=
  ⟨(norm_shrink_lt hρ w).trans_le hρ1, mul_nonneg (by positivity) hw.2⟩

end HandleCalculus

end
