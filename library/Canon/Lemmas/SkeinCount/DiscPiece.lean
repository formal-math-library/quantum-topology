/-
The plane as a part of the closed disc.
-/
import Canon.Lemmas.SkeinCount.DiscMaps
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The plane in the disc

The contraction `w ↦ w (1 + 16|w|²)^(-1/2)` is an orientation preserving diffeomorphism of the plane
onto the disc of radius `1/4`, which is a part of the closed unit disc.

## Main definitions and results

* `SkeinsOnBranes.Disc.shrink`: the contraction.
* `SkeinsOnBranes.Disc.ofPlane`: the same as a map to the closed disc.
* `SkeinsOnBranes.Disc.det_ofPlane_pos`: it preserves orientation.
-/

noncomputable section

open Set Filter Topology Module
open Canon.Models.CayleyDisc EuclideanHalfSpace
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Disc

/-- The contraction of the plane. -/
def shrink (w : ℂ) : ℂ :=
  (Real.sqrt (1 + 16 * Complex.normSq w))⁻¹ • w

theorem contDiff_normSq : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w := by
  simp only [Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem normSq_smul (c : ℝ) (w : ℂ) : Complex.normSq (c • w) = c ^ 2 * Complex.normSq w := by
  rw [Complex.real_smul, map_mul, Complex.normSq_ofReal, sq]

private theorem one_add_pos (w : ℂ) : 0 < 1 + 16 * Complex.normSq w := by
  linarith [Complex.normSq_nonneg w]

theorem normSq_shrink (w : ℂ) :
    Complex.normSq (shrink w) = Complex.normSq w / (1 + 16 * Complex.normSq w) := by
  rw [shrink, normSq_smul, inv_pow, Real.sq_sqrt (one_add_pos w).le, inv_mul_eq_div]

theorem normSq_shrink_lt (w : ℂ) : Complex.normSq (shrink w) < 1 / 16 := by
  rw [normSq_shrink, div_lt_iff₀ (one_add_pos w)]
  linarith

/-- The inverse of the contraction. -/
def swell (v : ℂ) : ℂ :=
  (Real.sqrt (1 - 16 * Complex.normSq v))⁻¹ • v

theorem swell_shrink (w : ℂ) : swell (shrink w) = w := by
  have h := one_add_pos w
  rw [swell, normSq_shrink, show 1 - 16 * (Complex.normSq w / (1 + 16 * Complex.normSq w)) =
    (1 + 16 * Complex.normSq w)⁻¹ by field_simp; ring, Real.sqrt_inv, inv_inv, shrink, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem normSq_swell {v : ℂ} (hv : Complex.normSq v < 1 / 16) :
    Complex.normSq (swell v) = Complex.normSq v / (1 - 16 * Complex.normSq v) := by
  rw [swell, normSq_smul, inv_pow, Real.sq_sqrt (by linarith), inv_mul_eq_div]

theorem shrink_swell {v : ℂ} (hv : Complex.normSq v < 1 / 16) : shrink (swell v) = v := by
  have h : 0 < 1 - 16 * Complex.normSq v := by linarith
  rw [shrink, normSq_swell hv, show 1 + 16 * (Complex.normSq v / (1 - 16 * Complex.normSq v)) =
    (1 - 16 * Complex.normSq v)⁻¹ by field_simp; ring, Real.sqrt_inv, inv_inv, swell, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem contDiff_shrink : ContDiff ℝ ∞ shrink :=
  contDiff_iff_contDiffAt.2 fun w =>
    (((contDiffAt_const.add (contDiffAt_const.mul contDiff_normSq.contDiffAt)).sqrt
      (one_add_pos w).ne').inv (Real.sqrt_pos.2 (one_add_pos w)).ne').smul contDiffAt_id

theorem contDiffAt_swell {v : ℂ} (hv : Complex.normSq v < 1 / 16) : ContDiffAt ℝ ∞ swell v := by
  have h : 0 < 1 - 16 * Complex.normSq v := by linarith
  exact (((contDiffAt_const.sub (contDiffAt_const.mul contDiff_normSq.contDiffAt)).sqrt
    h.ne').inv (Real.sqrt_pos.2 h).ne').smul contDiffAt_id

/-- The contraction has positive determinant. -/
theorem det_fderiv_shrink_pos (w : ℂ) : 0 < (fderiv ℝ shrink w).det := by
  have hcont : Continuous fun z => (fderiv ℝ shrink z).det :=
    ContinuousLinearMap.continuous_det.comp (contDiff_shrink.continuous_fderiv (by simp))
  have hne : ∀ z, (fderiv ℝ shrink z).det ≠ 0 := fun z => by
    have hd := (contDiffAt_swell (normSq_shrink_lt z)).differentiableAt (by simp)
    have hc := hd.hasFDerivAt.comp z ((contDiff_shrink.differentiable (by simp)) z).hasFDerivAt
    rw [show swell ∘ shrink = id from funext swell_shrink] at hc
    have key := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ))
      (hc.unique (hasFDerivAt_id z))
    change LinearMap.det ((fderiv ℝ swell (shrink z) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
      (fderiv ℝ shrink z : ℂ →ₗ[ℝ] ℂ)) = LinearMap.det LinearMap.id at key
    rw [LinearMap.det_comp, LinearMap.det_id] at key
    exact right_ne_zero_of_mul_eq_one key
  have h0 : HasFDerivAt shrink (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h1 : DifferentiableAt ℝ (fun v : ℂ => (Real.sqrt (1 + 16 * Complex.normSq v))⁻¹) 0 :=
      (((differentiableAt_const _).add ((differentiableAt_const _).mul
        ((contDiff_normSq.differentiable (by simp)) _))).sqrt (one_add_pos 0).ne').inv
          (Real.sqrt_pos.2 (one_add_pos 0)).ne'
    refine (h1.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
    ext1 v
    simp
  by_contra hle
  have h1 : (fderiv ℝ shrink 0).det = 1 := by
    rw [h0.fderiv]
    exact LinearMap.det_id
  obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ w) (mem_univ 0)
    hcont.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, h1 ▸ zero_le_one⟩)
  exact hne z hz

/-- The plane as a part of the disc. -/
def ofPlane (w : ℂ) : Surface :=
  ⟨shrink w, mem_closedBall_zero_iff.2 <| by
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm]
    linarith [normSq_shrink_lt w]⟩

theorem val_ofPlane (w : ℂ) : val (ofPlane w) = shrink w := rfl

theorem range_ofPlane : range ofPlane = {p | Complex.normSq (val p) < 1 / 16} := by
  ext p
  refine ⟨?_, fun hp => ⟨swell (val p), val_injective (shrink_swell hp)⟩⟩
  rintro ⟨w, rfl⟩
  exact normSq_shrink_lt w

/-- The inclusion of the plane is smooth. -/
theorem contMDiff_ofPlane : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ofPlane := fun _ =>
  contMDiffWithinAt_of_val contDiff_shrink.contDiffAt (Eventually.of_forall val_ofPlane) (val_ofPlane _)

/-- The inclusion of the plane preserves orientation. -/
theorem det_ofPlane_pos (w : ℂ) :
    0 < LinearMap.det ((fderiv ℝ (toComplex ∘ chartAt (EuclideanHalfSpace 2) (ofPlane w) ∘ ofPlane) w :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) :=
  det_chartAt_pos ((contDiff_shrink.differentiable (by simp)) w).hasFDerivAt (det_fderiv_shrink_pos w)
    (Eventually.of_forall val_ofPlane)

end SkeinsOnBranes.Disc
