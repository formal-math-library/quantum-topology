import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Radial scalings

Scaling each vector from a centre by a positive factor that does not decrease with its length is
a diffeomorphism of space whose differential has positive determinant.

## Main definitions

* `Canon.radialScaleAbout`

## Main results

* `Canon.radialScaleAbout_bijective`, `Canon.det_fderiv_radialScaleAbout_pos`
-/

noncomputable section

open Set Function Metric
open scoped RealInnerProductSpace ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vectors from `c` scaled by the function `f` of their squared lengths. -/
def radialScaleAbout (c : E) (f : ℝ → ℝ) (v : E) : E :=
  c + f (‖v - c‖ ^ 2) • (v - c)

variable {c : E} {f : ℝ → ℝ}

theorem norm_radialScaleAbout_sub (hpos : ∀ u, 0 < f u) (v : E) :
    ‖radialScaleAbout c f v - c‖ = f (‖v - c‖ ^ 2) * ‖v - c‖ := by
  rw [radialScaleAbout, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hpos _).le]

theorem contDiff_radialScaleAbout (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radialScaleAbout c f) :=
  contDiff_const.add ((hf.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)).smul
    (contDiff_id.sub contDiff_const))

theorem radialScaleAbout_injective (hpos : ∀ u, 0 < f u) (hmono : Monotone f) :
    Injective (radialScaleAbout c f) := fun v w h => by
  have hn : f (‖v - c‖ ^ 2) * ‖v - c‖ = f (‖w - c‖ ^ 2) * ‖w - c‖ := by
    rw [← norm_radialScaleAbout_sub hpos, ← norm_radialScaleAbout_sub hpos, h]
  have hlt : ∀ {s t : ℝ}, 0 ≤ s → s < t → f (s ^ 2) * s < f (t ^ 2) * t := fun hs hst =>
    (mul_le_mul_of_nonneg_right (hmono (pow_le_pow_left₀ hs hst.le 2)) hs).trans_lt
      (mul_lt_mul_of_pos_left hst (hpos _))
  have he : ‖v - c‖ = ‖w - c‖ := le_antisymm
    (not_lt.1 fun h' => (hlt (norm_nonneg _) h').ne' hn)
    (not_lt.1 fun h' => (hlt (norm_nonneg _) h').ne hn)
  rw [radialScaleAbout, radialScaleAbout, he, add_right_inj] at h
  exact sub_left_injective (smul_right_injective E (hpos _).ne' h)

/-- A radial scaling by a monotone positive factor is onto. -/
theorem radialScaleAbout_surjective (hf : Continuous f) (hpos : ∀ u, 0 < f u) (hmono : Monotone f) :
    Surjective (radialScaleAbout c f) := fun w => by
  set n := ‖w - c‖
  have hc : ContinuousOn (fun t => f (t ^ 2) * t) (Icc 0 (n / f 0)) :=
    ((hf.comp (continuous_pow 2)).mul continuous_id).continuousOn
  have h0 : n ≤ f ((n / f 0) ^ 2) * (n / f 0) := by
    calc n = f 0 * (n / f 0) := by field_simp [(hpos 0).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmono (sq_nonneg _))
        (div_nonneg (norm_nonneg _) (hpos 0).le)
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (div_nonneg (norm_nonneg _) (hpos 0).le) hc
    (show n ∈ Icc _ _ from ⟨by simp [n], h0⟩)
  simp only at hft
  refine ⟨c + (f (t ^ 2))⁻¹ • (w - c), ?_⟩
  have ht' : ‖(f (t ^ 2))⁻¹ • (w - c)‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos _).le),
      inv_mul_eq_iff_eq_mul₀ (hpos _).ne', hft]
  rw [radialScaleAbout, add_sub_cancel_left, ht', smul_smul, mul_inv_cancel₀ (hpos _).ne', one_smul,
    add_sub_cancel]

theorem radialScaleAbout_bijective (hf : Continuous f) (hpos : ∀ u, 0 < f u) (hmono : Monotone f) :
    Bijective (radialScaleAbout c f) :=
  ⟨radialScaleAbout_injective hpos hmono, radialScaleAbout_surjective hf hpos hmono⟩

/-- The differential of a radial scaling has positive determinant. -/
theorem det_fderiv_radialScaleAbout_pos [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ u, 0 < f u) (hmono : Monotone f) (v : E) :
    0 < LinearMap.det (fderiv ℝ (radialScaleAbout c f) v).toLinearMap := by
  have hd : ∀ v, fderiv ℝ (radialScaleAbout c f) v = f (‖v - c‖ ^ 2) • ContinuousLinearMap.id ℝ E +
      (deriv f (‖v - c‖ ^ 2) • (2 • innerSL ℝ (v - c))).smulRight (v - c) := fun v => by
    have hs : HasFDerivAt (fun x : E => x - c) (ContinuousLinearMap.id ℝ E) v :=
      (hasFDerivAt_id v).sub_const c
    exact ((((hf.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt v
      ((hasStrictFDerivAt_norm_sq (v - c)).hasFDerivAt.comp v hs)).smul hs).const_add c).fderiv
  have hne : ∀ v, LinearMap.det (fderiv ℝ (radialScaleAbout c f) v).toLinearMap ≠ 0 :=
      fun v h0 => by
    obtain ⟨u, hu, hu0⟩ := LinearMap.bot_lt_ker_of_det_eq_zero h0 |> (Submodule.ne_bot_iff _).1 ∘
      ne_of_gt
    refine hu0 ?_
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hd] at hu
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat] at hu
    set a := v - c
    have h1 := congrArg (⟪a, ·⟫) hu
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at h1
    have h2 : ⟪a, u⟫ = 0 := by
      have h3 : ⟪a, u⟫ * (f (‖a‖ ^ 2) + deriv f (‖a‖ ^ 2) * 2 * ‖a‖ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right (add_pos_of_pos_of_nonneg (hpos _)
        (mul_nonneg (mul_nonneg hmono.deriv_nonneg two_pos.le) (sq_nonneg _))).ne'
    rw [h2] at hu
    simpa [(hpos _).ne'] using hu
  have hc : Continuous fun v => LinearMap.det (fderiv ℝ (radialScaleAbout c f) v).toLinearMap :=
    ContinuousLinearMap.continuous_det.comp
      ((contDiff_radialScaleAbout hf).continuous_fderiv (by simp))
  have h0 : 0 < LinearMap.det (fderiv ℝ (radialScaleAbout c f) c).toLinearMap := by
    rw [hd]
    simp [LinearMap.det_smul, hpos]
  by_contra hv
  obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨v, not_lt.1 hv⟩ ⟨c, h0.le⟩
  exact hne w hw

end Canon
