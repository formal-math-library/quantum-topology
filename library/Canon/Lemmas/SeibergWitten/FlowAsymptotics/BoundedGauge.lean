/-
A gauge in which the one-form of a pair is bounded by its curvature.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.SeibergWitten.Compactness.Cover

/-!
# Gauge transforms with small one-forms

Every pair on a closed three-manifold has a gauge transform whose one-form is bounded, in square
mean, by its exterior derivative: an exact two-form has a small primitive, and a closed one-form is
the form of a gauge transformation up to a bounded one.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_integral_gaugeField_sq_le`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold MeasureTheory MonopoleFloer Manifold.FrameHodge
open FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- Gauge transformations keep the exterior derivative of the one-form. -/
theorem frameCurl_gaugeField {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (k : Fin 3) (y : Y) :
    frameCurl he (fun k y => (gaugeField he u g x).1 y k) k y =
      frameCurl he (fun k y => x.1 y k) k y := by
  have ht (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (conj (g y) * frameDeriv e k g y).im :=
    Complex.imCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1)
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1))
  have h1 (k : Fin 3) : (fun y => (gaugeField he u g x).1 y k) =
      fun y => x.1 y k + (-2 : ℝ) * (conj (g y) * frameDeriv e k g y).im := funext fun y => by
    rw [← inv_eq_conj hg]
    simp only [gaugeField]
    ring
  have h2 (i k : Fin 3) : frameDeriv e i (fun y => (gaugeField he u g x).1 y k) y =
      frameDeriv e i (fun y => x.1 y k) y +
        (-2 : ℝ) * frameDeriv e i (fun y => (conj (g y) * frameDeriv e k g y).im) y := by
    have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (-2 : ℝ) * (conj (g y) * frameDeriv e k g y).im :=
      contMDiff_const.mul (ht k)
    rw [h1, frameDeriv_fun_add e i ((contMDiff_pi_space.1 hx.1 k).mdifferentiableAt (by simp))
      (h3.mdifferentiableAt (by simp))]
    exact congrArg _ (frameDeriv_clm_apply e i ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      ((ht k).mdifferentiableAt (by simp)))
  have h3 := frameDeriv_im_conj_mul_frameDeriv_sub he hg.1 hg.2 (k + 1) (k + 2) y
  simp only [frameCurl, h2, congrFun (h1 _) y, Fin.sum_univ_three] at h3 ⊢
  linear_combination (-2 : ℝ) * h3

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **A primitive of an exact two-form** is small in square mean. -/
theorem exists_frameCurl_eq_integral_norm_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Y → Fin 3 → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → ∃ b : Y → Fin 3 → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b ∧
        (∀ k y, frameCurl he (fun k y => b y k) k y = frameCurl he (fun k y => a y k) k y) ∧
          ∫ y, ‖b y‖ ^ 2 ∂frameVolume e ≤
            C * ∫ y, ∑ k, frameCurl he (fun k y => a y k) k y ^ 2 ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C, hC⟩ := exists_frameCurl_eq_eLpNorm_le finrank_euclideanSpace_fin he
  set V := frameVolume e univ ^ (1 / (2 : ENNReal).toReal - 1 / (6 : ENNReal).toReal)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  refine ⟨(C * V.toReal) ^ 2, by positivity, fun a ha => ?_⟩
  obtain ⟨b, hb, hbc, hb6⟩ := hC a ha
  refine ⟨b, hb, hbc, ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have hi {f : Y → Fin 3 → ℝ} (hf : Continuous f) : MemLp f (2 : ℕ) (frameVolume e) :=
    hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hac := (contMDiff_frameCurl_pi he ha).continuous
  have h1 := (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 6) (by norm_num)
    hb.continuous.aestronglyMeasurable).trans (mul_le_mul_left hb6 _)
  rw [← toReal_eLpNorm_pow two_ne_zero (hi hb.continuous)]
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hi hac).2.ne) hV) h1) 2).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_right_comm, mul_pow]
  refine mul_le_mul_of_nonneg_left ((toReal_eLpNorm_pow two_ne_zero (hi hac)).trans_le
    (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_frameVolume he
      (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hac).pow 2))
        (ae_of_all _ fun y => norm_sq_le_sum_sq _))) (sq_nonneg _)

/-- **A gauge in which the one-form is bounded by its curvature.** -/
theorem exists_integral_gaugeField_sq_le (hu0 : ∀ y, u y ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : MonopoleFloer.Field Y, IsSmoothField x → ∃ g ∈ gaugeGroup Y,
      ∫ y, ∑ k, (gaugeField he u g x).1 y k ^ 2 ∂frameVolume e ≤
        C * (1 + ∫ y, ∑ k, frameCurl he (fun k y => x.1 y k) k y ^ 2 ∂frameVolume e) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_frameCurl_eq_integral_norm_sq_le he
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨C₂, hC₂⟩ := exists_angularCoeffs_norm_add_smul_le hh horth hexp
  refine ⟨6 * (C₁ + ∫ y, (C₂ * ∑ j, ‖h j y‖) ^ 2 ∂frameVolume e), by positivity, fun x hx => ?_⟩
  obtain ⟨b, hb, hbc, hb1⟩ := hC₁ x.1 hx.1
  set c : Y → Fin 3 → ℝ := x.1 - b
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c := hx.1.sub hb
  have hcl (k : Fin 3) (y : Y) : frameCurl he (fun k y => c y k) k y = 0 := by
    have h (i k : Fin 3) : frameDeriv e i (fun y => x.1 y k) y =
        frameDeriv e i (fun y => b y k) y + frameDeriv e i (fun y => c y k) y := by
      rw [← frameDeriv_fun_add e i ((contMDiff_pi_space.1 hb k).mdifferentiableAt (by simp))
        ((contMDiff_pi_space.1 hc k).mdifferentiableAt (by simp))]
      simp [c]
    have h1 := hbc k y
    simp only [frameCurl, h, c, Pi.sub_apply, Fin.sum_univ_three] at h1 ⊢
    linear_combination -h1
  obtain ⟨c₀, f, hc₀, hf, hcf⟩ := exists_harmonic_add_frameDeriv he hc hcl
  set p : Fin n → ℝ := fun j => ∫ y, ∑ i, c₀ y i * h j y i ∂frameVolume e
  obtain ⟨l, ⟨F, hF, hF1, hFl⟩, hl⟩ := hC₂ (-p)
  refine ⟨_, mul_mem_gaugeGroup (exp_mem_gaugeGroup hf (1 / 2)) ⟨hF, hF1⟩, ?_⟩
  rw [← gaugeField_gaugeField hu0 ⟨hF, hF1⟩ (exp_mem_gaugeGroup hf (1 / 2)), gaugeField_exp hf]
  have h1 (y : Y) (k : Fin 3) : (gaugeField he u F (orbitPath he u x f (1 / 2))).1 y k =
      b y k - ∑ j, (-p + (4 * Real.pi) • l) j * h j y k := by
    have h2 := hFl y k
    have h3 := hcf y k
    have h4 := congrFun (congrFun (hexp c₀ hc₀) y) k
    rw [angularForm_apply_frame, inv_mul_eq_iff_eq_mul₀ (by positivity),
      ← inv_eq_conj (g := F) ⟨hF, hF1⟩] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h4
    change x.1 y k - 2 * (1 / 2 * frameDeriv e k f y) - 2 * ((F y)⁻¹ * frameDeriv e k F y).im = _
    simp only [h2, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    simp only [c, Pi.sub_apply] at h3
    linear_combination h3 + h4
  have h2 (y : Y) : ∑ k, (b y k - ∑ j, (-p + (4 * Real.pi) • l) j * h j y k) ^ 2 ≤
      6 * ‖b y‖ ^ 2 + 6 * (C₂ * ∑ j, ‖h j y‖) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (2 * ‖b y‖ ^ 2 + 2 * (C₂ * ∑ j, ‖h j y‖) ^ 2)
      fun k _ => ?_).trans_eq (by simp; ring)
    have h3 : |b y k - ∑ j, (-p + (4 * Real.pi) • l) j * h j y k| ≤
        ‖b y‖ + C₂ * ∑ j, ‖h j y‖ := by
      refine (abs_sub _ _).trans (add_le_add (norm_le_pi_norm (b y) k)
        ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul ((norm_le_pi_norm _ j).trans hl) (norm_le_pi_norm (h j y) k)
        (abs_nonneg _) ((norm_nonneg _).trans hl)
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    linarith [sq_nonneg (‖b y‖ - C₂ * ∑ j, ‖h j y‖)]
  have hhc (j : Fin n) : Continuous fun y => ‖h j y‖ :=
    (contMDiff_and_signature_eq_zero (hh j)).1.continuous.norm
  have hbi : Integrable (fun y => 6 * ‖b y‖ ^ 2) (frameVolume e) :=
    (integrable_frameVolume he (hb.continuous.norm.pow 2)).const_mul 6
  have hhi : Integrable (fun y => 6 * (C₂ * ∑ j, ‖h j y‖) ^ 2) (frameVolume e) :=
    (integrable_frameVolume he ((continuous_const.mul
      (continuous_finsetSum _ fun j _ => hhc j)).pow 2)).const_mul 6
  have hI : 0 ≤ ∫ y, ∑ k, frameCurl he (fun k y => x.1 y k) k y ^ 2 ∂frameVolume e :=
    integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : 0 ≤ ∫ y, (C₂ * ∑ j, ‖h j y‖) ^ 2 ∂frameVolume e := integral_nonneg fun y => sq_nonneg _
  simp only [h1]
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (hbi.add hhi) (ae_of_all _ h2)).trans ?_
  rw [integral_add' hbi hhi, integral_const_mul, integral_const_mul]
  have h3 := mul_nonneg hT hI
  linarith

end SeibergWitten.FlowAsymptotics
