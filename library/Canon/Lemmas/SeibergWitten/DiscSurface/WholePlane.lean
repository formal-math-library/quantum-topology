/-
The equation of Cauchy and Riemann on the whole plane, up to small errors.
-/
import Canon.Lemmas.FloerAnalysis.TR.Carleman
import Canon.Lemmas.MeasurableRiemannMapping.CauchyTransform
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneSolvable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The equation of Cauchy and Riemann on the whole plane

The Cauchy transform solves the equation of Cauchy and Riemann on the plane.  Its solutions tend to
zero at infinity, and faster if the right side has integral zero.  So they can be cut off far away.

## Main results

* `SeibergWitten.DiscSurface.exists_isPlaneSolvable_closedBall`: solutions with compact support.
* `SeibergWitten.DiscSurface.exists_planeAdjoint_near`: solutions of the adjoint equation.
-/

open Complex MeasureTheory Metric Set
open MeasurableRiemann StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.DiscSurface

/-- Functions with compact support are bounded by their derivative of Cauchy and Riemann. -/
private theorem integral_norm_sq_le {ρ : ℝ} {v : ℂ → ℂ} (hv : IsPlaneTest (closedBall 0 ρ) v) :
    ∫ z, ‖v z‖ ^ 2 ≤ Real.exp (2 * ρ ^ 2) * ∫ z, ‖fderiv ℝ v z 1 + I * fderiv ℝ v z I‖ ^ 2 := by
  set D : ℂ → ℂ := fun z => fderiv ℝ v z 1 + I * fderiv ℝ v z I with hD
  have h0 (w u : ℂ) : fderiv ℝ (fun z : ℂ => z.re ^ 2) w u = 2 * w.re * u.re := by
    have h1 : HasFDerivAt (fun z : ℂ => z.re ^ 2) _ w := reCLM.hasFDerivAt.pow 2
    rw [h1.fderiv]
    simp
  have h1 := FloerAnalysis.carleman_estimate (innerSL ℝ) (fun a b => real_inner_comm b a)
    (fun a => real_inner_self_nonneg) (I • ContinuousLinearMap.id ℝ ℂ) (fun a b => by
      change inner ℝ (I * a) (I * b) = inner ℝ a b
      simp [Complex.inner]) (fun a => by simp [← mul_assoc]) (φ := fun z => z.re ^ 2)
      (reCLM.contDiff.pow 2) (hv.contDiff.of_le (by norm_cast)) hv.hasCompactSupport 1
  have h2 (z : ℂ) : fderiv ℝ (fun w => fderiv ℝ (fun z : ℂ => z.re ^ 2) w 1) z 1 +
      fderiv ℝ (fun w => fderiv ℝ (fun z : ℂ => z.re ^ 2) w I) z I = 2 := by
    simp only [h0]
    have h3 : HasFDerivAt (fun z : ℂ => 2 * z.re) _ z := reCLM.hasFDerivAt.const_mul 2
    simp [h3.fderiv]
  simp only [h2] at h1
  have h3 (z : ℂ) : D z = 0 ∨ z ∈ closedBall 0 ρ := or_iff_not_imp_right.2 fun hz => by
    have h3 : fderiv ℝ v z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hz (hv.tsupport_subset (tsupport_fderiv_subset ℝ h))
    simp [hD, h3]
  have hv' (w : ℂ) : Continuous fun z => fderiv ℝ v z w :=
    (hv.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc : Continuous D := (hv' 1).add (continuous_const.mul (hv' I))
  have hDs : HasCompactSupport D := .of_support_subset_isCompact (isCompact_closedBall 0 ρ)
    fun z hz => (h3 z).resolve_left hz
  have i (f : ℂ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) {r : ℂ → ℝ}
      (hr : Continuous r) : Integrable fun z => r z * ‖f z‖ ^ 2 :=
    (hr.mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
      (hc.mono fun z hz h => hz (by simp [h]))
  have hn (a : ℂ) : innerSL ℝ a a = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
  have h4 (z : ℂ) : fderiv ℝ v z 1 + (I • ContinuousLinearMap.id ℝ ℂ) (fderiv ℝ v z I) = D z := rfl
  simp only [hn, h4, mul_one, ← integral_const_mul] at h1
  refine le_trans (integral_mono ?_ ?_ fun z => ?_) (h1.trans ?_)
  · simpa using i v hv.contDiff.continuous hv.hasCompactSupport (r := fun _ => 1) continuous_const
  · have := i v hv.contDiff.continuous hv.hasCompactSupport
      (r := fun z => 2 * (2 * Real.exp (2 * z.re ^ 2))) (by fun_prop)
    simpa only [mul_assoc] using this
  · have h5 := Real.one_le_exp (show 0 ≤ 2 * z.re ^ 2 by positivity)
    dsimp only
    nlinarith [sq_nonneg ‖v z‖]
  · rw [← integral_const_mul]
    refine integral_mono (i D hDc hDs (by fun_prop)) (i D hDc hDs continuous_const) fun z => ?_
    rcases h3 z with h5 | h5
    · simp [h5]
      positivity
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
      have h6 := (abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 h5)
      nlinarith [sq_abs z.re, abs_nonneg z.re]

/-- **A cut-off of the Cauchy transform** nearly solves the equation of Cauchy and Riemann. -/
private theorem exists_near_transform : ∃ C : ℝ, ∀ {R N : ℝ} {σ : ℂ → ℂ}, 0 < R →
    IsPlaneTest (closedBall 0 R) σ → (∀ z, R ≤ ‖z‖ → ‖cauchyTransform σ z‖ ≤ N) →
      ∃ v, IsPlaneTest (closedBall 0 (2 * R)) v ∧
        ∀ z, ‖fderiv ℝ v z 1 + I * fderiv ℝ v z I - σ z‖ ≤ C * N / R ∧
          (2 * R < ‖z‖ → fderiv ℝ v z 1 + I * fderiv ℝ v z I - σ z = 0) := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨K, hK⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (b.contDiff.continuous_fderiv one_ne_zero)
  refine ⟨K, fun {R N σ} hR hσ hN => ?_⟩
  obtain ⟨hu, hub⟩ := contDiff_cauchyTransform hσ.contDiff hσ.hasCompactSupport
  set u := cauchyTransform σ
  let χ (z : ℂ) : ℝ := b (R⁻¹ • z)
  have hχ : ContDiff ℝ ∞ χ := b.contDiff.comp (contDiff_const_smul _)
  have hRz (z : ℂ) : ‖R⁻¹ • z‖ = ‖z‖ / R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div]
  have h1 {z : ℂ} (hz : ‖z‖ ≤ R) : χ z = 1 := b.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, hRz]
    exact (div_le_one hR).2 hz)
  have h2 {z : ℂ} (hz : 2 * R ≤ ‖z‖) : χ z = 0 := b.zero_of_le_dist (by
    rw [dist_zero_right, hRz]
    exact (le_div_iff₀ hR).2 hz)
  have hχ' (z w : ℂ) : ‖fderiv ℝ χ z w‖ ≤ K / R * ‖w‖ := by
    have h3 : fderiv ℝ χ z = R⁻¹ • fderiv ℝ b (R⁻¹ • z) := fderiv_comp_smul _
    rw [h3, smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), div_eq_inv_mul,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ b _).le_of_opNorm_le (hK _) _) (inv_nonneg.2 hR.le)
  let v (z : ℂ) : ℂ := χ z • (2⁻¹ * u z)
  have hv0 {z : ℂ} (hz : 2 * R ≤ ‖z‖) : v z = 0 := by simp [v, h2 hz]
  have hs : tsupport v ⊆ closedBall 0 (2 * R) := closure_minimal (fun z hz => by
    rw [mem_closedBall_zero_iff]
    exact not_lt.1 fun h => hz (hv0 h.le)) isClosed_closedBall
  refine ⟨v, ⟨hχ.smul (contDiff_const.mul hu), (isCompact_closedBall 0 (2 * R)).of_isClosed_subset
    (isClosed_tsupport v) hs, hs⟩, fun z => ?_⟩
  have hd (w : ℂ) : fderiv ℝ v z w =
      χ z • (2⁻¹ * fderiv ℝ u z w) + fderiv ℝ χ z w • (2⁻¹ * u z) := by
    have h3 : HasFDerivAt v _ z := (hχ.differentiable (by simp) z).hasFDerivAt.smul
      ((hu.differentiable (by simp) z).hasFDerivAt.const_mul 2⁻¹)
    rw [h3.fderiv]
    simp
  have he : fderiv ℝ v z 1 + I * fderiv ℝ v z I - σ z =
      2⁻¹ * u z * (fderiv ℝ χ z 1 + I * fderiv ℝ χ z I) := by
    have h3 : χ z * σ z = σ z := by
      rcases le_or_gt ‖z‖ R with h | h
      · rw [h1 h, ofReal_one, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport fun h' =>
          h.not_ge (mem_closedBall_zero_iff.1 (hσ.tsupport_subset h')), mul_zero]
    have h4 := hub z
    rw [wirtingerBar] at h4
    rw [hd, hd]
    simp only [real_smul]
    linear_combination χ z * h4 + h3
  have h0 {c : ℝ} (h : χ =ᶠ[𝓝 z] fun _ => c) : fderiv ℝ v z 1 + I * fderiv ℝ v z I - σ z = 0 := by
    rw [he, h.fderiv_eq]
    simp
  refine ⟨?_, fun hz => h0 (c := 0) ?_⟩
  · have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN R (by simp [abs_of_pos hR]))
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    rcases lt_or_ge ‖z‖ R with h | h
    · rw [h0 (c := 1), norm_zero]
      · positivity
      · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with w hw
        exact h1 (le_of_lt hw)
    · have h3 : ‖(fderiv ℝ χ z 1 + I * fderiv ℝ χ z I : ℂ)‖ ≤ K / R + K / R := by
        refine norm_add_le_of_le ?_ ?_
        · simpa using hχ' z 1
        · simpa using hχ' z I
      rw [he, norm_mul, norm_mul, norm_inv, Complex.norm_two]
      calc _ ≤ 2⁻¹ * N * (K / R + K / R) := by
            gcongr
            exact hN z h
        _ = _ := by ring
  · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact h2 (le_of_lt hw)

/-- The mean of a function is bounded by its mean square. -/
private theorem integral_norm_le {R : ℝ} {f : ℂ → ℂ} (hf : IsPlaneTest univ f)
    (h0 : ∀ z ∉ closedBall 0 R, f z = 0) :
    ∫ z, ‖f z‖ ≤ volume.real (closedBall (0 : ℂ) R) + ∫ z, ‖f z‖ ^ 2 := by
  have h1 : Integrable ((closedBall (0 : ℂ) R).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have h2 := integrable_norm_sq hf.contDiff.continuous hf.hasCompactSupport
  have h3 := integral_add h1 h2
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one] at h3
  rw [← h3]
  refine integral_mono (hf.contDiff.continuous.integrable_of_hasCompactSupport
    hf.hasCompactSupport).norm (h1.add h2) fun z => ?_
  by_cases hz : z ∈ closedBall 0 R
  · simp only [indicator_of_mem hz]
    nlinarith [sq_nonneg (‖f z‖ - 1)]
  · simp [h0 z hz, indicator_of_notMem hz]

/-- Functions that are small on a ball and vanish off it. -/
private theorem integral_mul_norm_sq_le {R e W : ℝ} {E : ℂ → ℂ} {w : ℂ → ℝ} (hR : 0 ≤ R)
    (hW : 0 ≤ W) (hw : ∀ z, ‖z‖ ≤ R → |w z| ≤ W) (hE : ∀ z, ‖E z‖ ≤ e)
    (h0 : ∀ z, R < ‖z‖ → E z = 0) : ∫ z, w z * ‖E z‖ ^ 2 ≤ W * e ^ 2 * (4 * R ^ 2) := by
  have h1 : volume.real (closedBall (0 : ℂ) R) ≤ 4 * R ^ 2 := by
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR, mul_comm]
    exact mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg R)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : ℂ) R)
    fun z hz => by simp [h0 z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h))]]
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := W * e ^ 2)
    measure_closedBall_lt_top fun z hz => ?_).trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
  rw [norm_mul, norm_pow, norm_norm]
  exact mul_le_mul (hw z (mem_closedBall_zero_iff.1 hz))
    (pow_le_pow_left₀ (norm_nonneg _) (hE z) 2) (by positivity) hW

/-- Functions with compact support are bounded by functions near their derivative. -/
private theorem integral_norm_sq_le_of_near {R m δ : ℝ} {v σ : ℂ → ℂ}
    (hv : IsPlaneTest (closedBall 0 R) v) (hσ : IsPlaneTest univ σ) (hm : ∫ z, ‖σ z‖ ^ 2 ≤ m)
    (hδ : ∫ z, ‖fderiv ℝ v z 1 + I * fderiv ℝ v z I - σ z‖ ^ 2 ≤ δ ^ 2) :
    ∫ z, ‖v z‖ ^ 2 ≤ Real.exp (2 * R ^ 2) * (2 * m + 2 * δ ^ 2) := by
  have hv' (w : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ v z w :=
    (hv.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hD : ContDiff ℝ ∞ fun z => fderiv ℝ v z 1 + I * fderiv ℝ v z I :=
    (hv' 1).add (contDiff_const.mul (hv' I))
  have hDc : HasCompactSupport fun z => fderiv ℝ v z 1 + I * fderiv ℝ v z I :=
    (hv.hasCompactSupport.fderiv_apply ℝ 1).add (hv.hasCompactSupport.fderiv_apply ℝ I).mul_left
  have i1 := integrable_norm_sq hD.continuous hDc
  have i2 := (integrable_norm_sq hσ.contDiff.continuous hσ.hasCompactSupport).const_mul 2
  have i3 := (integrable_norm_sq (hD.sub hσ.contDiff).continuous
    (hDc.sub hσ.hasCompactSupport)).const_mul 2
  refine (integral_norm_sq_le hv).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (integral_mono i1 (i2.add i3) fun z => ?_).trans ?_
  · have h1 := norm_add_le (σ z) (fderiv ℝ v z 1 + I * fderiv ℝ v z I - σ z)
    rw [add_sub_cancel] at h1
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    exact add_sq_le.trans_eq (mul_add _ _ _)
  · refine (integral_add i2 i3).trans_le ?_
    rw [integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hm zero_le_two)
      (mul_le_mul_of_nonneg_left hδ zero_le_two)

/-- **The equation of Cauchy and Riemann on the plane** can be solved up to small errors, with
solutions of compact support. -/
theorem exists_isPlaneSolvable_closedBall (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ K R' : ℝ,
    IsPlaneSolvable (planeOperator (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) fun _ => 0)
      (closedBall 0 R) (closedBall 0 R') K δ {0} := by
  obtain ⟨C, hC⟩ := exists_near_transform
  set B := volume.real (closedBall (0 : ℂ) R) + 1
  have hB : 0 < B := by positivity
  set R₁ := 1 + 2 * |R| + 8 * |C| * B / δ
  have hR₁ : 0 < R₁ := by positivity
  refine ⟨√(Real.exp (2 * (2 * R₁) ^ 2) * (2 * 1 + 2 * δ ^ 2)), 2 * R₁, fun f hf hfR hf1 => ?_⟩
  have hRR₁ : 2 * |R| ≤ R₁ ∧ 8 * |C| * B / δ ≤ R₁ := by
    have : 0 ≤ 8 * |C| * B / δ := by positivity
    constructor <;> linarith [abs_nonneg R]
  -- the right side
  have hσR (z : ℂ) (hz : |R| < ‖z‖) : -I * f z = 0 := by
    rw [hfR z fun h => hz.not_ge ((mem_closedBall_zero_iff.1 h).trans (le_abs_self R)), mul_zero]
  have hσ : IsPlaneTest (closedBall 0 R₁) fun z => -I * f z :=
    ⟨contDiff_const.mul hf.contDiff, hf.hasCompactSupport.mul_left,
      closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz (hσR z
        (by linarith [hRR₁.1, abs_nonneg R])))) isClosed_closedBall⟩
  have hσB : ∫ z, ‖-I * f z‖ ≤ B := by
    simpa using (integral_norm_le hf hfR).trans (add_le_add_right hf1 _)
  have hN (z : ℂ) (hz : R₁ ≤ ‖z‖) : ‖cauchyTransform (fun z => -I * f z) z‖ ≤ 2 * B / R₁ := by
    have h1 : R₁ / 2 ≤ ‖z‖ - |R| := by linarith [hRR₁.1]
    refine (norm_cauchyTransform_le (hσ.contDiff.continuous.integrable_of_hasCompactSupport
      hσ.hasCompactSupport) (.of_forall hσR) (sub_pos.1 ((half_pos hR₁).trans_le h1))).trans ?_
    have h2 := (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_two.trans Real.two_le_pi))).trans hσB
    refine (div_le_div₀ hB.le h2 (half_pos hR₁) h1).trans_eq ?_
    field_simp
  obtain ⟨v, hv, hvσ⟩ := hC hR₁ hσ hN
  have he : ∫ z, ‖fderiv ℝ v z 1 + I * fderiv ℝ v z I - -I * f z‖ ^ 2 ≤ δ ^ 2 := by
    have h1 := integral_mul_norm_sq_le (R := 2 * R₁) (W := 1) (w := fun _ => 1)
      (e := |C| * (2 * B / R₁) / R₁) (by positivity) zero_le_one (by simp)
      (fun z => (hvσ z).1.trans (by gcongr; exact le_abs_self C)) fun z hz => (hvσ z).2 hz
    simp only [one_mul] at h1
    have h2 : 8 * |C| * B / R₁ ≤ δ := by
      rw [div_le_iff₀ hR₁]
      exact ((div_le_iff₀ hδ).1 hRR₁.2).trans_eq (mul_comm _ _)
    refine h1.trans (le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) h2 2))
    field_simp
    ring
  refine ⟨0, rfl, v, hv, ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    exact integral_norm_sq_le_of_near hv (hσ.mono (subset_univ _)) (by simpa using hf1) he
  · refine le_of_eq_of_le (integral_congr_ae (.of_forall fun z => ?_)) he
    have h1 : planeOperator (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) (fun _ => 0) v z - f z - 0 =
        I * (fderiv ℝ v z 1 + I * fderiv ℝ v z I - -I * f z) := by
      simp [planeOperator]
      linear_combination -(fderiv ℝ v z I + f z) * I_mul_I
    simp only [Pi.zero_apply, h1, norm_mul, norm_I, one_mul]

/-- The Cauchy transform decreases faster if the integral is zero. -/
private theorem norm_cauchyTransform_le_of_integral_eq_zero {R : ℝ} {σ : ℂ → ℂ} (hR : 0 ≤ R)
    (hσ : IsPlaneTest (closedBall 0 R) σ) (h0 : ∫ z, σ z = 0) {z : ℂ} (hz : R < ‖z‖) :
    ‖cauchyTransform σ z‖ ≤ R * (∫ z, ‖σ z‖) / (‖z‖ - R) / ‖z‖ := by
  have hσi : Integrable σ :=
    hσ.contDiff.continuous.integrable_of_hasCompactSupport hσ.hasCompactSupport
  have hσ0 {x : ℂ} (hx : R < ‖x‖) : σ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hx.not_ge (mem_closedBall_zero_iff.1 (hσ.tsupport_subset h))
  have hxσ (x : ℂ) : ‖x * σ x‖ ≤ R * ‖σ x‖ := by
    rcases lt_or_ge R ‖x‖ with hx | hx
    · simp [hσ0 hx]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hxi : Integrable fun x => x * σ x :=
    (continuous_id.mul hσ.contDiff.continuous).integrable_of_hasCompactSupport
      hσ.hasCompactSupport.mul_left
  have hi : Integrable fun x => x * σ x / (z - x) := by
    refine (hxi.norm.div_const (‖z‖ - R)).mono' (hxi.aestronglyMeasurable.div₀
      (measurable_id.const_sub z).aestronglyMeasurable) (.of_forall fun x => ?_)
    rcases lt_or_ge R ‖x‖ with hx | hx
    · simp [hσ0 hx]
    · rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.2 hz)
        (by linarith [norm_sub_norm_le z x])
  have h1 : z * cauchyTransform σ z = cauchyTransform (fun x => x * σ x) z := by
    have h2 (x : ℂ) : z * (σ x / (z - x)) = σ x + x * σ x / (z - x) := by
      rcases eq_or_ne x z with rfl | hx
      · simp [hσ0 hz]
      · field_simp [sub_ne_zero.2 hx.symm]
        ring
    rw [cauchyTransform_apply, cauchyTransform_apply, mul_left_comm, ← integral_const_mul]
    simp only [h2]
    rw [integral_add hσi hi, h0, zero_add]
  have h2 := norm_cauchyTransform_le hxi (.of_forall fun x hx => by rw [hσ0 hx, mul_zero]) hz
  rw [← h1, norm_mul, mul_comm] at h2
  rw [le_div_iff₀ (hR.trans_lt hz)]
  refine h2.trans (div_le_div_of_nonneg_right ?_ (sub_pos.2 hz).le)
  refine (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_two.trans Real.two_le_pi))).trans ?_
  rw [← integral_const_mul]
  exact integral_mono hxi.norm (hσi.norm.const_mul R) hxσ

/-- Two functions change the integral to zero. -/
private theorem exists_integral_eq_zero {f : Fin 2 → ℂ → ℂ} (hf : ∀ i, IsPlaneTest univ (f i))
    (hf0 : LinearIndependent ℝ fun i => ∫ z, f i z) (R : ℝ) : ∃ R₀ M : ℝ, 0 ≤ R₀ ∧ 0 ≤ M ∧
      ∀ g, IsPlaneTest (closedBall 0 R) g → ∫ z, ‖g z‖ ^ 2 ≤ 1 → ∃ c : Fin 2 → ℝ,
        IsPlaneTest (closedBall 0 R₀) (fun z => g z - ∑ i, c i • f i z) ∧
        ∫ z, (g z - ∑ i, c i • f i z) = 0 ∧ ∑ i, c i ^ 2 ≤ M ∧
        ∫ z, ‖g z - ∑ i, c i • f i z‖ ≤ M ∧ ∫ z, ‖g z - ∑ i, c i • f i z‖ ^ 2 ≤ M := by
  obtain ⟨R₀, hR₀, hsub⟩ := ((isBounded_closedBall (x := (0 : ℂ)) (r := R)).union
    (Bornology.isBounded_iUnion.2 fun i => (hf i).hasCompactSupport.isBounded)).subset_closedBall_lt
      0 0
  let b := basisOfLinearIndependentOfCardEqFinrank hf0 (by simp)
  have hb (i : Fin 2) : b i = ∫ z, f i z := by simp [b]
  let l (i : Fin 2) : ℂ →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  set V := volume.real (closedBall (0 : ℂ) R) + 1
  set M₁ := ∑ i, (‖l i‖ * V) ^ 2
  set F := ∑ i, ∫ z, ‖f i z‖ ^ 2
  have hM₁ : 0 ≤ M₁ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ => integral_nonneg fun z => sq_nonneg _
  refine ⟨R₀, M₁ + (volume.real (closedBall (0 : ℂ) R₀) + (2 * 1 + 2 * (M₁ * F))), hR₀.le,
    by positivity, fun g hg hg1 => ?_⟩
  have hgi : Integrable g := hg.contDiff.continuous.integrable_of_hasCompactSupport
    hg.hasCompactSupport
  have hfi (i : Fin 2) : Integrable (f i) :=
    (hf i).contDiff.continuous.integrable_of_hasCompactSupport (hf i).hasCompactSupport
  have hV : ‖∫ z, g z‖ ≤ V := (norm_integral_le_integral_norm g).trans
    ((integral_norm_le (hg.mono (subset_univ _)) fun z hz => image_eq_zero_of_notMem_tsupport
      fun h => hz (hg.tsupport_subset h)).trans (add_le_add_right hg1 _))
  let c (i : Fin 2) : ℝ := l i (∫ z, g z)
  have hc : ∑ i, c i ^ 2 ≤ M₁ := Finset.sum_le_sum fun i _ => by
    have h1 := abs_le.1 ((l i).le_opNorm_of_le hV)
    exact sq_le_sq' h1.1 h1.2
  have hh : IsPlaneTest (closedBall 0 R₀) fun z => g z - ∑ i, c i • f i z := by
    have h1 : tsupport (fun z => g z - ∑ i, c i • f i z) ⊆ closedBall 0 R₀ :=
      closure_minimal (Function.support_subset_iff'.2 fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hsub (.inl (hg.tsupport_subset h))),
          zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun i _ => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hz (hsub (.inr (mem_iUnion.2 ⟨i, h⟩))),
            smul_zero]) isClosed_closedBall
    exact ⟨hg.contDiff.sub (ContDiff.sum fun i _ => (hf i).contDiff.const_smul (c i)),
      (isCompact_closedBall 0 R₀).of_isClosed_subset (isClosed_tsupport _) h1, h1⟩
  have h2 : ∫ z, ‖g z - ∑ i, c i • f i z‖ ^ 2 ≤ 2 * 1 + 2 * (M₁ * F) := by
    have i1 := (integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport).const_mul 2
    have i2 (i : Fin 2) := integrable_norm_sq (hf i).contDiff.continuous (hf i).hasCompactSupport
    have i3 := ((integrable_finsetSum Finset.univ fun i _ => i2 i).const_mul M₁).const_mul 2
    refine (integral_mono (integrable_norm_sq hh.contDiff.continuous hh.hasCompactSupport)
      (i1.add i3) fun z => ?_).trans ((integral_add i1 i3).trans_le ?_)
    · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (add_sq_le.trans ?_)
      rw [mul_add]
      refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) _
      calc ‖∑ i, c i • f i z‖ ^ 2 ≤ (∑ i, |c i| * ‖f i z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun i _ =>
              (norm_smul (c i) (f i z)).le) 2
        _ ≤ (∑ i, |c i| ^ 2) * ∑ i, ‖f i z‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ M₁ * ∑ i, ‖f i z‖ ^ 2 := by
            simp only [sq_abs]
            exact mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ => sq_nonneg _)
    · rw [integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ => i2 i]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hg1 zero_le_two) _
  have h3 := mul_nonneg hM₁ hF
  have h4 := measureReal_nonneg (μ := volume) (s := closedBall (0 : ℂ) R₀)
  refine ⟨c, hh, ?_, by linarith, ?_, by linarith⟩
  · have h5 (i : Fin 2) : Integrable fun z => c i • f i z := (hfi i).smul (c i)
    rw [integral_sub hgi (integrable_finsetSum _ fun i _ => h5 i),
      integral_finsetSum _ fun i _ => h5 i]
    simp only [integral_smul, ← hb]
    exact sub_eq_zero.2 (b.sum_repr (∫ z, g z)).symm
  · refine (integral_norm_le (hh.mono (subset_univ _)) fun z hz => ?_).trans (by linarith)
    exact image_eq_zero_of_notMem_tsupport (f := fun z => g z - ∑ i, c i • f i z)
      fun h => hz (hh.tsupport_subset h)

/-- The adjoint equation is that of Cauchy and Riemann for the conjugate. -/
private theorem planeAdjoint_conj {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (z : ℂ) :
    planeAdjoint (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) (fun _ => 0) (fun z => conj (v z)) z =
      I * conj (fderiv ℝ v z 1 + I * fderiv ℝ v z I) := by
  have h1 : (I • ContinuousLinearMap.id ℝ ℂ).adjoint = -(I • ContinuousLinearMap.id ℝ ℂ) :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => by
      simp [Complex.inner]
      ring).symm
  have h2 (a : ℂ) : HasFDerivAt (fun z => a * conj (v z))
      (a • (conjCLE.toContinuousLinearMap.comp (fderiv ℝ v z))) z :=
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      (hv.differentiable (by simp) z).hasFDerivAt).const_mul a
  have h3 (x : ℂ) : (I • ContinuousLinearMap.id ℝ ℂ).adjoint x = -I * x := by simp [h1]
  have h4 (x : ℂ) : (-ContinuousLinearMap.id ℝ ℂ).adjoint x = -1 * x := by
    simp [ContinuousLinearMap.adjoint_id]
  simp only [planeAdjoint, h3, h4, (h2 _).fderiv]
  simp
  linear_combination conj (fderiv ℝ v z I) * I_mul_I

/-- **The adjoint equation on the plane** can be solved up to two functions, with an error that is
small even if distant points count more. -/
theorem exists_planeAdjoint_near {f : Fin 2 → ℂ → ℂ} (hf : ∀ i, IsPlaneTest univ (f i))
    (hf0 : LinearIndependent ℝ fun i => ∫ z, f i z) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ K R' : ℝ,
    ∀ g, IsPlaneTest (closedBall 0 R) g → ∫ z, ‖g z‖ ^ 2 ≤ 1 →
      ∃ (c : Fin 2 → ℝ) (w : ℂ → ℂ), IsPlaneTest (closedBall 0 R') w ∧
        ∑ i, c i ^ 2 + ∫ z, ‖w z‖ ^ 2 ≤ K ^ 2 ∧ ∫ z, (1 + ‖z‖) ^ 3 *
          ‖planeAdjoint (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) (fun _ => 0) w z +
            ∑ i, c i • f i z - g z‖ ^ 2 ≤ δ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_near_transform
  obtain ⟨R₀, M, hR₀, hM, hRM⟩ := exists_integral_eq_zero hf hf0 R
  set R₁ := 1 + 2 * R₀ + 1728 * (|C| * R₀ * M) ^ 2 / δ ^ 2
  have h1 : 0 ≤ 1728 * (|C| * R₀ * M) ^ 2 / δ ^ 2 := by positivity
  have hR₁ : 1 ≤ R₁ ∧ 2 * R₀ ≤ R₁ ∧ 1728 * (|C| * R₀ * M) ^ 2 / δ ^ 2 ≤ R₁ := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hR₁0 : 0 < R₁ := one_pos.trans_le hR₁.1
  refine ⟨√(M + Real.exp (2 * (2 * R₁) ^ 2) * (2 * M + 2 * δ ^ 2)), 2 * R₁, fun g hg hg1 => ?_⟩
  obtain ⟨c, hh, hh0, hc, hh1, hh2⟩ := hRM g hg hg1
  set h : ℂ → ℂ := fun z => g z - ∑ i, c i • f i z with hdef
  -- the right side of the conjugate equation
  have hn (z : ℂ) : ‖I * conj (h z)‖ = ‖h z‖ := by simp
  have hσ : IsPlaneTest (closedBall 0 R₀) fun z => I * conj (h z) :=
    hh.clm_apply (a := fun _ => I • conjCLE.toContinuousLinearMap) contDiff_const
  have hσ0 : ∫ z, I * conj (h z) = 0 := by
    rw [integral_const_mul, integral_conj, hh0, map_zero, mul_zero]
  have hN (z : ℂ) (hz : R₁ ≤ ‖z‖) :
      ‖cauchyTransform (fun z => I * conj (h z)) z‖ ≤ 2 * R₀ * M / R₁ ^ 2 := by
    have h2 : R₁ / 2 ≤ ‖z‖ - R₀ := by linarith [hR₁.2.1]
    refine (norm_cauchyTransform_le_of_integral_eq_zero hR₀ hσ hσ0
      (sub_pos.1 ((half_pos hR₁0).trans_le h2))).trans ?_
    simp only [hn]
    calc _ ≤ R₀ * M / (R₁ / 2) / R₁ := by gcongr
      _ = _ := by field_simp
  obtain ⟨v, hv, hvσ⟩ := hC hR₁0 (hσ.mono (closedBall_subset_closedBall (by linarith))) hN
  have he {W : ℝ} {w : ℂ → ℝ} (hW : 0 ≤ W) (hW' : W ≤ (3 * R₁) ^ 3)
      (hw : ∀ z, ‖z‖ ≤ 2 * R₁ → |w z| ≤ W) :
      ∫ z, w z * ‖fderiv ℝ v z 1 + I * fderiv ℝ v z I - I * conj (h z)‖ ^ 2 ≤ δ ^ 2 := by
    refine (integral_mul_norm_sq_le (e := |C| * (2 * R₀ * M / R₁ ^ 2) / R₁) (by positivity) hW hw
      (fun z => (hvσ z).1.trans (by gcongr; exact le_abs_self C)) fun z hz => (hvσ z).2 hz).trans ?_
    calc _ ≤ (3 * R₁) ^ 3 * (|C| * (2 * R₀ * M / R₁ ^ 2) / R₁) ^ 2 * (4 * (2 * R₁) ^ 2) := by
          gcongr
      _ = 1728 * (|C| * R₀ * M) ^ 2 / R₁ := by
          field_simp
          ring
      _ ≤ δ ^ 2 := by
          rw [div_le_iff₀ hR₁0]
          exact ((div_le_iff₀ (by positivity)).1 hR₁.2.2).trans_eq (mul_comm _ _)
  refine ⟨c, fun z => conj (v z), ?_, ?_, ?_⟩
  · exact hv.clm_apply (a := fun _ => conjCLE.toContinuousLinearMap) contDiff_const
  · rw [Real.sq_sqrt (by positivity)]
    refine add_le_add hc ?_
    simp only [RCLike.norm_conj]
    exact integral_norm_sq_le_of_near hv (hσ.mono (subset_univ _)) (by simpa only [hn] using hh2)
      (by simpa using he (w := fun _ => 1) zero_le_one (one_le_pow₀ (by linarith)) (by simp))
  · refine le_of_eq_of_le (integral_congr_ae (.of_forall fun z => ?_))
      (he (W := (3 * R₁) ^ 3) (w := fun z => (1 + ‖z‖) ^ 3) (by positivity) le_rfl fun z hz => ?_)
    · have h3 : I * conj (fderiv ℝ v z 1 + I * fderiv ℝ v z I) + ∑ i, c i • f i z - g z =
          I * conj (fderiv ℝ v z 1 + I * fderiv ℝ v z I - I * conj (h z)) := by
        simp only [hdef, map_sub, map_mul, conj_I, conj_conj]
        linear_combination (∑ i, c i • f i z - g z) * I_mul_I
      simp only [planeAdjoint_conj hv.contDiff, h3, norm_mul, norm_I, one_mul, RCLike.norm_conj]
    · rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 3

end SeibergWitten.DiscSurface
