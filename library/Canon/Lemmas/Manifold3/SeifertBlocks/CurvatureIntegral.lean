/-
The total curvature of the base of Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.CuspModel
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The total curvature of the base of Seifert blocks

The derivative of the horizontal part of the connection form is a sum of radial functions around
the cusps, so its integral over the plane is `2π` times the change of the cut-offs along the radii:
the total curvature of the base is `-2π ∑ α i / β i`.

## Main results

* `Manifold3.SeifertBlocks.integral_baseCurvature`: the total curvature of the base.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

variable {α β : Fin 3 → ℤ}

/-- The derivative of the distance from a point. -/
theorem hasFDerivAt_norm_sub {z p : ℂ} (h : z ≠ p) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun y => ‖y - p‖) L z ∧ L 1 = (z - p).re / ‖z - p‖ ∧
      L Complex.I = (z - p).im / ‖z - p‖ := by
  have hu : ‖z - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  have hsq := ((hasStrictFDerivAt_norm_sq (z - p)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const p)).sqrt (by simp [hu])
  refine ⟨_, hsq.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [Real.sqrt_sq (norm_nonneg _)]), ?_, ?_⟩ <;>
  · simp [Real.sqrt_sq (norm_nonneg _), Complex.inner]
    field_simp

/-- The profile of the cut-off of the `i`-th cusp along the radii. -/
def cuspProfile (i : Fin 3) (r : ℝ) : ℝ :=
  Real.smoothTransition (3 - 4 * (![4 / r, 4 * r, 4 * r] i))

/-- The cut-off is its profile at the distance from the centre of the cusp. -/
theorem cuspWeight_eq_profile (i : Fin 3) (z : ℂ) :
    cuspWeight i z = cuspProfile i ‖z - puncture i‖ := by
  fin_cases i <;> simp [cuspWeight, cuspProfile, cuspRadius, puncture]

/-- The profiles are smooth on the positive radii. -/
theorem contDiffOn_cuspProfile (i : Fin 3) : ContDiffOn ℝ 1 (cuspProfile i) (Ioi 0) := by
  refine Real.smoothTransition.contDiff.comp_contDiffOn
    (contDiffOn_const.sub (contDiffOn_const.mul ?_))
  fin_cases i
  · exact contDiffOn_const.div contDiffOn_id fun r hr => (mem_Ioi.1 hr).ne'
  · exact contDiffOn_const.mul contDiffOn_id
  · exact contDiffOn_const.mul contDiffOn_id

/-- The profiles are constant at small and at large radii. -/
theorem cuspProfile_of_lt {r : ℝ} (hr : 0 < r) :
    (r < 1 / 100 → cuspProfile 0 r = 0 ∧ cuspProfile 1 r = 1 ∧ cuspProfile 2 r = 1) ∧
      (100 < r → cuspProfile 0 r = 1 ∧ cuspProfile 1 r = 0 ∧ cuspProfile 2 r = 0) := by
  have h4 : 4 / r * r = 4 := div_mul_cancel₀ _ hr.ne'
  have hp : 0 < 4 / r := by positivity
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩ <;> simp only [cuspProfile] <;>
    first
    | (refine Real.smoothTransition.zero_of_nonpos ?_; simp; nlinarith)
    | (refine Real.smoothTransition.one_of_one_le ?_; simp; nlinarith)

/-- The change of the profile from the centre of the cusp to infinity. -/
theorem cuspProfile_sub (i : Fin 3) :
    cuspProfile i 200 - cuspProfile i (1 / 200) = -cuspSign i := by
  obtain ⟨a0, a1, a2⟩ := (cuspProfile_of_lt (r := 1 / 200) (by norm_num)).1 (by norm_num)
  obtain ⟨b0, b1, b2⟩ := (cuspProfile_of_lt (r := 200) (by norm_num)).2 (by norm_num)
  fin_cases i
  · exact (congrArg₂ (· - ·) b0 a0).trans (by simp [cuspSign])
  · exact (congrArg₂ (· - ·) b1 a1).trans (by simp [cuspSign])
  · exact (congrArg₂ (· - ·) b2 a2).trans (by simp [cuspSign])

/-- The derivatives of the profiles vanish at small and at large radii. -/
theorem deriv_cuspProfile_eq_zero (i : Fin 3) {r : ℝ} (hr : 0 < r) (h : r < 1 / 100 ∨ 100 < r) :
    deriv (cuspProfile i) r = 0 := by
  have hc : cuspProfile i =ᶠ[𝓝 r] fun _ => cuspProfile i r := by
    rcases h with h | h
    · filter_upwards [Ioo_mem_nhds hr h] with s hs
      obtain ⟨a0, a1, a2⟩ := (cuspProfile_of_lt hr).1 h
      obtain ⟨b0, b1, b2⟩ := (cuspProfile_of_lt hs.1).1 hs.2
      fin_cases i <;> simp [a0, a1, a2, b0, b1, b2]
    · filter_upwards [Ioi_mem_nhds h] with s hs
      obtain ⟨a0, a1, a2⟩ := (cuspProfile_of_lt hr).2 h
      obtain ⟨b0, b1, b2⟩ :=
        (cuspProfile_of_lt ((by norm_num : (0 : ℝ) < 100).trans hs)).2 hs
      fin_cases i <;> simp [a0, a1, a2, b0, b1, b2]
  rw [hc.deriv_eq, deriv_const]

/-- **The derivative of the horizontal part of the connection form.** -/
theorem baseCurvature_mul_sq (hβ : ∀ i, 0 < β i) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    baseCurvature α β z * baseDensity β z ^ 2 =
      ∑ i, (α i : ℝ) / β i * cuspSign i *
        (deriv (cuspProfile i) ‖z - puncture i‖ / ‖z - puncture i‖) := by
  have hne : ∀ i, z ≠ puncture i := fun i => sub_ne_zero.1 (sub_puncture_ne_zero h0 h1 i)
  choose L hL hL1 hLI using fun i => hasFDerivAt_norm_sub (hne i)
  have hA : HasFDerivAt (connectionForm α β) (fderiv ℝ (connectionForm α β) z) z :=
    ((contDiffAt_connectionForm h0 h1).differentiableAt (by simp)).hasFDerivAt
  have hinv : ∀ i, HasFDerivAt (fun y : ℂ => (y - puncture i)⁻¹)
      (((ContinuousLinearMap.toSpanSingleton ℂ
        (-((z - puncture i) ^ 2)⁻¹)).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) z := fun i =>
    (((hasDerivAt_inv (sub_puncture_ne_zero h0 h1 i)).comp_sub_const z
      (puncture i)).hasFDerivAt.restrictScalars ℝ)
  have hterm : ∀ i (w : ℂ), HasFDerivAt
      (fun y => cuspProfile i ‖y - puncture i‖ * ((y - puncture i)⁻¹ * w).im)
      (cuspProfile i ‖z - puncture i‖ • (Complex.imCLM.comp
          (((ContinuousLinearMap.mul ℝ ℂ).flip w).comp
            ((ContinuousLinearMap.toSpanSingleton ℂ
              (-((z - puncture i) ^ 2)⁻¹)).restrictScalars ℝ))) +
        ((z - puncture i)⁻¹ * w).im • (deriv (cuspProfile i) ‖z - puncture i‖ • L i)) z :=
    fun i w => by
    have hp : 0 < ‖z - puncture i‖ := norm_pos_iff.2 (sub_puncture_ne_zero h0 h1 i)
    have hg : HasFDerivAt (fun y => cuspProfile i ‖y - puncture i‖)
        (deriv (cuspProfile i) ‖z - puncture i‖ • L i) z := by
      have hgd : HasDerivAt (cuspProfile i) (deriv (cuspProfile i) ‖z - puncture i‖)
          ‖z - puncture i‖ :=
        (((contDiffOn_cuspProfile i).contDiffAt (Ioi_mem_nhds hp)).differentiableAt
          one_ne_zero).hasDerivAt
      have := hgd.comp_hasFDerivAt z (hL i)
      exact this
    exact hg.mul (Complex.imCLM.hasFDerivAt.comp z
      (((ContinuousLinearMap.mul ℝ ℂ).flip w).hasFDerivAt.comp z (hinv i)))
  have hsum : ∀ v w : ℂ, fderiv ℝ (connectionForm α β) z v w =
      ∑ i, (α i : ℝ) / β i * cuspSign i *
        (cuspProfile i ‖z - puncture i‖ * (v * -((z - puncture i) ^ 2)⁻¹ * w).im +
          ((z - puncture i)⁻¹ * w).im * (deriv (cuspProfile i) ‖z - puncture i‖ * L i v)) :=
    fun v w => by
    have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hterm i w).const_mul ((α i : ℝ) / β i * cuspSign i)
    have heq : (fun y => connectionForm α β y w) = fun y => ∑ i, (α i : ℝ) / β i * cuspSign i *
        (cuspProfile i ‖y - puncture i‖ * ((y - puncture i)⁻¹ * w).im) := funext fun y => by
      simp only [connectionForm, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', Complex.imCLM_apply, smul_eq_mul, cuspWeight_eq_profile]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h' := hA.clm_apply (hasFDerivAt_const w z)
    rw [heq] at h'
    have h'' := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (h'.unique hd)
    simpa [mul_add, mul_comm, mul_left_comm, mul_assoc] using h''
  have hd : baseDensity β z ^ 2 ≠ 0 := pow_ne_zero 2 (baseDensity_pos hβ h0 h1).ne'
  rw [baseCurvature, div_mul_cancel₀ _ hd, hsum, hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : ‖z - puncture i‖ ≠ 0 := norm_ne_zero_iff.2 (sub_puncture_ne_zero h0 h1 i)
  have hs : Complex.normSq (z - puncture i) = ‖z - puncture i‖ ^ 2 := Complex.normSq_eq_norm_sq _
  rw [hL1, hLI]
  simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im, hs]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_mul]
  have hq : (z - puncture i).re ^ 2 + (z - puncture i).im ^ 2 = ‖z - puncture i‖ ^ 2 := by
    rw [← hs, Complex.normSq_apply]
    ring
  field_simp
  linear_combination ((α i : ℝ) / β i * cuspSign i * deriv (cuspProfile i) ‖z - puncture i‖) * hq

/-- The radial function of the `i`-th cusp is integrable and its integral is the change of the
profile. -/
theorem integral_deriv_cuspProfile (i : Fin 3) :
    Integrable (fun z : ℂ => deriv (cuspProfile i) ‖z - puncture i‖ / ‖z - puncture i‖) ∧
      ∫ z : ℂ, deriv (cuspProfile i) ‖z - puncture i‖ / ‖z - puncture i‖ =
        2 * Real.pi * -cuspSign i := by
  have hd : ContinuousOn (deriv (cuspProfile i)) (Ioi 0) :=
    (contDiffOn_cuspProfile i).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hc : Continuous fun z : ℂ => deriv (cuspProfile i) ‖z‖ / ‖z‖ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 100 by norm_num)] with y hy
      rcases eq_or_ne y 0 with rfl | hy0
      · simp
      · rw [deriv_cuspProfile_eq_zero i (norm_pos_iff.2 hy0) (.inl (by simpa using hy)), zero_div]
    · exact ((hd.continuousAt (Ioi_mem_nhds (norm_pos_iff.2 hz))).comp
        continuous_norm.continuousAt).div continuous_norm.continuousAt (norm_ne_zero_iff.2 hz)
  have hs : HasCompactSupport fun z : ℂ => deriv (cuspProfile i) ‖z‖ / ‖z‖ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 100) fun z hz => ?_
    have hz' : (100 : ℝ) < ‖z‖ := by simpa using hz
    rw [deriv_cuspProfile_eq_zero i (lt_trans (by norm_num) hz') (.inr hz'), zero_div]
  refine ⟨(hc.integrable_of_hasCompactSupport hs).comp_sub_right _, ?_⟩
  rw [integral_sub_right_eq_self (fun z : ℂ => deriv (cuspProfile i) ‖z‖ / ‖z‖),
    integral_fun_norm_addHaar volume fun r => deriv (cuspProfile i) r / r]
  have hball : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have hI : ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ ℂ - 1) • (deriv (cuspProfile i) r / r) =
      -cuspSign i := by
    rw [Complex.finrank_real_complex, setIntegral_congr_fun measurableSet_Ioi
      (g := deriv (cuspProfile i)) fun r hr => by
        simp [mul_div_cancel₀, (mem_Ioi.1 hr).ne'],
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (s := Ioc (1 / 200 : ℝ) 200) (fun r hr => lt_trans (by norm_num) hr.1) fun r hr =>
        deriv_cuspProfile_eq_zero i hr.1 ?_,
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_deriv_eq_sub, cuspProfile_sub]
    · intro r hr
      rw [uIcc_of_le (by norm_num)] at hr
      exact ((contDiffOn_cuspProfile i).contDiffAt
        (Ioi_mem_nhds (lt_of_lt_of_le (by norm_num) hr.1))).differentiableAt one_ne_zero
    · refine (hd.mono fun r hr => ?_).intervalIntegrable
      rw [uIcc_of_le (by norm_num)] at hr
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 200) hr.1
    · by_contra h
      push Not at h
      exact hr.2 ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans (by norm_num)⟩
  rw [hI, hball, Complex.finrank_real_complex]
  simp
  ring

/-- **The total curvature of the base.** -/
theorem integral_baseCurvature (hβ : ∀ i, 0 < β i) :
    ∫ z in ({0, 1}ᶜ : Set ℂ), baseCurvature α β z * baseDensity β z ^ 2 =
      2 * Real.pi * ∑ i, -((α i : ℝ) / β i) := by
  have hm : MeasurableSet ({0, 1}ᶜ : Set ℂ) := (toFinite _).measurableSet.compl
  rw [setIntegral_congr_fun hm fun z hz => baseCurvature_mul_sq hβ
      (fun h => hz (by simp [h])) (fun h => hz (by simp [h])),
    setIntegral_congr_set (t := univ) (ae_eq_univ.2 (by
      rw [compl_compl]
      exact (toFinite _).measure_zero volume)), setIntegral_univ,
    integral_finsetSum _ fun i _ => (integral_deriv_cuspProfile i).1.const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, (integral_deriv_cuspProfile i).2]
  fin_cases i <;> simp [cuspSign] <;> ring

end Manifold3.SeifertBlocks

end
