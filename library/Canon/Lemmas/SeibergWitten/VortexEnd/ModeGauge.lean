/-
The variations of a vortex along polynomials in two gauges.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.ModeSize
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearbyEquation
import Canon.Lemmas.SeibergWitten.VortexEnd.Basic

/-!
# The variations of a vortex in two gauges

The variation `mode` of a section `P exp g` along a polynomial vanishes where the section is large.
If `P exp k` is a vortex near it, then this variation differs from the zero mode `polynomialMode` of
the vortex by a change of gauge, the adjoint of the linearised equation at a function, and by a
small term.

## Main definitions

* `SeibergWitten.VortexEnd.modeGauge`: the change of gauge.

## Main results

* `SeibergWitten.VortexEnd.polynomialMode_eq`: the two variations.
* `SeibergWitten.VortexEnd.norm_sq_modeGauge_le`: the size of the change of gauge.
-/

open Complex Filter Polynomial SeibergWitten.PlaneVortex StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ : ℝ} {P R : ℂ[X]} {g k : ℂ → ℝ} {z : ℂ}

/-- The cut-off function is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

/-- The values of the cut-off function. -/
theorem cutoff_mem (w : ℂ) : cutoff w ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off function vanishes where the section is small. -/
theorem cutoff_eq_zero {w : ℂ} (h : ‖w‖ ^ 2 ≤ 1 / 4) : cutoff w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off function is one where the section is large. -/
theorem cutoff_eq_one {w : ℂ} (h : 1 / 2 ≤ ‖w‖ ^ 2) : cutoff w = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The gauge transformation that takes the variation of a vortex in the gauge of `polynomialMode`
to that of `mode`. -/
def modeGauge (κ : ℝ) (P : ℂ[X]) (g : ℂ → ℝ) (R : ℂ[X]) (z : ℂ) : ℂ :=
  I / √(2 * κ) * (variation κ P R z + cutoff (P.eval z * Real.exp (g z)) * (R.eval z / P.eval z))

/-- A quotient of polynomials is smooth if the denominator is cut off near its zeros. -/
theorem contDiff_cutoff_mul_div (hg : ContDiff ℝ ∞ g) (P R : ℂ[X]) :
    ContDiff ℝ ∞ (fun z => (cutoff (P.eval z * Real.exp (g z)) : ℂ) * (R.eval z / P.eval z)) ∧
      ∀ z, wirtingerBar
          (fun z => (cutoff (P.eval z * Real.exp (g z)) : ℂ) * (R.eval z / P.eval z)) z =
        wirtingerBar (fun z => (cutoff (P.eval z * Real.exp (g z)) : ℂ)) z *
          (R.eval z / P.eval z) := by
  have hd (P : ℂ[X]) : ContDiff ℝ ∞ fun z => P.eval z :=
    (P.differentiable.contDiff (n := ∞)).restrict_scalars ℝ
  have hα : ContDiff ℝ ∞ fun z => P.eval z * Real.exp (g z) :=
    (hd P).mul (ofRealCLM.contDiff.comp hg.exp)
  have hχ : ContDiff ℝ ∞ fun z => (cutoff (P.eval z * Real.exp (g z)) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_cutoff.comp hα)
  have h0 {z : ℂ} (hz : P.eval z = 0) : (fun z => (cutoff (P.eval z * Real.exp (g z)) : ℂ) *
      (R.eval z / P.eval z)) =ᶠ[𝓝 z] fun _ => 0 := by
    have h1 : Continuous fun z => ‖P.eval z * Real.exp (g z)‖ ^ 2 := hα.continuous.norm.pow 2
    filter_upwards [(h1.tendsto z).eventually_le_const (u := 1 / 4) (by norm_num [hz])] with w hw
    rw [cutoff_eq_zero hw, ofReal_zero, zero_mul]
  have h1 {z : ℂ} (hz : P.eval z ≠ 0) : AnalyticAt ℂ (fun z => R.eval z / P.eval z) z :=
    (R.differentiable.analyticAt z).div (P.differentiable.analyticAt z) hz
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun z => ?_⟩ <;> by_cases hz : P.eval z = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (h0 hz)
  · exact hχ.contDiffAt.mul ((h1 hz).contDiffAt.restrict_scalars ℝ)
  · rw [hz, div_zero, mul_zero, wirtingerBar, (h0 hz).fderiv_eq]
    simp
  · have h2 := (h1 hz).differentiableAt
    rw [(wirtinger_mul (hχ.differentiable (by simp) z) (h2.restrictScalars ℝ)).2,
      (wirtinger_of_differentiableAt h2).2, mul_zero, add_zero]

/-- The gauge transformation is smooth. -/
theorem contDiff_modeGauge (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (modeGauge κ P g R) :=
  contDiff_const.mul ((contDiff_variation hκ hP hR).add (contDiff_cutoff_mul_div hg P R).1)

/-- **The two variations** differ by a change of gauge and a small term. -/
theorem polynomialMode_eq (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree)
    (hg : ContDiff ℝ ∞ g) (z : ℂ) : polynomialMode κ (fun z => k z) P R z = mode κ P g R z +
      adjointLinearised κ (realConnection k) (fun w => P.eval w * Real.exp (k w))
        (fun w => !₂[modeGauge κ P g R w, 0]) z +
      !₂[0, (1 - cutoff (P.eval z * Real.exp (g z))) *
        (R.eval z * Real.exp (k z) - R.eval z * Real.exp (g z))] := by
  have hc : (√(2 * κ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hγ := contDiff_variation hκ hP hR
  obtain ⟨h1, h2⟩ := contDiff_cutoff_mul_div hg P R
  have h3 : wirtingerBar (modeGauge κ P g R) z = I / √(2 * κ) * (wirtingerBar (variation κ P R) z +
      wirtingerBar (fun z => (cutoff (P.eval z * Real.exp (g z)) : ℂ)) z *
        (R.eval z / P.eval z)) := by
    rw [← h2, ← (wirtinger_add (hγ.differentiable (by simp) z) (h1.differentiable (by simp) z)).2]
    exact (wirtinger_const_mul _ ((hγ.add h1).differentiable (by simp) z)).2
  have h4 : (cutoff (P.eval z * Real.exp (g z)) : ℂ) * R.eval z =
      P.eval z * (cutoff (P.eval z * Real.exp (g z)) * (R.eval z / P.eval z)) := by
    by_cases hz : P.eval z = 0
    · rw [hz, zero_mul, zero_mul, cutoff_eq_zero (by norm_num), ofReal_zero, zero_mul]
    · field_simp
  ext i
  fin_cases i
  · change 2 / (I * √(2 * κ)) * wirtingerBar (variation κ P R) z =
      I / √(2 * κ) * (2 * wirtingerBar (fun z => (cutoff (P.eval z * Real.exp (g z)) : ℂ)) z *
        (R.eval z / P.eval z)) + (-(2 * wirtingerBar (modeGauge κ P g R) z) +
          I * √(2 * κ) * conj (P.eval z * Real.exp (k z)) * 0) + 0
    rw [h3]
    have h5 : 2 / (I * √(2 * κ)) = -2 * (I / √(2 * κ)) := by
      field_simp
      linear_combination I_sq
    rw [h5]
    ring
  · change (R.eval z + P.eval z * variation κ P R z) * exp (k z) =
      (1 - cutoff (P.eval z * Real.exp (g z))) * (R.eval z * Real.exp (g z)) +
        (-del (realConnection k) (fun _ => 0) z -
          I * √(2 * κ) * (P.eval z * Real.exp (k z)) * modeGauge κ P g R z) +
        (1 - cutoff (P.eval z * Real.exp (g z))) *
          (R.eval z * Real.exp (k z) - R.eval z * Real.exp (g z))
    have h5 : del (realConnection k) (fun _ => 0) z = 0 := by simp [del, wirtinger]
    have h6 : I * √(2 * κ) * (I / √(2 * κ)) = -1 := by
      field_simp
      exact I_sq
    rw [h5, modeGauge, ofReal_exp (k z)]
    linear_combination exp (k z) * h4 + P.eval z * exp (k z) * (variation κ P R z +
      cutoff (P.eval z * Real.exp (g z)) * (R.eval z / P.eval z)) * h6

/-- The norms of nearby sections. -/
theorem norm_sub_norm_le_of_abs_sub_le (P : ℂ[X]) (hgk : |g z - k z| ≤ 1 / 8) :
    ‖P.eval z * Real.exp (g z)‖ ≤ 5 / 4 * ‖P.eval z * Real.exp (k z)‖ ∧
      ‖P.eval z * Real.exp (k z)‖ ≤ 4 / 3 * ‖P.eval z * Real.exp (g z)‖ := by
  have h1 := norm_exp_sub_exp_le hgk (by norm_num) (P.eval z)
  have h2 := norm_sub_norm_le (P.eval z * Real.exp (g z)) (P.eval z * Real.exp (k z))
  have h3 := norm_sub_norm_le (P.eval z * Real.exp (k z)) (P.eval z * Real.exp (g z))
  rw [norm_sub_rev] at h3
  constructor <;> linarith

/-- Where the section `P exp g` is small, the vortex is small, too. -/
theorem one_le_of_norm_sq_lt (hgk : |g z - k z| ≤ 1 / 8)
    (h : ‖P.eval z * Real.exp (g z)‖ ^ 2 < 1 / 2) :
    1 ≤ 9 * (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_norm_le_of_abs_sub_le P hgk).2 2
  rw [mul_pow] at h1
  linarith

/-- The gauge transformation is bounded by the zero mode, and by the size of the polynomial near the
zeros. -/
theorem norm_sq_modeGauge_le (hκ : 0 < κ) {A M : ℝ} (hM : 0 ≤ M)
    (hR : ‖R.eval z‖ * Real.exp (k z) ≤ M) (hγ : ‖variation κ P R z‖ ≤ A * M)
    (hgk : |g z - k z| ≤ 1 / 8) (hα : ‖P.eval z * Real.exp (k z)‖ ≤ 1) :
    ‖modeGauge κ P g R z‖ ^ 2 ≤ 2 / κ * ‖polynomialMode κ (fun z => k z) P R z‖ ^ 2 +
      9 * (A + 3) ^ 2 / (2 * κ) * M ^ 2 * (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2) := by
  obtain ⟨h1, h2⟩ := norm_sub_norm_le_of_abs_sub_le P hgk
  have h3 : ‖modeGauge κ P g R z‖ ^ 2 = 1 / (2 * κ) * ‖variation κ P R z +
      cutoff (P.eval z * Real.exp (g z)) * (R.eval z / P.eval z)‖ ^ 2 := by
    rw [modeGauge, norm_mul, mul_pow, norm_div, norm_I, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity), one_pow]
  have h4 (hz : 0 < ‖P.eval z * Real.exp (g z)‖) :
      P.eval z * Real.exp (k z) * (R.eval z / P.eval z) = R.eval z * Real.exp (k z) := by
    have h4 : P.eval z ≠ 0 := fun h4 => by simp [h4] at hz
    field_simp
  have h0 : 0 ≤ 1 - ‖P.eval z * Real.exp (k z)‖ ^ 2 :=
    sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hα)
  rw [h3]
  rcases le_or_gt (1 / 2) (‖P.eval z * Real.exp (g z)‖ ^ 2) with h5 | h5
  · -- the section is large
    have h6 : 5 / 8 ≤ ‖P.eval z * Real.exp (g z)‖ :=
      le_of_sq_le_sq ((by norm_num : (5 / 8 : ℝ) ^ 2 ≤ 1 / 2).trans h5) (norm_nonneg _)
    have h7 : (1 / 2) ^ 2 ≤ ‖P.eval z * Real.exp (k z)‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h8 : (R.eval z + P.eval z * variation κ P R z) * exp (k z) =
        P.eval z * Real.exp (k z) * (variation κ P R z + R.eval z / P.eval z) := by
      rw [mul_add, h4 (by linarith), ofReal_exp]
      ring
    have h9 : (1 / 2) ^ 2 * ‖variation κ P R z + R.eval z / P.eval z‖ ^ 2 ≤
        ‖polynomialMode κ (fun z => k z) P R z‖ ^ 2 := by
      rw [norm_sq_polynomialMode hκ, h8, norm_mul, mul_pow]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right h7 (sq_nonneg _))
    rw [cutoff_eq_one h5, ofReal_one, one_mul]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left h9 (show 0 ≤ 2 / κ by positivity)).trans' (le_of_eq (by ring))
  · -- the section is small
    have h6 : ‖(cutoff (P.eval z * Real.exp (g z)) : ℂ) * (R.eval z / P.eval z)‖ ≤ 3 * M := by
      rcases le_or_gt (‖P.eval z * Real.exp (g z)‖ ^ 2) (1 / 4) with h7 | h7
      · rw [cutoff_eq_zero h7, ofReal_zero, zero_mul, norm_zero]
        positivity
      · have h8 : 1 / 2 ≤ ‖P.eval z * Real.exp (g z)‖ :=
          le_of_sq_le_sq ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 4).trans h7.le) (norm_nonneg _)
        have h9 := congrArg norm (h4 (by linarith))
        rw [norm_mul _ (R.eval z / P.eval z), norm_mul (R.eval z), norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le] at h9
        have h10 : 1 / 3 * ‖R.eval z / P.eval z‖ ≤ M :=
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (h9.trans_le hR)
        rw [norm_mul, norm_real, Real.norm_of_nonneg (cutoff_mem _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_mem _).2).trans (by linarith)
    have h7 : ‖variation κ P R z + cutoff (P.eval z * Real.exp (g z)) *
        (R.eval z / P.eval z)‖ ^ 2 ≤ ((A + 3) * M) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le_of_le hγ h6).trans_eq (by ring)) 2
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc _ ≤ 1 / (2 * κ) * ((A + 3) * M) ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 1 / (2 * κ) * ((A + 3) * M) ^ 2 * (9 * (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2)) :=
          le_mul_of_one_le_right (by positivity) (one_le_of_norm_sq_lt hgk h5)
      _ = _ := by ring

end SeibergWitten.VortexEnd
