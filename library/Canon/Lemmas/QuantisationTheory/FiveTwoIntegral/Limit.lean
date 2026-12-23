import Canon.Lemmas.QuantisationTheory.FiveTwoIntegral.Exponent
import Canon.Lemmas.StateIntegral.Band
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The semiclassical limit of the state integral `I_{1,3}`

The line of integration is moved to a height `h / 2πb` at which the exponent has a critical point;
there the method of steepest descent applies.

## Main results

* `QuantisationTheory.FiveTwo.tendsto_value`: the asymptotics through a critical point.
* `QuantisationTheory.FiveTwo.tendsto_log_norm_value`: the exponential rate of `‖I_{1,3}(b)‖`.
-/

open MeasureTheory Filter Topology Complex AndersenKashaev
open scoped Real

noncomputable section

namespace QuantisationTheory.FiveTwo

variable {h r₀ : ℝ}

/-- The integrand at the rescaled point `r₀ + b s` of the line of height `h`. -/
def scaledIntegrand (h r₀ b s : ℝ) : ℂ :=
  StateIntegral.integrand 1 3 b (h / (2 * π * b)) (r₀ / (2 * π * b) + s / (2 * π)) /
    exp (exponent (onLine h r₀) / (b : ℂ) ^ 2)

/-- The line of height `h / 2πb` lies in the strip. -/
theorem height_mem (h0 : 0 < h) (hπ : h < π) {b : ℝ} (hb : 0 < b) :
    0 < h / (2 * π * b) ∧ h / (2 * π * b) < (b + b⁻¹) / 2 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity), show (b + b⁻¹) / 2 * (2 * π * b) = π * b ^ 2 + π by field_simp]
  linarith [mul_pos Real.pi_pos (pow_pos hb 2)]

/-- The rescaled integrand is the exponential of the difference of exponents over `b ^ 2`, up to
`O(b ^ 2)` in the exponent. -/
theorem exists_scaledIntegrand_eq (h0 : 0 < h) (hπ : h < π) (r₀ : ℝ) :
    ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ s : ℝ, ∃ R : ℂ, ‖R‖ ≤ C * b ^ 2 ∧
      scaledIntegrand h r₀ b s =
        exp ((exponent (onLine h (r₀ + b * s)) - exponent (onLine h r₀)) / (b : ℂ) ^ 2 + R) := by
  obtain ⟨C, hC⟩ := exists_faddeevPhi_semiclassical_strip (Y := h) hπ
  refine ⟨3 * C, fun b hb hb1 s => ?_⟩
  obtain ⟨R, hR, hΦ⟩ := hC b hb hb1 (onLine h (r₀ + b * s)) (by simp [abs_of_pos h0])
  refine ⟨3 * R, ?_, ?_⟩
  · rw [norm_mul, RCLike.norm_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left hR (by norm_num)
  · have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
    have hx : (((r₀ / (2 * π * b) + s / (2 * π) : ℝ) : ℂ) + (h / (2 * π * b) : ℝ) * I) =
        onLine h (r₀ + b * s) / (2 * π * b) := by
      simp only [onLine]
      push_cast
      field_simp
    rw [scaledIntegrand, StateIntegral.integrand, hx, hΦ, ← exp_nat_mul, ← exp_add, ← exp_sub,
      exponent, exponent]
    congr 1
    simp only [Nat.cast_ofNat, Nat.cast_one]
    field_simp
    ring

/-- A function of a real variable with derivative `k x + o(x)` at a critical point is
`k x ^ 2 / 2 + o(x ^ 2)`. -/
theorem isLittleO_sub_half_mul_sq {D D' : ℝ → ℂ} {k : ℂ} (hd : ∀ x, HasDerivAt D (D' x) x)
    (h0 : D' 0 = 0) (hk : HasDerivAt D' k 0) :
    (fun x : ℝ => D x - D 0 - k / 2 * (x : ℂ) ^ 2) =o[𝓝 0] fun x : ℝ => x ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hk' := hk.isLittleO
  rw [Asymptotics.isLittleO_iff] at hk'
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hk' hε)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
  set G : ℝ → ℂ := fun x => D x - D 0 - k / 2 * (x : ℂ) ^ 2 with hG
  have hdG : ∀ x : ℝ, HasDerivAt G (D' x - k * (x : ℂ)) x := fun x => by
    refine (((hd x).sub_const _).sub
      ((((hasDerivAt_id' x).ofReal_comp).fun_pow 2).const_mul _)).congr_deriv ?_
    push_cast
    ring
  have := (convex_closedBall (0 : ℝ) |r|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (C := ε * |r|) (fun x _ => (hdG x).hasDerivWithinAt) (fun x hx => ?_)
    (Metric.mem_closedBall_self (abs_nonneg r)) (show r ∈ _ by simp)
  · have hG0 : G 0 = 0 := by simp [hG]
    rw [hG0, sub_zero, sub_zero] at this
    refine this.trans_eq ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    ring
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    have := hball (y := x) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
    rw [sub_zero, h0, sub_zero, real_smul, mul_comm (x : ℂ), Real.norm_eq_abs] at this
    exact this.trans (by gcongr)

/-- The pointwise limit of the rescaled exponent. -/
theorem tendsto_scaled_exponent (hh : |h| < π) (hcrit : slope (onLine h r₀) = 0) (s : ℝ) :
    Tendsto (fun b : ℝ =>
        (exponent (onLine h (r₀ + b * s)) - exponent (onLine h r₀)) / (b : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 (curvature (onLine h r₀) / 2 * (s : ℂ) ^ 2)) := by
  set k := curvature (onLine h r₀) with hk
  have hD := isLittleO_sub_half_mul_sq
    (D := fun x => exponent (onLine h (r₀ + x))) (D' := fun x => slope (onLine h (r₀ + x)))
    (k := k) (fun x => (hasDerivAt_exponent_onLine hh (r₀ + x)).comp_const_add r₀ x)
    (by simpa using hcrit)
    (by simpa using (hasDerivAt_slope_onLine hh (r₀ + 0)).comp_const_add r₀ 0)
  simp only [add_zero] at hD
  have ho := hD.comp_tendsto ((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0
    (by simp) |>.mono_left nhdsWithin_le_nhds :
      Tendsto (fun b : ℝ => b * s) (𝓝[>] 0) (𝓝 0))
  have ho2 : (fun b : ℝ => exponent (onLine h (r₀ + b * s)) - exponent (onLine h r₀) -
      k / 2 * ((b * s : ℝ) : ℂ) ^ 2) =o[𝓝[>] 0] fun b : ℝ => ((b ^ 2 : ℝ) : ℂ) := by
    refine ho.trans_isBigO (Asymptotics.IsBigO.of_bound (s ^ 2)
      (Eventually.of_forall fun b => le_of_eq ?_))
    simp only [Function.comp_apply, Pi.mul_apply, id_eq, Real.norm_eq_abs, norm_real, abs_pow,
      sq_abs]
    ring
  have h0 := ho2.tendsto_div_nhds_zero.add_const (k / 2 * (s : ℂ) ^ 2)
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hb)
  push_cast
  field_simp
  ring

/-- Through a critical point of the exponent at a height `h` in `(0, π)` the state integral
`I_{1,3}(b)` is `c b⁰ exp (E / b ^ 2)` to leading order, with `c` not zero. -/
theorem tendsto_value (h0 : 0 < h) (hπ : h < π) (hcrit : slope (onLine h r₀) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun b : ℝ => StateIntegral.value 1 3 b (h / (2 * π * b)) /
      exp (exponent (onLine h r₀) / (b : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨C, hC⟩ := exists_scaledIntegrand_eq h0 hπ r₀
  obtain ⟨q, hq, hdecay⟩ := exists_re_exponent_sub_le h0 hπ hcrit
  have hh : |h| < π := by rwa [abs_of_pos h0]
  set k := curvature (onLine h r₀) with hk
  have hk0 : k.re < 0 := re_curvature_onLine_neg h0 hπ r₀
  have hev : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ b ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with b hb using ⟨hb.1, hb.2.le⟩
  have hint : Integrable fun s : ℝ => Real.exp (|C| + q) * Real.exp (-q * |s|) :=
    (StateIntegral.integrable_exp_neg_mul_abs hq).const_mul _
  have hbound : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ s : ℝ,
      ‖scaledIntegrand h r₀ b s‖ ≤ Real.exp (|C| + q) * Real.exp (-q * |s|) := by
    intro b hb hb1 s
    obtain ⟨R, hR, he⟩ := hC b hb hb1 s
    rw [he, norm_exp, ← Real.exp_add, Real.exp_le_exp, add_re, ← ofReal_pow, div_ofReal_re,
      sub_re]
    have hR' : R.re ≤ |C| := by
      refine (re_le_norm R).trans (hR.trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (sq_nonneg b)).trans (mul_le_of_le_one_right (abs_nonneg C) ?_)))
      exact pow_le_one₀ hb.le hb1
    have hd := hdecay (b * s)
    have hb2 : 0 < b ^ 2 := pow_pos hb 2
    have hm : b ^ 2 * (|s| - 1) ≤ min ((b * s) ^ 2) |b * s| := by
      refine le_min ?_ ?_
      · rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ hb2.le
        nlinarith [sq_nonneg (|s| - 1 / 2), sq_abs s]
      · rw [abs_mul, abs_of_pos hb]
        nlinarith [abs_nonneg s,
          mul_nonneg (mul_nonneg hb.le (sub_nonneg.2 hb1)) (abs_nonneg s)]
    have h1 : ((exponent (onLine h (r₀ + b * s))).re - (exponent (onLine h r₀)).re) / b ^ 2 ≤
        -q * (|s| - 1) := by
      rw [div_le_iff₀ hb2]
      refine hd.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hm hq.le]
    linarith
  have hpt : ∀ s : ℝ, Tendsto (fun b => scaledIntegrand h r₀ b s) (𝓝[>] 0)
      (𝓝 (exp (-(-k / 2) * (s : ℂ) ^ 2))) := by
    intro s
    choose! R hR hEq using fun b (hb : 0 < b ∧ b ≤ 1) => hC b hb.1 hb.2 s
    have hR0 : Tendsto R (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (hev.mono hR) ?_
      refine ((continuous_const.mul (continuous_id.pow 2)).tendsto' (0 : ℝ) 0 ?_).mono_left
        nhdsWithin_le_nhds
      simp
    have hfin := (continuous_exp.tendsto _).comp ((tendsto_scaled_exponent hh hcrit s).add hR0)
    rw [add_zero] at hfin
    rw [show -(-k / 2) * (s : ℂ) ^ 2 = k / 2 * (s : ℂ) ^ 2 by ring]
    exact hfin.congr' (hev.mono fun b hb => (hEq b hb).symm)
  have hI : ∀ b : ℝ, 0 < b → Integrable (scaledIntegrand h r₀ b) := fun b hb => by
    obtain ⟨e1, e2⟩ := height_mem h0 hπ hb
    have := StateIntegral.integrable_integrand (A := 1) (B := 3) one_pos (by norm_num) hb e1 e2
    exact ((this.comp_add_left (r₀ / (2 * π * b))).comp_div (by positivity)).div_const _
  have hlim : Tendsto (fun b => ∫ s, scaledIntegrand h r₀ b s) (𝓝[>] 0)
      (𝓝 (∫ s : ℝ, exp (-(-k / 2) * (s : ℂ) ^ 2))) :=
    tendsto_integral_filter_of_dominated_convergence _
      (hev.mono fun b hb => (hI b hb.1).aestronglyMeasurable)
      (hev.mono fun b hb => Eventually.of_forall (hbound b hb.1 hb.2)) hint
      (Eventually.of_forall hpt)
  have hkre : 0 < (-k / 2).re := by simpa using hk0
  rw [integral_gaussian_complex hkre] at hlim
  refine ⟨(π / (-k / 2)) ^ (1 / 2 : ℂ) / (2 * π), ?_, (hlim.div_const (2 * π : ℂ)).congr' ?_⟩
  · refine div_ne_zero ?_ (by simp [Real.pi_ne_zero])
    rw [Ne, cpow_eq_zero_iff]
    exact fun hc => div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
      (fun hz => by rw [hz, zero_re] at hkre; exact lt_irrefl _ hkre) hc.1
  · filter_upwards [hev] with b hb
    simp only [scaledIntegrand, integral_div, StateIntegral.value]
    have e1 := Measure.integral_comp_div (fun t : ℝ => StateIntegral.integrand 1 3 b
      (h / (2 * π * b)) (r₀ / (2 * π * b) + t)) (2 * π)
    rw [e1, integral_add_left_eq_self (StateIntegral.integrand 1 3 b (h / (2 * π * b))) _,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π), real_smul]
    push_cast
    have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp

/-- The exponential rate of `‖I_{1,3}(b)‖`, on any lines in the upper half of the strip. -/
theorem tendsto_log_norm_value (h0 : 0 < h) (hπ : h < π) (hcrit : slope (onLine h r₀) = 0)
    {ε : ℝ → ℝ} (hε : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < ε b ∧ ε b < (b + b⁻¹) / 2) :
    (∀ᶠ b in 𝓝[>] (0 : ℝ), StateIntegral.value 1 3 b (ε b) ≠ 0) ∧
      Tendsto (fun b : ℝ => 2 * π * b ^ 2 * Real.log ‖StateIntegral.value 1 3 b (ε b)‖)
        (𝓝[>] 0) (𝓝 (2 * π * (exponent (onLine h r₀)).re)) := by
  obtain ⟨c, hc, hlim⟩ := tendsto_value h0 hπ hcrit
  have hval : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b ∧
      StateIntegral.value 1 3 b (ε b) = StateIntegral.value 1 3 b (h / (2 * π * b)) := by
    filter_upwards [self_mem_nhdsWithin, hε] with b hb he
    exact ⟨hb, StateIntegral.value_eq_value one_pos (by norm_num) hb he.1 he.2
      (height_mem h0 hπ hb).1 (height_mem h0 hπ hb).2⟩
  have hne : ∀ᶠ b in 𝓝[>] (0 : ℝ),
      StateIntegral.value 1 3 b (h / (2 * π * b)) ≠ 0 :=
    (hlim.eventually_ne hc).mono fun b hb hz => hb (by rw [hz, zero_div])
  refine ⟨(hval.and hne).mono fun b hb => hb.1.2 ▸ hb.2, ?_⟩
  set v := (exponent (onLine h r₀)).re with hv
  have hl := (Real.continuousAt_log (norm_ne_zero_iff.2 hc)).tendsto.comp hlim.norm
  have hb2 : Tendsto (fun b : ℝ => 2 * π * b ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul (continuous_id.pow 2)).tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hsum := (hb2.mul hl).add_const (2 * π * v)
  rw [zero_mul, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hval, hne] with b hb hn
  have hb' : b ≠ 0 := hb.1.ne'
  simp only [Function.comp_apply]
  rw [norm_div, norm_exp, ← ofReal_pow, div_ofReal_re,
    Real.log_div (norm_ne_zero_iff.2 hn) (Real.exp_pos _).ne', Real.log_exp, hb.2, ← hv]
  field_simp
  ring

end QuantisationTheory.FiveTwo

end
