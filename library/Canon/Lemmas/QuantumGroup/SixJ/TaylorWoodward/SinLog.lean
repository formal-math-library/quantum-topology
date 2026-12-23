import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Angle
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# A logarithm of `sin (π v)` on `|re v| < 1` and its primitive

Euler's product gives a logarithm `sinLog` of `sin (π v)` on the strip `|re v| < 1` cut along the
negative axis, and term by term a primitive `sinPotential` vanishing at `0`; its real part is
continuous on the whole strip.
-/

noncomputable section

open Filter Topology Complex Finset

namespace QuantumGroup.SixJAsymptotic

/-- The strip `|re v| < 1`. -/
def unitStrip : Set ℂ := {v | |v.re| < 1}

/-- The logarithm of the factor `1 - v² / (m + 1)²` of Euler's product. -/
def sinTerm (m : ℕ) (v : ℂ) : ℂ := log (1 + v / (m + 1)) + log (1 - v / (m + 1))

/-- The primitive of `sinTerm m` vanishing at `0`. -/
def sinPrimTerm (m : ℕ) (v : ℂ) : ℂ :=
  ((m + 1) + v) * log (1 + v / (m + 1)) - ((m + 1) - v) * log (1 - v / (m + 1)) - 2 * v

/-- The logarithm of `sin (π v) / (π v)` by Euler's product. -/
def sincLog (v : ℂ) : ℂ := ∑' m : ℕ, sinTerm m v

/-- The primitive of `sincLog` vanishing at `0`. -/
def sincPrim (v : ℂ) : ℂ := ∑' m : ℕ, sinPrimTerm m v

/-- A logarithm of `sin (π v)` on the strip, cut along the negative axis. -/
def sinLog (v : ℂ) : ℂ := Real.log Real.pi + log v + sincLog v

/-- The primitive of `sinLog` vanishing at `0`. -/
def sinPotential (v : ℂ) : ℂ := v * (Real.log Real.pi + log v - 1) + sincPrim v

/-- The real part of `sinPotential`. -/
def sinRate (v : ℂ) : ℝ := (sinPotential v).re

theorem isOpen_unitStrip : IsOpen unitStrip := isOpen_lt continuous_re.abs continuous_const

/-- On the strip both factors of a term have positive real part. -/
theorem re_factor_pos {v : ℂ} (hv : v ∈ unitStrip) (m : ℕ) :
    0 < (1 + v / (m + 1)).re ∧ 0 < (1 - v / (m + 1)).re := by
  have h : |v.re / (m + 1)| < 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 1), div_lt_one (by positivity)]
    exact lt_of_lt_of_le hv (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have e : (v / (m + 1)).re = v.re / (m + 1) := by
    rw [show ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re]
  rw [abs_lt] at h
  simp only [add_re, sub_re, one_re, e]
  exact ⟨by linarith, by linarith⟩

/-- A term is differentiable on the strip. -/
theorem differentiableAt_sinTerm {v : ℂ} (hv : v ∈ unitStrip) (m : ℕ) :
    DifferentiableAt ℂ (sinTerm m) v :=
  ((((differentiableAt_id (x := v)).div_const _).const_add _).clog (Or.inl (re_factor_pos hv m).1)).add
    ((((differentiableAt_id (x := v)).div_const _).const_sub _).clog (Or.inl (re_factor_pos hv m).2))

/-- A primitive term has the derivative `sinTerm m`. -/
theorem hasDerivAt_sinPrimTerm {v : ℂ} (hv : v ∈ unitStrip) (m : ℕ) :
    HasDerivAt (sinPrimTerm m) (sinTerm m v) v := by
  have ha : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  obtain ⟨h1, h2⟩ := re_factor_pos hv m
  have p1 : 1 + v / ((m : ℂ) + 1) ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have p2 : 1 - v / ((m : ℂ) + 1) ≠ 0 := fun h => by rw [h] at h2; simp at h2
  have d1 := (((hasDerivAt_id v).div_const ((m : ℂ) + 1)).const_add 1).clog (Or.inl h1)
  have d2 := (((hasDerivAt_id v).div_const ((m : ℂ) + 1)).const_sub 1).clog (Or.inl h2)
  refine (((((hasDerivAt_id v).const_add ((m : ℂ) + 1)).mul d1).sub
    (((hasDerivAt_id v).const_sub ((m : ℂ) + 1)).mul d2)).sub
      ((hasDerivAt_id v).const_mul 2)).congr_deriv ?_
  simp only [id_eq, sinTerm]
  have e1 : ((m : ℂ) + 1 + v) * (1 / ((m : ℂ) + 1) / (1 + v / ((m : ℂ) + 1))) = 1 := by
    rw [show (m : ℂ) + 1 + v = ((m : ℂ) + 1) * (1 + v / ((m : ℂ) + 1)) by field_simp, mul_div_assoc',
      mul_right_comm, mul_one_div, div_self ha, one_mul, div_self p1]
  have e2 : ((m : ℂ) + 1 - v) * (-(1 / ((m : ℂ) + 1)) / (1 - v / ((m : ℂ) + 1))) = -1 := by
    rw [show (m : ℂ) + 1 - v = ((m : ℂ) + 1) * (1 - v / ((m : ℂ) + 1)) by field_simp, neg_div,
      mul_neg, mul_div_assoc', mul_right_comm, mul_one_div, div_self ha, one_mul, div_self p2]
  linear_combination e1 - e2

/-- Bounds on a term and on a primitive term far out in the product. -/
theorem norm_sinTerm_le {v : ℂ} {R : ℝ} (hv : ‖v‖ ≤ R) {m : ℕ} (hm : 2 * R ≤ m + 1) :
    ‖sinTerm m v‖ ≤ 2 * R ^ 2 / ((m : ℝ) + 1) ^ 2 ∧
      ‖sinPrimTerm m v‖ ≤ 8 * R ^ 3 / ((m : ℝ) + 1) ^ 2 := by
  set a : ℂ := (m : ℂ) + 1 with ha
  set u := v / a with hu
  have hR : 0 ≤ R := (norm_nonneg v).trans hv
  have han : ‖a‖ = (m : ℝ) + 1 := by
    rw [ha, show (m : ℂ) + 1 = ((m + 1 : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hun : ‖u‖ ≤ R / ((m : ℝ) + 1) := by rw [hu, norm_div, han]; gcongr
  have hu2 : ‖u‖ ≤ 1 / 2 := hun.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  have q1 := norm_log_one_add_sub_self_le (z := u) (by linarith)
  have q2 := norm_log_one_add_sub_self_le (z := -u) (by rw [norm_neg]; linarith)
  rw [norm_neg] at q2
  have r1 := norm_log_sub_logTaylor_le 2 (z := u) (by linarith)
  have r2 := norm_log_sub_logTaylor_le 2 (z := -u) (by rw [norm_neg]; linarith)
  rw [norm_neg] at r2
  have hT : ∀ z : ℂ, logTaylor (2 + 1) z = z - z ^ 2 / 2 := fun z => by
    rw [logTaylor_succ, logTaylor_succ, logTaylor_succ, logTaylor_zero]
    simp
    ring
  rw [hT] at r1 r2
  have hsum : ‖log (1 + u) + log (1 - u)‖ ≤ 2 * ‖u‖ ^ 2 := by
    have e : log (1 + u) + log (1 - u) = (log (1 + u) - u) + (log (1 + -u) - -u) := by
      rw [← sub_eq_add_neg]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith [pow_nonneg (norm_nonneg u) 2]
  constructor
  · show ‖log (1 + u) + log (1 - u)‖ ≤ _
    refine hsum.trans ?_
    rw [show 2 * R ^ 2 / ((m : ℝ) + 1) ^ 2 = 2 * (R / ((m : ℝ) + 1)) ^ 2 by rw [div_pow]; ring]
    gcongr
  · have hva : v = a * u := by
      rw [hu]; exact (mul_div_cancel₀ v (by rw [ha]; exact Nat.cast_add_one_ne_zero m)).symm
    have e : sinPrimTerm m v = a * (((log (1 + u) - (u - u ^ 2 / 2)) -
        (log (1 + -u) - (-u - (-u) ^ 2 / 2))) + u * (log (1 + u) + log (1 - u))) := by
      show (a + v) * log (1 + u) - (a - v) * log (1 - u) - 2 * v = _
      rw [← sub_eq_add_neg]
      linear_combination (log (1 + u) + log (1 - u) - 2) * hva
    rw [e, norm_mul, han]
    have h3 : ‖((log (1 + u) - (u - u ^ 2 / 2)) -
        (log (1 + -u) - (-u - (-u) ^ 2 / 2))) + u * (log (1 + u) + log (1 - u))‖ ≤ 8 * ‖u‖ ^ 3 := by
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_sub_le _ _) (le_refl _)).trans ?_
      rw [norm_mul]
      have : ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / ((2 : ℕ) + 1) ≤ 2 * ‖u‖ ^ 3 := by
        norm_num
        nlinarith [pow_nonneg (norm_nonneg u) 3]
      nlinarith [mul_le_mul_of_nonneg_left hsum (norm_nonneg u), pow_nonneg (norm_nonneg u) 3]
    calc ((m : ℝ) + 1) * _ ≤ ((m : ℝ) + 1) * (8 * ‖u‖ ^ 3) := by gcongr
      _ ≤ ((m : ℝ) + 1) * (8 * (R / ((m : ℝ) + 1)) ^ 3) := by gcongr
      _ = 8 * R ^ 3 / ((m : ℝ) + 1) ^ 2 := by field_simp

/-- The two series converge on the strip. -/
theorem summable_sinTerm (v : ℂ) :
    (Summable fun m : ℕ => sinTerm m v) ∧ Summable fun m : ℕ => sinPrimTerm m v := by
  have hs : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
    have := (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective (add_left_injective 1)
    simpa [Function.comp_def] using this
  constructor
  · refine (hs.mul_left (2 * ‖v‖ ^ 2)).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop ⌈2 * ‖v‖⌉₊] with m hm
    rw [mul_one_div]
    exact (norm_sinTerm_le le_rfl ((Nat.ceil_le.1 hm).trans (by linarith))).1
  · refine (hs.mul_left (8 * ‖v‖ ^ 3)).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop ⌈2 * ‖v‖⌉₊] with m hm
    rw [mul_one_div]
    exact (norm_sinTerm_le le_rfl ((Nat.ceil_le.1 hm).trans (by linarith))).2

/-- The sum of the primitives is differentiable with derivative the sum of the terms, which is
itself differentiable. -/
theorem hasDerivAt_sincPrim {v : ℂ} (hv : v ∈ unitStrip) :
    HasDerivAt sincPrim (sincLog v) v ∧ DifferentiableAt ℂ sincLog v := by
  set R : ℝ := ‖v‖ + 1
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * R)
  set U : Set ℂ := unitStrip ∩ Metric.ball 0 R
  have hU : IsOpen U := isOpen_unitStrip.inter Metric.isOpen_ball
  have hvU : v ∈ U := ⟨hv, by simp [R]⟩
  have hle : ∀ w ∈ U, ∀ m : ℕ, ‖sinTerm (m + N) w‖ ≤ 2 * R ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) ∧
      ‖sinPrimTerm (m + N) w‖ ≤ 8 * R ^ 3 * (1 / ((m : ℝ) + 1) ^ 2) := by
    intro w hw m
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hw.2).le
    have hR0 : 0 ≤ R := (norm_nonneg w).trans hwR
    obtain ⟨b1, b2⟩ := norm_sinTerm_le hwR (m := m + N) (by push_cast; linarith)
    rw [mul_one_div, mul_one_div]
    exact ⟨b1.trans (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) N]),
      b2.trans (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) N])⟩
  have hs : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
    have := (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective (add_left_injective 1)
    simpa [Function.comp_def] using this
  have hd1 : DifferentiableOn ℂ (fun w => ∑' m, sinTerm (m + N) w) U :=
    differentiableOn_tsum_of_summable_norm (hs.mul_left _)
      (fun m w hw => (differentiableAt_sinTerm hw.1 _).differentiableWithinAt) hU
      fun m w hw => (hle w hw m).1
  have hd2 : DifferentiableOn ℂ (fun w => ∑' m, sinPrimTerm (m + N) w) U :=
    differentiableOn_tsum_of_summable_norm (hs.mul_left _)
      (fun m w hw => (hasDerivAt_sinPrimTerm hw.1 _).differentiableAt.differentiableWithinAt) hU
      fun m w hw => (hle w hw m).2
  have hd : HasDerivAt (fun w => ∑' m, sinPrimTerm (m + N) w) (∑' m, sinTerm (m + N) v) v := by
    have h := hasSum_deriv_of_summable_norm (hs.mul_left _)
      (fun m w hw => (hasDerivAt_sinPrimTerm hw.1 (m + N)).differentiableAt.differentiableWithinAt)
      hU (fun m w hw => (hle w hw m).2) hvU
    have e : deriv (fun w => ∑' m, sinPrimTerm (m + N) w) v = ∑' m, sinTerm (m + N) v := by
      rw [← h.tsum_eq]
      exact tsum_congr fun m => (hasDerivAt_sinPrimTerm hv (m + N)).deriv
    exact e ▸ (hd2.differentiableAt (hU.mem_nhds hvU)).hasDerivAt
  have e1 : sincLog = fun w => ∑ m ∈ range N, sinTerm m w + ∑' m, sinTerm (m + N) w :=
    funext fun w => ((summable_sinTerm w).1.sum_add_tsum_nat_add N).symm
  have e2 : sincPrim = fun w => ∑ m ∈ range N, sinPrimTerm m w + ∑' m, sinPrimTerm (m + N) w :=
    funext fun w => ((summable_sinTerm w).2.sum_add_tsum_nat_add N).symm
  constructor
  · rw [e2, e1]
    exact (HasDerivAt.fun_sum fun m _ => hasDerivAt_sinPrimTerm hv m).add hd
  · rw [e1]
    exact (DifferentiableAt.fun_sum fun m _ => differentiableAt_sinTerm hv m).add
      (hd1.differentiableAt (hU.mem_nhds hvU))

/-- The correction is even. -/
theorem sincLog_neg (v : ℂ) : sincLog (-v) = sincLog v := by
  refine tsum_congr fun m => ?_
  simp only [sinTerm, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- The primitive of the correction is odd. -/
theorem sincPrim_neg (v : ℂ) : sincPrim (-v) = -sincPrim v := by
  rw [sincPrim, sincPrim, ← tsum_neg]
  refine tsum_congr fun m => ?_
  simp only [sinPrimTerm, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Both series commute with complex conjugation. -/
theorem sincLog_conj {v : ℂ} (hv : v ∈ unitStrip) :
    sincLog ((starRingEnd ℂ) v) = (starRingEnd ℂ) (sincLog v) ∧
      sincPrim ((starRingEnd ℂ) v) = (starRingEnd ℂ) (sincPrim v) := by
  rw [sincLog, sincLog, sincPrim, sincPrim, Complex.conj_tsum, Complex.conj_tsum]
  have key : ∀ m : ℕ, log (1 + (starRingEnd ℂ) v / (m + 1)) =
      (starRingEnd ℂ) (log (1 + v / (m + 1))) ∧
      log (1 - (starRingEnd ℂ) v / (m + 1)) = (starRingEnd ℂ) (log (1 - v / (m + 1))) := by
    intro m
    have ne : ∀ z : ℂ, 0 < z.re → arg z ≠ Real.pi := fun z hz h => by
      have := (arg_eq_pi_iff.1 h).1; linarith
    obtain ⟨h1, h2⟩ := re_factor_pos hv m
    rw [← log_conj _ (ne _ h1), ← log_conj _ (ne _ h2)]
    simp [map_div₀]
  exact ⟨tsum_congr fun m => by simp [sinTerm, (key m).1, (key m).2],
    tsum_congr fun m => by simp [sinPrimTerm, (key m).1, (key m).2, map_ofNat]⟩

/-- The exponential of the logarithm is the sine. -/
theorem exp_sinLog {v : ℂ} (hv : v ∈ unitStrip) (h0 : v ≠ 0) :
    exp (sinLog v) = sin (Real.pi * v) := by
  have hp : Tendsto (fun n : ℕ => ∏ m ∈ range n, exp (sinTerm m v)) atTop
      (𝓝 (exp (sincLog v))) :=
    (summable_sinTerm v).1.hasSum.cexp.tendsto_prod_nat
  have he : ∀ m : ℕ, exp (sinTerm m v) = 1 - v ^ 2 / ((m : ℂ) + 1) ^ 2 := fun m => by
    obtain ⟨h1, h2⟩ := re_factor_pos hv m
    rw [sinTerm, exp_add, exp_log (fun h => by rw [h] at h1; simp at h1),
      exp_log (fun h => by rw [h] at h2; simp at h2), ← div_pow]
    ring
  simp only [he] at hp
  have := tendsto_nhds_unique (hp.const_mul ((Real.pi : ℂ) * v))
    (Complex.tendsto_euler_sin_prod v)
  rw [← this, sinLog, exp_add, exp_add, exp_log h0, ← ofReal_exp, Real.exp_log Real.pi_pos]

/-- Off the cut the potential has the derivative `sinLog`. -/
theorem hasDerivAt_sinPotential {v : ℂ} (hv : v ∈ unitStrip) (hs : v ∈ slitPlane) :
    HasDerivAt sinPotential (sinLog v) v := by
  refine (((hasDerivAt_id v).mul ((((hasDerivAt_log hs)).const_add _).sub_const 1)).add
    (hasDerivAt_sincPrim hv).1).congr_deriv ?_
  simp only [id_eq, sinLog, mul_inv_cancel₀ (slitPlane_ne_zero hs)]
  ring

/-- Off the cut the logarithm is differentiable. -/
theorem differentiableAt_sinLog {v : ℂ} (hv : v ∈ unitStrip) (hs : v ∈ slitPlane) :
    DifferentiableAt ℂ sinLog v :=
  ((differentiableAt_log hs).const_add _).add (hasDerivAt_sincPrim hv).2

/-- In the upper half-plane the logarithm at `-v` differs from that at `v` by `π i`. -/
theorem sinLog_neg {v : ℂ} (hv : 0 < v.im) :
    sinLog (-v) = sinLog v - Real.pi * I := by
  rw [sinLog, sinLog, sincLog_neg, Complex.log, Complex.log, norm_neg,
    arg_neg_eq_arg_sub_pi_of_im_pos hv]
  push_cast
  ring

/-- The logarithm commutes with conjugation off the cut. -/
theorem sinLog_conj {v : ℂ} (hv : v ∈ unitStrip) (hs : v ∈ slitPlane) :
    sinLog ((starRingEnd ℂ) v) = (starRingEnd ℂ) (sinLog v) ∧
      sinPotential ((starRingEnd ℂ) v) = (starRingEnd ℂ) (sinPotential v) := by
  have ha : arg v ≠ Real.pi := slitPlane_arg_ne_pi hs
  constructor
  · simp [sinLog, log_conj _ ha, (sincLog_conj hv).1]
  · simp [sinPotential, log_conj _ ha, (sincLog_conj hv).2]

/-- The rate is continuous on the whole strip. -/
theorem continuousOn_sinRate : ContinuousOn sinRate unitStrip := by
  have h1 : Continuous fun v : ℂ => v.re * Real.log ‖v‖ - v.im * arg v := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · have hb : ∀ w : ℂ, |w.re * Real.log ‖w‖ - w.im * arg w| ≤
          |‖w‖ * Real.log ‖w‖| + ‖w‖ * Real.pi := fun w => by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_norm]
        exact add_le_add (mul_le_mul_of_nonneg_right (abs_re_le_norm w) (abs_nonneg _))
          (mul_le_mul (abs_im_le_norm w) (abs_arg_le_pi w) (abs_nonneg _) (norm_nonneg _))
      have hc : Continuous fun w : ℂ => |‖w‖ * Real.log ‖w‖| + ‖w‖ * Real.pi :=
        (Real.continuous_mul_log.comp continuous_norm).abs.add (continuous_norm.mul continuous_const)
      have := squeeze_zero_norm (fun w => (Real.norm_eq_abs _).trans_le (hb w))
        (by simpa using hc.tendsto 0)
      simpa [ContinuousAt] using this
    · by_cases hs : v ∈ slitPlane
      · exact (continuous_re.continuousAt.mul ((Real.continuousAt_log (norm_ne_zero_iff.2 hv)).comp
          continuous_norm.continuousAt)).sub
          (continuous_im.continuousAt.mul (continuousAt_arg hs))
      · rw [mem_slitPlane_iff] at hs
        push Not at hs
        refine (continuous_re.continuousAt.mul ((Real.continuousAt_log (norm_ne_zero_iff.2 hv)).comp
          continuous_norm.continuousAt)).sub ?_
        show Tendsto (fun w : ℂ => w.im * arg w) (𝓝 v) (𝓝 (v.im * arg v))
        rw [hs.2, zero_mul]
        refine squeeze_zero_norm (a := fun w : ℂ => |w.im| * Real.pi) (fun w => ?_) ?_
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_arg_le_pi w) (abs_nonneg _)
        · simpa [hs.2] using (show Continuous fun w : ℂ => |w.im| * Real.pi by fun_prop).tendsto v
  have e : sinRate = fun v : ℂ => v.re * (Real.log Real.pi - 1) +
      (v.re * Real.log ‖v‖ - v.im * arg v) + (sincPrim v).re := by
    funext v
    simp [sinRate, sinPotential, mul_re, log_re, log_im]
    ring
  rw [e]
  exact ((continuous_re.mul continuous_const).add h1).continuousOn.add
    (continuous_re.comp_continuousOn fun v hv =>
      (hasDerivAt_sincPrim hv).1.continuousAt.continuousWithinAt)

/-- The rate is symmetric under conjugation. -/
theorem sinRate_conj {v : ℂ} (hv : v ∈ unitStrip) : sinRate ((starRingEnd ℂ) v) = sinRate v := by
  by_cases hs : v ∈ slitPlane
  · rw [sinRate, (sinLog_conj hv hs).2, conj_re]; rfl
  · rw [mem_slitPlane_iff] at hs
    push Not at hs
    rw [conj_eq_iff_im.2 hs.2]

/-- The rates at `v` and `-v` add up to `-π |im v|`. -/
theorem sinRate_add_sinRate_neg (v : ℂ) : sinRate v + sinRate (-v) = -(Real.pi * |v.im|) := by
  simp only [sinRate, sinPotential, sincPrim_neg, add_re, mul_re, neg_re, neg_im, sub_re, sub_im,
    add_im, ofReal_re, ofReal_im, one_re, one_im, log_re, log_im, norm_neg]
  rcases lt_trichotomy 0 v.im with h | h | h
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos h, abs_of_pos h]; ring
  · rw [← h]; simp; ring
  · rw [arg_neg_eq_arg_add_pi_of_im_neg h, abs_of_neg h]; ring

/-- On `0 ≤ re v`, `0 ≤ im v` the imaginary part of the logarithm is the angle of the sine. -/
theorem sinLog_im {v : ℂ} (h0 : 0 ≤ v.re) (h1 : v.re < 1) (h2 : 0 ≤ v.im) (hv : v ≠ 0) :
    (sinLog v).im = sineAngle v.re v.im := by
  set S : Set ℂ := {w | 0 ≤ w.re ∧ w.re < 1 ∧ 0 ≤ w.im ∧ w ≠ 0}
  set S' : Set ℂ := {w | 0 < w.re ∧ w.re < 1 ∧ 0 ≤ w.im}
  have hstrip : ∀ w ∈ S, w ∈ unitStrip ∧ w ∈ slitPlane := by
    rintro w ⟨a, b, c, d⟩
    refine ⟨abs_lt.2 ⟨by linarith, b⟩, ?_⟩
    rcases lt_or_eq_of_le a with a | a
    · exact Or.inl a
    · exact Or.inr fun h => d (Complex.ext a.symm h)
  have hsin : ∀ w ∈ S, sin (Real.pi * w) ≠ 0 ∧ 0 ≤ (sin (Real.pi * w)).re := by
    rintro w hw
    refine ⟨exp_sinLog (hstrip w hw).1 hw.2.2.2 ▸ exp_ne_zero _, ?_⟩
    have := sin_re_nonneg (a := w.re) (b := w.im) ⟨hw.1, hw.2.1.le⟩
    rwa [mul_assoc, ← mul_add, re_add_im] at this
  set D : ℂ → ℂ := fun w => (sinLog w - log (sin (Real.pi * w))) / (2 * Real.pi * I)
  have hint : ∀ w ∈ S, ∃ k : ℤ, D w = k := fun w hw => by
    have := exp_eq_exp_iff_exists_int.1
      ((exp_sinLog (hstrip w hw).1 hw.2.2.2).trans (exp_log (hsin w hw).1).symm)
    obtain ⟨k, hk⟩ := this
    refine ⟨k, ?_⟩
    simp only [D, hk, add_sub_cancel_left]
    rw [mul_div_assoc, div_self two_pi_I_ne_zero, mul_one]
  have hcont : ContinuousOn D S := by
    intro w hw
    obtain ⟨a, b⟩ := hstrip w hw
    refine (ContinuousAt.div_const ?_ _).continuousWithinAt
    refine (differentiableAt_sinLog a b).continuousAt.sub ?_
    refine ContinuousAt.clog (by fun_prop) ?_
    rcases lt_or_eq_of_le (hsin w hw).2 with h | h
    · exact Or.inl h
    · exact Or.inr fun him => (hsin w hw).1 (Complex.ext h.symm him)
  have hS' : IsPreconnected S' := by
    refine Convex.isPreconnected ?_
    have : S' = {w : ℂ | 0 < w.re} ∩ ({w : ℂ | w.re < 1} ∩ {w : ℂ | 0 ≤ w.im}) := by
      ext w; simp [S']
    rw [this]
    exact (convex_halfSpace_re_gt 0).inter
      ((convex_halfSpace_re_lt 1).inter (convex_halfSpace_im_ge 0))
  have hSconn : IsPreconnected S := by
    refine hS'.subset_closure (fun w hw => ⟨hw.1.le, hw.2.1, hw.2.2, fun h => by simp [h] at hw; exact lt_irrefl _ hw.1⟩) ?_
    rintro w ⟨a, b, c, d⟩
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set t := min (ε / 2) ((1 - w.re) / 2) with ht
    have htp : 0 < t := lt_min (by linarith) (by linarith)
    refine ⟨w + (t : ℂ), ⟨by simp; linarith, by simp; linarith [min_le_right (ε / 2) ((1 - w.re) / 2)],
      by simpa using c⟩, ?_⟩
    rw [dist_eq, sub_add_cancel_left, norm_neg, norm_real, Real.norm_of_nonneg htp.le]
    linarith [min_le_left (ε / 2) ((1 - w.re) / 2)]
  have hhalf : (1 / 2 : ℂ) ∈ S := by simp [S]; norm_num
  have hv' : v ∈ S := ⟨h0, h1, h2, hv⟩
  have himage : ((fun w => (D w).re) '' S).Subsingleton := by
    have hpre := hSconn.image (fun w => (D w).re) (continuous_re.comp_continuousOn hcont)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := hint x hx
    obtain ⟨j, hj⟩ := hint y hy
    show (D x).re = (D y).re
    by_contra hne
    rw [hi, hj, intCast_re, intCast_re] at hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    wlog hlt : i < j generalizing x y i j
    · exact this y hy x hx j hj i hi (Ne.symm hne) hij.symm (by omega)
    have := hpre.Icc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      (show (i : ℝ) + 1 / 2 ∈ Set.Icc (D x).re (D y).re by
        rw [hi, hj, intCast_re, intCast_re]
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        exact ⟨by linarith, by linarith⟩)
    obtain ⟨z, hz, hzv⟩ := this
    obtain ⟨k, hk⟩ := hint z hz
    simp only [hk, intCast_re] at hzv
    have : (2 * k : ℤ) = 2 * i + 1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = 2 * i + 1)
    omega
  have hDhalf : (D (1 / 2)).re = 0 := by
    have e1 : (sinLog (1 / 2)).im = 0 := by
      have hm : (1 / 2 : ℂ) ∈ unitStrip := (hstrip _ hhalf).1
      have := (sinLog_conj hm (hstrip _ hhalf).2).1
      rw [show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat]] at this
      exact (conj_eq_iff_im.1 this.symm)
    have e2 : log (sin (Real.pi * (1 / 2 : ℂ))) = 0 := by
      rw [mul_one_div]; simp
    simp only [D, e2, sub_zero]
    rw [show (2 * (Real.pi : ℂ) * I) = ((2 * Real.pi : ℝ) : ℂ) * I by push_cast; ring]
    rw [one_div] at e1
    simp [div_re, e1]
  have hD0 : (D v).re = 0 := hDhalf ▸ himage ⟨v, hv', rfl⟩ ⟨1 / 2, hhalf, rfl⟩
  obtain ⟨k, hk⟩ := hint v hv'
  have hk0 : (k : ℂ) = 0 := by
    rw [hk, intCast_re] at hD0
    exact_mod_cast hD0
  rw [hk0] at hk
  have : sinLog v = log (sin (Real.pi * v)) := by
    simp only [D, div_eq_zero_iff, two_pi_I_ne_zero, or_false, sub_eq_zero] at hk
    exact hk
  rw [this, log_im, sineAngle, mul_assoc, ← mul_add, re_add_im]

end QuantumGroup.SixJAsymptotic
