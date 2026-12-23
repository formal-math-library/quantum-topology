import Canon.NumberTheory.PrimeCounting.LogarithmicIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev

open Filter Asymptotics MeasureTheory Topology

namespace Real

/-- `t ↦ 1 / log t` is continuous on `(1, ∞)`, where `log t > 0`. -/
private lemma continuousOn_one_div_log : ContinuousOn (fun t : ℝ => 1 / log t) (Set.Ioi 1) := by
  intro x hx
  have hx' : (1 : ℝ) < x := hx
  have : x ≠ 0 := by linarith
  have : log x ≠ 0 := (log_pos hx').ne'
  exact ContinuousAt.continuousWithinAt (by fun_prop)

/-- `t ↦ 1 / log t` is interval integrable between any two points of `(1, ∞)`. -/
private lemma intervalIntegrable_one_div_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) volume a b := by
  refine (continuousOn_one_div_log.mono fun t ht => ?_).intervalIntegrable
  show (1 : ℝ) < t
  rcases Set.mem_uIcc.1 ht with h | h <;> linarith [h.1]

/-- Degenerate case (basepoint): `Li(2) = 0`; the integral starts at `2`, so this is not the
principal-value `li`, which has `li(2) ≈ 1.045`.
Catalogue: nt-def-logarithmic-integral. -/
theorem logIntegral_two : logIntegral 2 = 0 := by
  unfold logIntegral
  exact intervalIntegral.integral_same

/-- Characterisation: `Li` is differentiable on `(1, ∞)` with `Li'(x) = 1 / log x` (natural log).
Catalogue: nt-def-logarithmic-integral. -/
theorem hasDerivAt_logIntegral {x : ℝ} (hx : 1 < x) : HasDerivAt logIntegral (1 / log x) x := by
  show HasDerivAt (fun u => ∫ t in (2 : ℝ)..u, 1 / log t) (1 / log x) x
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_one_div_log (by norm_num) hx)
    (continuousOn_one_div_log.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (continuousOn_one_div_log.continuousAt (Ioi_mem_nhds hx))

/-- Characterisation (monotonicity bounds): for `x ≥ 2`, since `1 / log t` decreases on `[2, x]`,
`(x - 2) / log x ≤ Li(x) ≤ (x - 2) / log 2`; in particular `Li(x) > 0` for `x > 2`.
Catalogue: nt-def-logarithmic-integral. -/
theorem logIntegral_bounds {x : ℝ} (hx : 2 ≤ x) :
    (x - 2) / log x ≤ logIntegral x ∧ logIntegral x ≤ (x - 2) / log 2 := by
  have hI := intervalIntegrable_one_div_log (a := 2) (b := x) (by norm_num) (by linarith)
  unfold logIntegral
  constructor
  · have h1 : (x - 2) / log x = ∫ _ in (2 : ℝ)..x, 1 / log x := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div]
    rw [h1]
    exact intervalIntegral.integral_mono_on hx (by simp) hI fun t ht =>
      one_div_le_one_div_of_le (log_pos (by linarith [ht.1])) (log_le_log (by linarith [ht.1]) ht.2)
  · have h2 : (x - 2) / log 2 = ∫ _ in (2 : ℝ)..x, 1 / log 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div]
    rw [h2]
    exact intervalIntegral.integral_mono_on hx hI (by simp) fun t ht =>
      one_div_le_one_div_of_le (log_pos (by norm_num)) (log_le_log (by norm_num) ht.1)

/-- `Li(x) ∼ x / log x` as `x → ∞`.
Catalogue: nt-def-logarithmic-integral. -/
theorem logIntegral_isEquivalent : logIntegral ~[atTop] fun x => x / log x := by
  have key : ∀ x : ℝ, 2 ≤ x →
      logIntegral x - x / log x = (∫ t in (2 : ℝ)..x, 1 / log t ^ 2) - 2 / log 2 := by
    intro x hx
    have hI := intervalIntegrable_one_div_log (a := 2) (b := x) (by norm_num) (by linarith)
    have hI2 := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num)
      (by linarith)
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun t => t / log t) (1 / log t - 1 / log t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hl : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
      refine ((hasDerivAt_id' t).div (hasDerivAt_log ht0) hl).congr_deriv ?_
      field
    have hFTC : (∫ t in (2 : ℝ)..x, 1 / log t) - (∫ t in (2 : ℝ)..x, 1 / log t ^ 2) =
        x / log x - 2 / log 2 := by
      rw [← intervalIntegral.integral_sub hI hI2]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hI.sub hI2)
    unfold logIntegral
    linarith
  have h0 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    · filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (log_pos hx) (by linarith)
  have htop : Tendsto (fun x : ℝ => x / log x) atTop atTop :=
    h0.inv_tendsto_nhdsGT_zero.congr fun x => by simp only [Pi.inv_apply, inv_div]
  have hconst : (fun _ : ℝ => 2 / log 2) =o[atTop] fun x => x / log x :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp htop))
  have hsq : (fun x : ℝ => x / log x ^ 2) =o[atTop] fun x => x / log x := by
    refine isLittleO_iff_tendsto' (by simp) |>.mpr ?_
    refine Tendsto.congr' (f₁ := fun x ↦ (log x)⁻¹) ?_ tendsto_log_atTop.inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop 0] with x _
    field
  have hsmall : (fun x => (∫ t in (2 : ℝ)..x, 1 / log t ^ 2) - 2 / log 2) =o[atTop]
      fun x => x / log x :=
    (Chebyshev.integral_one_div_log_sq_isBigO.trans_isLittleO hsq).sub hconst
  show (logIntegral - fun x => x / log x) =o[atTop] fun x => x / log x
  refine hsmall.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact (key x hx).symm

end Real
