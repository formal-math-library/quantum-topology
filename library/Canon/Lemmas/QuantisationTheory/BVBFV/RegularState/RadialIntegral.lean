/-
A radial integral which is a polynomial in a logarithm.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Logarithms as radial integrals

The integral over `ℝⁿ` of the power `p` of the logarithm of the distance `r` to the origin, divided
by `r ^ n` and cut off at a multiple of `t` and at one, is for small `t` a polynomial of degree
`p + 1` in the logarithm of `t`.

## Main definitions

* `QuantisationTheory.BVBFV.innerCut`, `QuantisationTheory.BVBFV.outerCut`: the cut-offs.
* `QuantisationTheory.BVBFV.radialWeight`: the integrand times `r ^ n`.

## Main results

* `QuantisationTheory.BVBFV.exists_integral_radialWeight`: the integral.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A smooth function equal to one up to `1 / 4` and to zero from `1 / 2` on. -/
def innerCut (s : ℝ) : ℝ := smoothTransition (2 - 4 * s)

/-- A smooth function equal to one up to `1 / 2` and to zero from one on. -/
def outerCut (r : ℝ) : ℝ := smoothTransition (2 - 2 * r)

theorem contDiff_innerCut : ContDiff ℝ ∞ innerCut :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem contDiff_outerCut : ContDiff ℝ ∞ outerCut :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem innerCut_eq_one {s : ℝ} (hs : s ≤ 1 / 4) : innerCut s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem innerCut_eq_zero {s : ℝ} (hs : 1 / 2 ≤ s) : innerCut s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem outerCut_eq_one {r : ℝ} (hr : r ≤ 1 / 2) : outerCut r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem outerCut_eq_zero {r : ℝ} (hr : 1 ≤ r) : outerCut r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The power `p` of the logarithm of `r`, cut off at a multiple of `t` and at one. -/
def radialWeight (p : ℕ) (t r : ℝ) : ℝ := outerCut r * innerCut (t / r) * log r ^ p

/-- The integral between the two cut-offs. -/
theorem exists_setIntegral_radialWeight (p : ℕ) : ∃ c : ℕ → ℝ, c (p + 1) ≠ 0 ∧
    ∀ t, 0 < t → t < 1 / 8 → ∫ r in Ioi (0 : ℝ), radialWeight p t r * r⁻¹ =
      ∑ j ∈ Finset.range (p + 2), c j * log t ^ j := by
  set A : ℕ → ℝ := fun j => p.choose j * ∫ s in (2 : ℝ)..4, innerCut s⁻¹ * log s ^ (p - j) * s⁻¹
  set B : ℕ → ℝ := fun j => ((p + 1).choose j * log 4 ^ (p + 1 - j)) / (p + 1)
  set C : ℝ := log (1 / 2) ^ (p + 1) / (p + 1) +
    ∫ r in (1 / 2 : ℝ)..1, outerCut r * log r ^ p * r⁻¹
  refine ⟨fun j => A j - B j + if j = 0 then C else 0, ?_, fun t ht ht' => ?_⟩
  · have : (p : ℝ) + 1 ≠ 0 := by positivity
    simp [A, B, this]
  have hcont : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun r => radialWeight p t r * r⁻¹) volume a b := fun a b ha hab => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    have hne : ∀ r ∈ Icc a b, r ≠ 0 := fun r hr => (ha.trans_le hr.1).ne'
    refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
      contDiff_outerCut.continuous.continuousOn (contDiff_innerCut.continuous.comp_continuousOn
        (continuousOn_const.div continuousOn_id hne))) ((continuousOn_log.mono hne).pow p))
      (continuousOn_id.inv₀ hne)
  have h1 : ∫ r in Ioi (0 : ℝ), radialWeight p t r * r⁻¹ =
      ∫ r in (2 * t)..1, radialWeight p t r * r⁻¹ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun r hr => mem_Ioi.2 (by linarith [hr.1])) fun r hr => ?_
    have hr0 : 0 < r := hr.1
    rcases le_or_gt r (2 * t) with h | h
    · rw [radialWeight, innerCut_eq_zero (by rw [le_div_iff₀ hr0]; linarith)]
      simp
    · rw [radialWeight, outerCut_eq_zero (not_lt.1 fun h' => hr.2 ⟨h, h'.le⟩)]
      simp
  have hI1 : ∫ r in (2 * t)..(4 * t), radialWeight p t r * r⁻¹ =
      ∑ j ∈ Finset.range (p + 2), A j * log t ^ j := by
    have hi : ∀ j, IntervalIntegrable (fun s => innerCut s⁻¹ * log s ^ j * s⁻¹) volume 2 4 :=
      fun j => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by norm_num)]
        have hne : ∀ s ∈ Icc (2 : ℝ) 4, s ≠ 0 := fun s hs => by linarith [hs.1]
        exact ((contDiff_innerCut.continuous.comp_continuousOn (continuousOn_id.inv₀ hne)).mul
          ((continuousOn_log.mono hne).pow j)).mul (continuousOn_id.inv₀ hne)
    rw [mul_comm 2 t, mul_comm 4 t, ← intervalIntegral.smul_integral_comp_mul_left, smul_eq_mul,
      ← intervalIntegral.integral_const_mul]
    have e : ∀ s ∈ uIcc (2 : ℝ) 4, t * (radialWeight p t (t * s) * (t * s)⁻¹) =
        ∑ j ∈ Finset.range (p + 1), log t ^ j * p.choose j *
          (innerCut s⁻¹ * log s ^ (p - j) * s⁻¹) := fun s hs => by
      rw [uIcc_of_le (by norm_num)] at hs
      have hs0 : s ≠ 0 := by linarith [hs.1]
      rw [radialWeight, outerCut_eq_one (by nlinarith [hs.2]), log_mul ht.ne' hs0, add_pow,
        show t / (t * s) = s⁻¹ by field_simp, one_mul, Finset.mul_sum, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_finsetSum
      fun j _ => (hi _).const_mul _, Finset.sum_range_succ _ (p + 1)]
    simp only [intervalIntegral.integral_const_mul, A, Nat.choose_succ_self, Nat.cast_zero,
      zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hI2 : ∫ r in (4 * t)..(1 / 2), radialWeight p t r * r⁻¹ =
      log (1 / 2) ^ (p + 1) / (p + 1) - ∑ j ∈ Finset.range (p + 2), B j * log t ^ j := by
    have hp : (p : ℝ) + 1 ≠ 0 := by positivity
    have e : ∀ r ∈ uIcc (4 * t) (1 / 2), radialWeight p t r * r⁻¹ = log r ^ p * r⁻¹ ∧ r ≠ 0 :=
      fun r hr => by
        rw [uIcc_of_le (by linarith)] at hr
        have hr0 : 0 < r := by linarith [hr.1]
        rw [radialWeight, outerCut_eq_one hr.2,
          innerCut_eq_one (by rw [div_le_iff₀ hr0]; linarith [hr.1])]
        exact ⟨by ring, hr0.ne'⟩
    have hd : ∀ r ∈ uIcc (4 * t) (1 / 2), HasDerivAt (fun r => log r ^ (p + 1) / ((p : ℝ) + 1))
        (log r ^ p * r⁻¹) r := fun r hr => by
      convert! ((hasDerivAt_log (e r hr).2).pow (p + 1)).div_const ((p : ℝ) + 1) using 1
      push_cast
      field_simp
    have hint : IntervalIntegrable (fun r => log r ^ p * r⁻¹) volume (4 * t) (1 / 2) :=
      ContinuousOn.intervalIntegrable fun r hr => (((continuousAt_log (e r hr).2).pow p).mul
        (continuousAt_id.inv₀ (e r hr).2)).continuousWithinAt
    rw [intervalIntegral.integral_congr fun r hr => (e r hr).1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, log_mul (by norm_num) ht.ne',
      add_comm (log 4), add_pow, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [B]; ring
  have hI3 : ∫ r in (1 / 2)..1, radialWeight p t r * r⁻¹ =
      ∫ r in (1 / 2 : ℝ)..1, outerCut r * log r ^ p * r⁻¹ := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hr0 : 0 < r := by linarith [hr.1]
    simp only [radialWeight]
    rw [innerCut_eq_one (by rw [div_le_iff₀ hr0]; linarith [hr.1]), mul_one]
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hcont _ (4 * t) (by linarith)
    (by linarith)) (hcont _ _ (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont (4 * t) (1 / 2) (by linarith)
    (by linarith)) (hcont _ _ (by norm_num) (by norm_num)), hI1, hI2, hI3]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range (p + 2)) 0 fun j => C * log t ^ j]
  simp only [Finset.mem_range, Nat.zero_lt_succ, if_true, pow_zero, mul_one, C]
  ring

/-- The weight vanishes from one on. -/
theorem radialWeight_eq_zero (p : ℕ) (t : ℝ) {r : ℝ} (hr : 1 ≤ r) : radialWeight p t r = 0 := by
  rw [radialWeight, outerCut_eq_zero hr, zero_mul, zero_mul]

/-- The integrand is continuous and has compact support. -/
theorem integrable_radialWeight {n : ℕ} (hn : n ≠ 0) (p : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable fun v : EuclideanSpace ℝ (Fin n) => radialWeight p t ‖v‖ * (‖v‖ ^ n)⁻¹ := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun v => ?_)
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun v hv => ?_)
  · by_cases hv : v = 0
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds v ht] with w hw
      rw [hv, mem_ball_zero_iff] at hw
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [hn]
      · rw [radialWeight, innerCut_eq_zero, mul_zero, zero_mul, zero_mul]
        rw [le_div_iff₀ (norm_pos_iff.2 hw0)]
        linarith
    · have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have hn : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖) v :=
        continuous_norm.continuousAt
      exact (((contDiff_outerCut.continuous.continuousAt.comp hn).mul
        (contDiff_innerCut.continuous.continuousAt.comp (continuousAt_const.div hn hv'))).mul
          ((hn.log hv').pow p)).mul ((hn.pow n).inv₀ (pow_ne_zero _ hv'))
  · rw [radialWeight_eq_zero, zero_mul]
    simpa using (not_le.1 fun h => hv (mem_closedBall_zero_iff.2 h)).le

/-- **The integral is a polynomial in the logarithm of `t`** for small `t`. -/
theorem exists_integral_radialWeight {n : ℕ} (hn : n ≠ 0) (p : ℕ) : ∃ c : ℕ → ℝ, c (p + 1) ≠ 0 ∧
    ∀ t, 0 < t → t < 1 / 8 →
      ∫ v : EuclideanSpace ℝ (Fin n), radialWeight p t ‖v‖ * (‖v‖ ^ n)⁻¹ =
        ∑ j ∈ Finset.range (p + 2), c j * log t ^ j := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨c, hc, h⟩ := exists_setIntegral_radialWeight p
  set a := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) *
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1)
  have ha : a ≠ 0 := by
    refine mul_ne_zero (by simpa using hn) ?_
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨(Metric.measure_ball_pos _ _ one_pos).ne', measure_ball_lt_top.ne⟩
  refine ⟨fun j => a * c j, mul_ne_zero ha hc, fun t ht ht' => ?_⟩
  rw [integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun r => radialWeight p t r * (r ^ n)⁻¹), nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [setIntegral_congr_fun (g := fun r => radialWeight p t r * r⁻¹) measurableSet_Ioi
    fun r hr => ?_, h t ht ht', Finset.mul_sum]
  · exact Finset.sum_congr rfl fun j _ => by ring
  · have hr' : r ≠ 0 := (mem_Ioi.1 hr).ne'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    field_simp
    ring

end QuantisationTheory.BVBFV

end
