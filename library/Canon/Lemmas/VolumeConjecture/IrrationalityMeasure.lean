import Canon.NumberTheory.IrrationalityMeasure
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic

/-!
# Multiples of the inverse of a number of finite irrationality measure

For an irrational number `a` of finite irrationality measure the distance from `N / a` to the
nearest integer is bounded below by a negative power of `N`, so that the logarithm of this
distance, divided by `N`, tends to `0`.  This is the Diophantine condition under which the
coloured Jones polynomials of the figure-eight knot have the expected growth at
`exp (2πi a / N)`.

## Main results

* `VolumeConjecture.le_abs_div_sub_round`: the lower bound for the distance.
* `VolumeConjecture.tendsto_log_abs_sub_round_div`: the limit.
-/

open Filter Topology

namespace VolumeConjecture

/-- The distance from `N / a` to an integer `m ≠ 0` is bounded below in terms of the constants
`C`, `μ` of a lower bound `C q ^ (-μ) ≤ |a - p / q|`: it is at least `C |m| ^ (-μ) / |a|`. -/
theorem le_abs_div_sub_intCast {a C μ : ℝ} (ha : a ≠ 0) (hC : 0 ≤ C)
    (h : ∀ (p : ℤ) (q : ℕ), 1 ≤ q → C * (q : ℝ) ^ (-μ) ≤ |a - p / q|)
    (N : ℕ) {m : ℤ} (hm : m ≠ 0) :
    C * (|m| : ℝ) ^ (-μ) / |a| ≤ |(N : ℝ) / a - m| := by
  have ha' : 0 < |a| := abs_pos.2 ha
  have hm' : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
    exact_mod_cast this
  -- the bound for the fraction `N / m`, written with a positive denominator
  have key : C * (|m| : ℝ) ^ (-μ) ≤ |a - (N : ℝ) / m| := by
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · have h1 := h (-(N : ℤ)) m.natAbs (Int.natAbs_pos.2 hm)
      have e1 : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have e2 : |(m : ℝ)| = -(m : ℝ) := abs_of_neg (by exact_mod_cast hneg)
      rw [e1] at h1
      have e3 : ((-(N : ℤ) : ℤ) : ℝ) / |(m : ℝ)| = (N : ℝ) / m := by
        rw [e2]
        push_cast
        rw [neg_div_neg_eq]
      rwa [e3] at h1
    · have h1 := h (N : ℤ) m.natAbs (Int.natAbs_pos.2 hm)
      have e1 : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have e2 : |(m : ℝ)| = (m : ℝ) := abs_of_pos (by exact_mod_cast hpos)
      rw [e1] at h1
      have e3 : (((N : ℤ) : ℤ) : ℝ) / |(m : ℝ)| = (N : ℝ) / m := by
        rw [e2]
        push_cast
        rfl
      rwa [e3] at h1
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have e : |(N : ℝ) / a - m| = |(m : ℝ)| / |a| * |a - (N : ℝ) / m| := by
    rw [← abs_div, ← abs_mul, ← abs_neg]
    congr 1
    field_simp
    ring
  rw [e]
  have h2 : C * (|m| : ℝ) ^ (-μ) / |a| ≤ |(m : ℝ)| / |a| * (C * (|m| : ℝ) ^ (-μ)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right ha']
    exact le_mul_of_one_le_left (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)) hm'
  exact h2.trans (mul_le_mul_of_nonneg_left key (div_nonneg (abs_nonneg _) ha'.le))

/-- For an irrational number `a` of finite irrationality measure, with constants `C`, `μ` as in
the definition, the distance from `N / a` to the nearest integer is at least
`C (N / |a| + 1) ^ (-μ) / |a|` as soon as `N > |a| / 2`. -/
theorem le_abs_div_sub_round {a C μ : ℝ} (ha : a ≠ 0) (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (h : ∀ (p : ℤ) (q : ℕ), 1 ≤ q → C * (q : ℝ) ^ (-μ) ≤ |a - p / q|)
    {N : ℕ} (hN : |a| / 2 < N) :
    C * ((N : ℝ) / |a| + 1) ^ (-μ) / |a| ≤ |(N : ℝ) / a - round ((N : ℝ) / a)| := by
  have ha' : 0 < |a| := abs_pos.2 ha
  have hx : 1 / 2 < |(N : ℝ) / a| := by
    rw [abs_div, Nat.abs_cast, lt_div_iff₀ ha']
    linarith
  have hr := abs_sub_round ((N : ℝ) / a)
  have hm : round ((N : ℝ) / a) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, sub_zero] at hr
    linarith
  have hm1 : (1 : ℝ) ≤ |((round ((N : ℝ) / a) : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |round ((N : ℝ) / a)| := Int.one_le_abs hm
    exact_mod_cast this
  have hm2 : |((round ((N : ℝ) / a) : ℤ) : ℝ)| ≤ (N : ℝ) / |a| + 1 := by
    have h1 : |((round ((N : ℝ) / a) : ℤ) : ℝ)| ≤
        |(N : ℝ) / a| + |(N : ℝ) / a - round ((N : ℝ) / a)| := by
      have := abs_sub_abs_le_abs_sub ((round ((N : ℝ) / a) : ℤ) : ℝ) ((N : ℝ) / a)
      rw [abs_sub_comm] at this
      linarith
    have h2 : |(N : ℝ) / a| = (N : ℝ) / |a| := by rw [abs_div, Nat.abs_cast]
    linarith
  refine le_trans ?_ (le_abs_div_sub_intCast ha hC h N hm)
  rw [div_le_div_iff_of_pos_right ha']
  refine mul_le_mul_of_nonneg_left ?_ hC
  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos hm1) hm2 (neg_nonpos.2 hμ)

/-- For an irrational number `a` of finite irrationality measure, the logarithm of the distance
from `N / a` to the nearest integer, divided by `N`, tends to `0` as `N` tends to infinity. -/
theorem tendsto_log_abs_sub_round_div {a : ℝ} (h : Real.HasFiniteIrrationalityMeasure a) :
    Tendsto (fun N : ℕ => Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| / N) atTop (𝓝 0) := by
  obtain ⟨hirr, C, μ, hC, hμ, hb⟩ := h
  have ha : a ≠ 0 := hirr.ne_zero
  have ha' : 0 < |a| := abs_pos.2 ha
  -- the lower bound tends to `0`
  have hx : Tendsto (fun N : ℕ => (N : ℝ) / |a| + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_div_const ha')
  have h1 : Tendsto (fun N : ℕ => Real.log ((N : ℝ) / |a| + 1) / N) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_log_div_mul_add_atTop |a| (-|a|) 1 ha'.ne').comp hx
    refine h2.congr fun N => ?_
    simp only [Function.comp_apply, pow_one]
    congr 1
    field_simp
    ring
  have h3 : Tendsto (fun N : ℕ => Real.log (C / |a|) / N - μ * (Real.log ((N : ℝ) / |a| + 1) / N))
      atTop (𝓝 0) := by
    have h4 : Tendsto (fun N : ℕ => Real.log (C / |a|) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h4.sub (h1.const_mul μ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop ⌈|a| / 2⌉₊, eventually_gt_atTop 0] with N hN hN0
    have hN' : |a| / 2 < N := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hN)
    have hpos : (0 : ℝ) < (N : ℝ) / |a| + 1 := by positivity
    have hlow := le_abs_div_sub_round ha hC.le hμ.le hb hN'
    have hlowpos : 0 < C * ((N : ℝ) / |a| + 1) ^ (-μ) / |a| := by positivity
    have hlog := Real.log_le_log hlowpos hlow
    have e : Real.log (C * ((N : ℝ) / |a| + 1) ^ (-μ) / |a|) =
        Real.log (C / |a|) - μ * Real.log ((N : ℝ) / |a| + 1) := by
      rw [mul_div_right_comm, Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hpos]
      ring
    rw [e] at hlog
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
    have e2 : Real.log (C / |a|) / N - μ * (Real.log ((N : ℝ) / |a| + 1) / N) =
        (Real.log (C / |a|) - μ * Real.log ((N : ℝ) / |a| + 1)) / N := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right hlog hNpos.le
  · filter_upwards with N
    refine div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (abs_nonneg _) ?_) (Nat.cast_nonneg N)
    exact (abs_sub_round _).trans (by norm_num)

end VolumeConjecture
