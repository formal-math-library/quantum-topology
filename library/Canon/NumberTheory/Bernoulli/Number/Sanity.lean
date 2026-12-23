import Canon.NumberTheory.Bernoulli.Number

/-!
# Tests for the Bernoulli numbers

The generating series `∑ B_n x^n / n!` times `e^x - 1` is `x`, and it is the only power series
with this property; the first values are `1, -1/2, 1/6, 0, -1/30`; odd Bernoulli numbers beyond
the first vanish; and the numbers satisfy the recurrence `∑_{k < n} C(n, k) B_k = 0` for `n ≥ 2`.
-/

namespace bernoulliNumber.Sanity

open PowerSeries Nat Finset

/-- The series `∑ B_n x^n / n!` multiplied by `e^x - 1` is `x`: it is `x / (e^x - 1)`. -/
theorem mk_bernoulliNumber_mul_exp_sub_one :
    PowerSeries.mk (fun n => bernoulliNumber n / (n ! : ℚ)) * (exp ℚ - 1) = X := by
  have h := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have e : bernoulliPowerSeries ℚ = PowerSeries.mk (fun n => bernoulliNumber n / (n ! : ℚ)) := by
    ext n
    simp [bernoulliPowerSeries, bernoulliNumber]
  rwa [e] at h

/-- The series `x / (e^x - 1)` is determined by its product with `e^x - 1`: a power series `Q`
with `Q * (e^x - 1) = x` has `n`-th coefficient `B_n / n!`. -/
theorem coeff_eq_of_mul_exp_sub_one (Q : ℚ⟦X⟧) (h : Q * (exp ℚ - 1) = X) (n : ℕ) :
    coeff n Q = bernoulliNumber n / (n ! : ℚ) := by
  have hne : (exp ℚ - 1 : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have h1 : coeff 1 (exp ℚ - 1 : ℚ⟦X⟧) = 1 := by simp [coeff_exp]
    rw [h0] at h1
    simp at h1
  have := mul_right_cancel₀ hne (h.trans mk_bernoulliNumber_mul_exp_sub_one.symm)
  rw [this, coeff_mk]

/-- `B_0 = 1`. -/
theorem bernoulliNumber_zero : bernoulliNumber 0 = 1 :=
  bernoulli_zero

/-- `B_1 = -1/2`. -/
theorem bernoulliNumber_one : bernoulliNumber 1 = -1 / 2 :=
  bernoulli_one

/-- `B_2 = 1/6`. -/
theorem bernoulliNumber_two : bernoulliNumber 2 = 1 / 6 := by
  rw [bernoulliNumber, bernoulli_two]
  norm_num

/-- `B_3 = 0`. -/
theorem bernoulliNumber_three : bernoulliNumber 3 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by norm_num)

/-- `B_4 = -1/30`. -/
theorem bernoulliNumber_four : bernoulliNumber 4 = -1 / 30 := by
  rw [bernoulliNumber, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

/-- The Bernoulli numbers of odd index greater than `1` vanish. -/
theorem bernoulliNumber_eq_zero_of_odd {n : ℕ} (h : Odd n) (hn : 1 < n) : bernoulliNumber n = 0 :=
  bernoulli_eq_zero_of_odd h hn

/-- The recurrence `∑_{k < n} C(n, k) B_k = 0` for `n ≥ 2`, and the sum is `1` for `n = 1`. -/
theorem sum_choose_mul_bernoulliNumber (n : ℕ) :
    ∑ k ∈ range n, (n.choose k : ℚ) * bernoulliNumber k = if n = 1 then 1 else 0 :=
  sum_bernoulli n

end bernoulliNumber.Sanity
