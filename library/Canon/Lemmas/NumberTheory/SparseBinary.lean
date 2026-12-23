/-
A real number of irrationality measure three.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith

/-!
# A real number of irrationality measure three

The number `∑ 2 ^ (-3 ^ n)` has approximations of order three and none of a higher order. So it
is irrational of finite irrationality measure, but the exponent `2`, or every exponent greater
than `2`, would not do for it.
-/

namespace FurtherNotions

open Filter Finset

/-- The number `∑ 2 ^ (-3 ^ n)`, whose binary digits are `1` at the places `3 ^ n`. -/
noncomputable def sparseBinary : ℝ := ∑' n : ℕ, (1 / 2 : ℝ) ^ 3 ^ n

namespace sparseBinary

/-- The numerators of the sums of the first terms, over the denominator `2 ^ 3 ^ k`. -/
def num (k : ℕ) : ℕ := ∑ n ∈ range (k + 1), 2 ^ (3 ^ k - 3 ^ n)

/-- The series converges. -/
theorem summable : Summable fun n : ℕ => (1 / 2 : ℝ) ^ 3 ^ n :=
  Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.lt_pow_self (by norm_num)).le) summable_geometric_two

/-- The sum of the terms up to `k` is the fraction with numerator `num k`. -/
theorem num_div (k : ℕ) :
    (num k : ℝ) / (2 ^ 3 ^ k : ℕ) = ∑ n ∈ range (k + 1), (1 / 2 : ℝ) ^ 3 ^ n := by
  rw [num, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun n hn => ?_
  have h : 3 ^ n ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hn))
  push_cast
  rw [one_div, inv_pow, div_eq_iff (by positivity), eq_comm, inv_mul_eq_iff_eq_mul₀ (by positivity),
    ← pow_add, Nat.add_sub_cancel' h]

/-- The error of the `k`-th approximation is the sum of the other terms. -/
theorem sub_num_div (k : ℕ) :
    sparseBinary - (num k : ℝ) / (2 ^ 3 ^ k : ℕ) = ∑' i : ℕ, (1 / 2 : ℝ) ^ 3 ^ (i + (k + 1)) := by
  rw [num_div, sparseBinary, ← summable.sum_add_tsum_nat_add (k + 1), add_sub_cancel_left]

/-- The terms after the `k`-th decrease at least as fast as a geometric sequence. -/
theorem term_le (k i : ℕ) :
    (1 / 2 : ℝ) ^ 3 ^ (i + (k + 1)) ≤ (1 / 2) ^ 3 ^ (k + 1) * (1 / 2) ^ i := by
  rw [← pow_add]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  rw [add_comm i, pow_add 3 (k + 1) i]
  have h1 : i + 1 ≤ 3 ^ i := Nat.lt_pow_self (by norm_num)
  have h2 : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ (k + 1) = a at h2 ⊢
  generalize 3 ^ i = b at h1 ⊢
  nlinarith

/-- Each denominator is the third power of the one before. -/
theorem cube_denominator (k : ℕ) :
    (1 / 2 : ℝ) ^ 3 ^ (k + 1) = 1 / ((2 ^ 3 ^ k : ℕ) : ℝ) ^ 3 := by
  rw [pow_succ 3 k, pow_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, one_div, inv_pow, inv_pow]

/-- The error of an approximation is at most twice the inverse third power of its denominator. -/
theorem sub_num_div_le (k : ℕ) :
    sparseBinary - (num k : ℝ) / (2 ^ 3 ^ k : ℕ) ≤ 2 / ((2 ^ 3 ^ k : ℕ) : ℝ) ^ 3 := by
  rw [sub_num_div]
  have h₁ := (summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ 3 ^ n) (k + 1)).2 summable
  have h₂ : Summable fun i : ℕ => (1 / 2 : ℝ) ^ 3 ^ (k + 1) * (1 / 2) ^ i :=
    summable_geometric_two.mul_left _
  refine (h₁.tsum_le_tsum (term_le k) h₂).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_two, cube_denominator, one_div_mul_eq_div]

/-- The error of an approximation is at least the inverse third power of its denominator. -/
theorem le_sub_num_div (k : ℕ) :
    1 / ((2 ^ 3 ^ k : ℕ) : ℝ) ^ 3 ≤ sparseBinary - (num k : ℝ) / (2 ^ 3 ^ k : ℕ) := by
  rw [sub_num_div]
  refine le_trans (le_of_eq ?_) (((summable_nat_add_iff (k + 1)).2 summable).le_tsum 0
    fun i _ => by positivity)
  rw [zero_add, cube_denominator]

/-- The numerators are odd, so the fractions are reduced. -/
theorem odd_num (k : ℕ) : Odd (num k) := by
  rw [num, sum_range_succ, Nat.sub_self, pow_zero]
  refine Even.add_one (even_sum _ fun n hn => ?_)
  have h : 3 ^ n < 3 ^ k := Nat.pow_lt_pow_right (by norm_num) (mem_range.1 hn)
  exact (Nat.even_pow.2 ⟨even_two, by omega⟩)

/-- The number has approximations of order three. -/
theorem liouvilleWith : LiouvilleWith 3 sparseBinary := by
  refine ⟨3, frequently_atTop.2 fun N => ⟨2 ^ 3 ^ N, ?_, (num N : ℤ), ?_, ?_⟩⟩
  · exact ((Nat.lt_pow_self (by norm_num : 1 < 3)).trans (Nat.lt_pow_self (by norm_num))).le
  · have h := le_sub_num_div N
    have h0 : (0 : ℝ) < 1 / ((2 ^ 3 ^ N : ℕ) : ℝ) ^ 3 := by positivity
    rw [Int.cast_natCast]
    intro he
    rw [← he, sub_self] at h
    linarith
  · have h := le_sub_num_div N
    have h0 : (0 : ℝ) < 1 / ((2 ^ 3 ^ N : ℕ) : ℝ) ^ 3 := by positivity
    rw [Int.cast_natCast, abs_of_nonneg (h0.le.trans h)]
    refine (sub_num_div_le N).trans_lt ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : (0 : ℝ) < ((2 ^ 3 ^ N : ℕ) : ℝ) ^ 3 := by positivity
    gcongr
    norm_num

/-- No approximation is better than of order three. -/
theorem le_abs_sub (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    1 / 16 * (q : ℝ) ^ (-3 : ℝ) ≤ |sparseBinary - p / q| := by
  classical
  -- the first denominator `Q = 2 ^ 3 ^ k` with `4 q ≤ Q ^ 2`
  have hex : ∃ k : ℕ, 4 * q ≤ (2 ^ 3 ^ k) ^ 2 := by
    refine ⟨q, ?_⟩
    have h1 : q + 1 ≤ 2 ^ 3 ^ q :=
      (Nat.lt_pow_self (by norm_num : 1 < 3)).trans (Nat.lt_pow_self (by norm_num))
    nlinarith
  obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, 4 * q ≤ (2 ^ 3 ^ k) ^ 2 ∧
      ∀ j < k, (2 ^ 3 ^ j) ^ 2 < 4 * q :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_le.1 (Nat.find_min hex hj)⟩
  have hle : 2 ^ 3 ^ k ≤ 8 * q ^ 2 := by
    cases k with
    | zero =>
      rw [pow_zero, pow_one]
      nlinarith
    | succ j =>
      have h1 := hmin j (Nat.lt_succ_self j)
      rw [pow_succ 3 j, pow_mul]
      generalize 2 ^ 3 ^ j = Q at h1 ⊢
      by_contra hlt
      rw [not_le] at hlt
      have h2 : (Q ^ 2) ^ 3 < (4 * q) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
      have h3 : (8 * q ^ 2) ^ 2 < (Q ^ 3) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      have h4 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right hq (by norm_num)
      nlinarith
  have hup := sub_num_div_le k
  have hlow := le_sub_num_div k
  have hodd := odd_num k
  have hcop : Nat.Coprime (num k) (2 ^ 3 ^ k) := (Nat.coprime_two_right.2 hodd).pow_right _
  generalize num k = P at hup hlow hcop
  generalize hQ : 2 ^ 3 ^ k = Q at hk hle hup hlow hcop
  have hQ0 : 0 < Q := hQ ▸ by positivity
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [Real.rpow_neg hq'.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases eq_or_ne (p * Q) (P * q) with he | hne
  · -- the fraction is the approximation itself
    have hdvd : Q ∣ q := by
      have : (Q : ℤ) ∣ P * q := ⟨p, by rw [← he, mul_comm]⟩
      exact hcop.symm.dvd_of_dvd_mul_left (by exact_mod_cast this)
    have hQq : (Q : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hdvd
    have hfrac : (p : ℝ) / q = P / Q := by
      rw [div_eq_div_iff hq'.ne' hQ'.ne']
      exact_mod_cast he
    rw [hfrac]
    refine le_trans ?_ (hlow.trans (le_abs_self _))
    rw [one_div_mul_eq_div, ← one_div, div_div]
    gcongr
    nlinarith [pow_le_pow_left₀ hQ'.le hQq 3, pow_pos hq' 3]
  · -- two different fractions are apart
    have h1 : 1 / (q * Q : ℝ) ≤ |(P : ℝ) / Q - p / q| := by
      rw [div_sub_div _ _ hQ'.ne' hq'.ne', abs_div, abs_of_pos (mul_pos hQ' hq'), mul_comm (q : ℝ)]
      gcongr
      have : (1 : ℤ) ≤ |P * q - Q * p| :=
        Int.one_le_abs (sub_ne_zero.2 fun h => hne (by rw [mul_comm, ← h]))
      exact_mod_cast this
    have h2 : |(P : ℝ) / Q - p / q| ≤ |sparseBinary - p / q| + (sparseBinary - P / Q) := by
      have h3 := abs_sub_le ((P : ℝ) / Q) sparseBinary (p / q)
      rw [abs_sub_comm ((P : ℝ) / Q) sparseBinary,
        abs_of_nonneg ((by positivity : (0 : ℝ) ≤ 1 / (Q : ℝ) ^ 3).trans hlow)] at h3
      linarith
    have h3 : 2 / (Q : ℝ) ^ 3 ≤ 1 / (2 * (q * Q)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 4 * (q : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast hk
      nlinarith
    have h4 : 1 / 16 * ((q : ℝ) ^ 3)⁻¹ ≤ 1 / (2 * (q * Q)) := by
      have : (Q : ℝ) ≤ 8 * (q : ℝ) ^ 2 := by exact_mod_cast hle
      rw [one_div_mul_eq_div, ← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h5 : 1 / (q * Q : ℝ) = 2 * (1 / (2 * (q * Q))) := by
      field_simp
    linarith

/-- A lower bound for the distances to all fractions has at least the exponent three. -/
theorem three_le {C μ : ℝ} (hC : 0 < C)
    (h : ∀ (p : ℤ) (q : ℕ), 1 ≤ q → C * (q : ℝ) ^ (-μ) ≤ |sparseBinary - p / q|) : 3 ≤ μ := by
  by_contra! hμ
  obtain ⟨ν, h1, h2⟩ := exists_between hμ
  have ht := (tendsto_rpow_neg_atTop (sub_pos.2 h1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, ⟨m, -, hlt⟩, hn, hn1⟩ := ((liouvilleWith.frequently_lt_rpow_neg h2).and_eventually
    ((ht.eventually_lt_const hC).and (eventually_ge_atTop 1))).exists
  refine ((h m n hn1).trans_lt hlt).not_ge ?_
  rw [show -ν = -(ν - μ) + -μ by ring, Real.rpow_add (by exact_mod_cast hn1)]
  exact mul_le_mul_of_nonneg_right hn.le (by positivity)

/-- The number is irrational. -/
theorem irrational : Irrational sparseBinary := by
  rintro ⟨r, hr⟩
  have h := le_abs_sub r.num r.den r.pos
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  rw [← hr, ← Rat.cast_def, sub_self, abs_zero] at h
  have := Real.rpow_pos_of_pos hd (-3)
  linarith

end sparseBinary

end FurtherNotions
