import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sums of partial products with one dominant block of constant sign

Let `g 0, g 1, …` be real numbers and `P k = g 0 ⋯ g (k - 1)` their partial products.  Suppose the
indices below `N` fall into three blocks: a first block on which `|g i| ≤ 1/2`, a middle block on
which `g i ≥ 0`, and a last block on which `|g i| ≤ 1/2`; and suppose that in the middle block the
factors are first `≤ 1`, then `≥ 1` up to the index `k₂`, then `≤ 1` again.  Then the partial
products of the middle block have one sign, `P k₂` is the largest of all partial products in
absolute value unless all are at most `1`, and the sum of the `P k`, `k < N`, satisfies
`|P k₂| - 2 ≤ |∑ P k| ≤ N max (1, |P k₂|)`.
-/

open Finset

namespace VolumeConjecture

variable (g : ℕ → ℝ)

/-- A partial product splits at an earlier index. -/
theorem prod_range_eq_mul_Ico {m k : ℕ} (h : m ≤ k) :
    ∏ i ∈ range k, g i = (∏ i ∈ range m, g i) * ∏ i ∈ Ico m k, g i :=
  (prod_range_mul_prod_Ico g h).symm

/-- A product of numbers of absolute value at most `1` has absolute value at most `1`. -/
theorem abs_prod_le_one {s : Finset ℕ} (h : ∀ i ∈ s, |g i| ≤ 1) : |∏ i ∈ s, g i| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one (fun i _ => abs_nonneg _) h

/-- A product over `Ico m k` of numbers of absolute value at most `1/2` has absolute value at
most `(1/2) ^ (k - m)`. -/
theorem abs_prod_Ico_le_half_pow {m k : ℕ} (h : ∀ i ∈ Ico m k, |g i| ≤ 1 / 2) :
    |∏ i ∈ Ico m k, g i| ≤ (1 / 2 : ℝ) ^ (k - m) := by
  rw [abs_prod]
  calc ∏ i ∈ Ico m k, |g i| ≤ ∏ _i ∈ Ico m k, (1 / 2 : ℝ) :=
        prod_le_prod (fun i _ => abs_nonneg _) h
    _ = (1 / 2 : ℝ) ^ (k - m) := by rw [prod_const, Nat.card_Ico]

/-- The bounds `|P k₂| - 2 ≤ |∑_{k < N} P k| ≤ N max (1, |P k₂|)` for the partial products
`P k = g 0 ⋯ g (k - 1)`, when `|g i| ≤ 1/2` for `i < m₁` and for `m₂ ≤ i`, `g i ≥ 0` for
`m₁ ≤ i < m₂`, and there `g i ≤ 1` for `i < k₁`, `g i ≥ 1` for `k₁ ≤ i < k₂` and `g i ≤ 1` for
`k₂ ≤ i`. -/
theorem abs_sum_prod_bounds (N m₁ k₁ k₂ m₂ : ℕ) (h12 : m₁ ≤ k₁) (h23 : k₁ ≤ k₂) (h34 : k₂ < m₂)
    (h4N : m₂ < N) (hI : ∀ i, i < m₁ → |g i| ≤ 1 / 2)
    (hII : ∀ i, m₁ ≤ i → i < m₂ → 0 ≤ g i)
    (hle₁ : ∀ i, m₁ ≤ i → i < k₁ → g i ≤ 1)
    (hge : ∀ i, k₁ ≤ i → i < k₂ → 1 ≤ g i)
    (hle₂ : ∀ i, k₂ ≤ i → i < m₂ → g i ≤ 1)
    (hIII : ∀ i, m₂ ≤ i → i + 1 < N → |g i| ≤ 1 / 2) :
    |∏ i ∈ range k₂, g i| - 2 ≤ |∑ k ∈ range N, ∏ i ∈ range k, g i| ∧
      |∑ k ∈ range N, ∏ i ∈ range k, g i| ≤ N * max 1 |∏ i ∈ range k₂, g i| := by
  -- every factor below `k₁` and every factor from `k₂` on has absolute value at most `1`
  have hlow : ∀ i, i < k₁ → |g i| ≤ 1 := by
    intro i hi
    rcases lt_or_ge i m₁ with h | h
    · exact (hI i h).trans (by norm_num)
    · rw [abs_of_nonneg (hII i h (by omega))]
      exact hle₁ i h hi
  have hhigh : ∀ i, k₂ ≤ i → i + 1 < N → |g i| ≤ 1 := by
    intro i hi hiN
    rcases lt_or_ge i m₂ with h | h
    · rw [abs_of_nonneg (hII i (by omega) h)]
      exact hle₂ i hi h
    · exact (hIII i h hiN).trans (by norm_num)
  -- every partial product is at most `max 1 |P k₂|`
  have hmax : ∀ k, k < N → |∏ i ∈ range k, g i| ≤ max 1 |∏ i ∈ range k₂, g i| := by
    intro k hk
    rcases le_or_gt k k₁ with h | h
    · exact le_max_of_le_left (abs_prod_le_one g fun i hi => hlow i (by
        have := mem_range.1 hi
        omega))
    · rcases le_or_gt k k₂ with h' | h'
      · refine le_max_of_le_right ?_
        rw [prod_range_eq_mul_Ico g h', abs_mul]
        have h1 : 1 ≤ ∏ i ∈ Ico k k₂, g i := by
          calc (1 : ℝ) = ∏ _i ∈ Ico k k₂, (1 : ℝ) := by rw [prod_const_one]
            _ ≤ ∏ i ∈ Ico k k₂, g i :=
              prod_le_prod (fun _ _ => zero_le_one) fun i hi => by
                obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
                exact hge i (by omega) hi2
        rw [abs_of_nonneg (zero_le_one.trans h1)]
        exact le_mul_of_one_le_right (abs_nonneg _) h1
      · refine le_max_of_le_right ?_
        rw [prod_range_eq_mul_Ico g h'.le, abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) (abs_prod_le_one g fun i hi => ?_)
        obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
        exact hhigh i hi1 (by omega)
  refine ⟨?_, ?_⟩
  · -- the lower bound
    have hsplit : ∑ k ∈ range N, ∏ i ∈ range k, g i =
        ∑ k ∈ range m₁, ∏ i ∈ range k, g i + ∑ k ∈ Ico m₁ (m₂ + 1), ∏ i ∈ range k, g i +
          ∑ k ∈ Ico (m₂ + 1) N, ∏ i ∈ range k, g i := by
      rw [sum_range_add_sum_Ico _ (by omega : m₁ ≤ m₂ + 1),
        sum_range_add_sum_Ico _ (by omega : m₂ + 1 ≤ N)]
    -- the first block
    have hA : |∑ k ∈ range m₁, ∏ i ∈ range k, g i| ≤ 2 := by
      calc |∑ k ∈ range m₁, ∏ i ∈ range k, g i| ≤ ∑ k ∈ range m₁, |∏ i ∈ range k, g i| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range m₁, (1 / 2 : ℝ) ^ k := by
            refine sum_le_sum fun k hk => ?_
            have hk' := mem_range.1 hk
            have h := abs_prod_Ico_le_half_pow g (m := 0) (k := k) fun i hi =>
              hI i (by
                have := (mem_Ico.1 hi).2
                omega)
            rwa [Nat.sub_zero, ← range_eq_Ico] at h
        _ ≤ 2 := sum_geometric_two_le m₁
    -- the middle block: all partial products are nonnegative multiples of `P m₁`
    have hB : ∀ k ∈ Ico m₁ (m₂ + 1), ∏ i ∈ range k, g i =
        (∏ i ∈ range m₁, g i) * ∏ i ∈ Ico m₁ k, g i := fun k hk =>
      prod_range_eq_mul_Ico g (mem_Ico.1 hk).1
    have hBnn : ∀ k ∈ Ico m₁ (m₂ + 1), 0 ≤ ∏ i ∈ Ico m₁ k, g i := fun k hk =>
      prod_nonneg fun i hi => hII i (mem_Ico.1 hi).1 (by
        have := (mem_Ico.1 hi).2
        have := (mem_Ico.1 hk).2
        omega)
    have hBabs : |∑ k ∈ Ico m₁ (m₂ + 1), ∏ i ∈ range k, g i| =
        ∑ k ∈ Ico m₁ (m₂ + 1), |∏ i ∈ range k, g i| := by
      rw [sum_congr rfl hB, ← mul_sum, abs_mul, abs_of_nonneg (sum_nonneg hBnn), mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [hB k hk, abs_mul, abs_of_nonneg (hBnn k hk)]
    have hBge : |∏ i ∈ range k₂, g i| + |∏ i ∈ range m₂, g i| ≤
        ∑ k ∈ Ico m₁ (m₂ + 1), |∏ i ∈ range k, g i| := by
      have hsub : ({k₂, m₂} : Finset ℕ) ⊆ Ico m₁ (m₂ + 1) := by
        intro k hk
        rw [mem_insert, mem_singleton] at hk
        rw [mem_Ico]
        omega
      calc |∏ i ∈ range k₂, g i| + |∏ i ∈ range m₂, g i| =
            ∑ k ∈ ({k₂, m₂} : Finset ℕ), |∏ i ∈ range k, g i| := by
              rw [sum_pair (by omega : k₂ ≠ m₂)]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    -- the last block
    have hC : |∑ k ∈ Ico (m₂ + 1) N, ∏ i ∈ range k, g i| ≤ |∏ i ∈ range m₂, g i| := by
      calc |∑ k ∈ Ico (m₂ + 1) N, ∏ i ∈ range k, g i| ≤
            ∑ k ∈ Ico (m₂ + 1) N, |∏ i ∈ range k, g i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Ico (m₂ + 1) N, |∏ i ∈ range m₂, g i| * (1 / 2 : ℝ) ^ (k - m₂) := by
            refine sum_le_sum fun k hk => ?_
            obtain ⟨hk1, hk2⟩ := mem_Ico.1 hk
            rw [prod_range_eq_mul_Ico g (by omega : m₂ ≤ k), abs_mul]
            refine mul_le_mul_of_nonneg_left (abs_prod_Ico_le_half_pow g fun i hi => ?_)
              (abs_nonneg _)
            obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
            exact hIII i hi1 (by omega)
        _ = |∏ i ∈ range m₂, g i| * ∑ j ∈ range (N - (m₂ + 1)), (1 / 2 : ℝ) ^ (j + 1) := by
            rw [← mul_sum, sum_Ico_eq_sum_range]
            congr 1
            refine sum_congr rfl fun j _ => ?_
            congr 1
            omega
        _ ≤ |∏ i ∈ range m₂, g i| * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h2 := sum_geometric_two_le (N - (m₂ + 1))
            have e : ∑ j ∈ range (N - (m₂ + 1)), (1 / 2 : ℝ) ^ (j + 1) =
                1 / 2 * ∑ j ∈ range (N - (m₂ + 1)), (1 / 2 : ℝ) ^ j := by
              rw [mul_sum]
              exact sum_congr rfl fun j _ => by rw [pow_succ, mul_comm]
            rw [e]
            linarith
        _ = _ := mul_one _
    rw [hsplit]
    have h1 := abs_sub_abs_le_abs_sub
      (∑ k ∈ Ico m₁ (m₂ + 1), ∏ i ∈ range k, g i)
      (-(∑ k ∈ range m₁, ∏ i ∈ range k, g i + ∑ k ∈ Ico (m₂ + 1) N, ∏ i ∈ range k, g i))
    have h2 := abs_add_le (∑ k ∈ range m₁, ∏ i ∈ range k, g i)
      (∑ k ∈ Ico (m₂ + 1) N, ∏ i ∈ range k, g i)
    rw [abs_neg] at h1
    have e : ∑ k ∈ Ico m₁ (m₂ + 1), ∏ i ∈ range k, g i -
        -(∑ k ∈ range m₁, ∏ i ∈ range k, g i + ∑ k ∈ Ico (m₂ + 1) N, ∏ i ∈ range k, g i) =
        ∑ k ∈ range m₁, ∏ i ∈ range k, g i + ∑ k ∈ Ico m₁ (m₂ + 1), ∏ i ∈ range k, g i +
          ∑ k ∈ Ico (m₂ + 1) N, ∏ i ∈ range k, g i := by ring
    rw [e] at h1
    linarith
  · -- the upper bound
    calc |∑ k ∈ range N, ∏ i ∈ range k, g i| ≤ ∑ k ∈ range N, |∏ i ∈ range k, g i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range N, max 1 |∏ i ∈ range k₂, g i| :=
          sum_le_sum fun k hk => hmax k (mem_range.1 hk)
      _ = N * max 1 |∏ i ∈ range k₂, g i| := by rw [sum_const, card_range, nsmul_eq_mul]

end VolumeConjecture
