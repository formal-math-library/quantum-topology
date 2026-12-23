import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Canon.NumberTheory.ArithmeticFunction.DedekindSum
import Mathlib.Tactic.LinearCombination

namespace DedekindSumSanity

/-- The sawtooth vanishes at every integer: Apostol's convention `((n)) = 0`, not `∓1/2`. -/
theorem sawtooth_intCast {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorRing α] (n : ℤ) : Int.sawtooth (n : α) = 0 := by
  simp [Int.sawtooth, Int.fract_intCast]

/-- A textbook value: `((1/3)) = 1/3 - 0 - 1/2 = -1/6`. -/
theorem sawtooth_one_third : Int.sawtooth (1 / 3 : ℚ) = -1 / 6 := by
  norm_num [Int.sawtooth]

/-- The sawtooth is an odd function: `((-x)) = -((x))`. -/
theorem sawtooth_neg {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorRing α] (x : α) : Int.sawtooth (-x) = -Int.sawtooth x := by
  by_cases hx : Int.fract x = 0
  · simp [Int.sawtooth, hx, Int.fract_neg_eq_zero]
  · have hx' : Int.fract (-x) ≠ 0 := fun h => hx (Int.fract_neg_eq_zero.mp h)
    rw [Int.sawtooth, Int.sawtooth, if_neg hx, if_neg hx', Int.fract_neg hx]
    ring

/-- A textbook value: `s(3, 7) = -1/14`. -/
theorem dedekindSum_three_seven : dedekindSum 3 7 = -1 / 14 := by
  norm_num [dedekindSum, Int.sawtooth, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

/-- Degenerate case `k = 1`: the only residue is `r = 0`, whose term vanishes, so `s(h, 1) = 0`. -/
theorem dedekindSum_one_right (h : ℤ) : dedekindSum h 1 = 0 := by
  simp [dedekindSum]

/-- Degenerate case `k ∣ h`: every second factor is `((integer)) = 0`, so `s(h, k) = 0`. -/
theorem dedekindSum_of_dvd (h : ℤ) (k : ℕ) (hd : (k : ℤ) ∣ h) : dedekindSum h k = 0 := by
  obtain ⟨m, rfl⟩ := hd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [dedekindSum]
  · have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    refine Finset.sum_eq_zero fun r _ => ?_
    have hi : (((k * m : ℤ) : ℚ) * r) / k = ((m * r : ℤ) : ℚ) := by
      push_cast
      field_simp
    rw [hi, sawtooth_intCast, mul_zero]

/-- The Dedekind sum is odd in `h`: `s(-h, k) = -s(h, k)`, so negative `h` is read with its sign. -/
theorem dedekindSum_neg_left (h : ℤ) (k : ℕ) : dedekindSum (-h) k = -dedekindSum h k := by
  unfold dedekindSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Int.cast_neg, neg_mul, neg_div, sawtooth_neg, mul_neg]

/-- Apostol's form: the sum over the full residue system `0 ≤ r < k` gives the same value. -/
theorem dedekindSum_eq_sum_range (h : ℤ) (k : ℕ) :
    dedekindSum h k =
      ∑ r ∈ Finset.range k, Int.sawtooth ((r : ℚ) / k) * Int.sawtooth ((h * r : ℚ) / k) := by
  have h0 : Int.sawtooth (0 : ℚ) = 0 := by simpa using sawtooth_intCast (α := ℚ) 0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [dedekindSum]
  · rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk]
    simp [dedekindSum, h0]

/-- For `h = 1` the first factor `((r/k)) = r/k - 1/2` on `1 ≤ r ≤ k - 1`, so
`s(1, k) = ∑_{r ∈ Ico 1 k} (r/k - 1/2)²`. -/
theorem dedekindSum_one_eq_sum_sq (k : ℕ) :
    dedekindSum 1 k = ∑ r ∈ Finset.Ico 1 k, ((r : ℚ) / k - 1 / 2) ^ 2 := by
  unfold dedekindSum
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hr
  have hk : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
  have hf : Int.fract ((r : ℚ) / k) = (r : ℚ) / k := by
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, ?_, 0, by simp⟩
    rw [div_lt_one hk]
    exact_mod_cast h2
  have hne : (r : ℚ) / k ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hk.ne'
  simp only [Int.cast_one, one_mul, Int.sawtooth, hf, hne, if_false]
  ring

/-- Textbook values off the symmetric point: `((3/4)) = 1/4`, `((1/4)) = -1/4`. -/
theorem sawtooth_quarters :
    Int.sawtooth (3 / 4 : ℚ) = 1 / 4 ∧ Int.sawtooth (1 / 4 : ℚ) = -1 / 4 := by
  norm_num [Int.sawtooth]

/-- The sawtooth has period `1`. -/
theorem sawtooth_add_intCast {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorRing α] (x : α) (n : ℤ) : Int.sawtooth (x + n) = Int.sawtooth x := by
  simp [Int.sawtooth, Int.fract_add_intCast]

/-- Small values: `s(1, 3) = 1/18`, `s(1, 5) = 1/5`, and `s(2, 5) = 0`, as `2² ≡ -1 mod 5`. -/
theorem dedekindSum_small_values :
    dedekindSum 1 3 = 1 / 18 ∧ dedekindSum 1 5 = 1 / 5 ∧ dedekindSum 2 5 = 0 := by
  norm_num [dedekindSum, Int.sawtooth, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

/-- The value depends on `h` only through its residue modulo `k`. -/
theorem dedekindSum_add_mul (h m : ℤ) (k : ℕ) :
    dedekindSum (h + m * k) k = dedekindSum h k := by
  unfold dedekindSum
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  refine Finset.sum_congr rfl fun r _ => ?_
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hi : (((h + m * k : ℤ) : ℚ) * r) / k = (h * r : ℚ) / k + ((m * r : ℤ) : ℚ) := by
    push_cast
    field_simp
  rw [hi, sawtooth_add_intCast]

/-- Dedekind reciprocity `s(h, k) + s(k, h) = -1/4 + (h/k + k/h + 1/(hk))/12` at `(3, 5)` and at
`(3, 7)`. -/
theorem dedekindSum_reciprocity_small :
    dedekindSum 3 5 + dedekindSum 5 3 = -1 / 4 + (3 / 5 + 5 / 3 + 1 / (3 * 5)) / 12 ∧
      dedekindSum 3 7 + dedekindSum 7 3 = -1 / 4 + (3 / 7 + 7 / 3 + 1 / (3 * 7)) / 12 := by
  norm_num [dedekindSum, Int.sawtooth, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

/-- **Dedekind reciprocity** for coprime positive `h`, `k`. With the period `k` in `h` it determines
the sums. -/
theorem dedekindSum_reciprocity_coprime {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (hhk : h.Coprime k) :
    dedekindSum h k + dedekindSum k h =
      -1 / 4 + ((h : ℚ) / k + (k : ℚ) / h + 1 / ((h : ℚ) * k)) / 12 := by
  linear_combination dedekindSum_reciprocity hh hk hhk / 12

/-- The closed formula `12 k s(1, k) = (k - 1)(k - 2)` of Dedekind. -/
theorem dedekindSum_one (k : ℕ) (hk : 0 < k) :
    12 * (k : ℚ) * dedekindSum 1 k = ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have sum_sq : ∀ n : ℕ, ∑ r ∈ Finset.range n, ((r : ℚ) / k - 1 / 2) ^ 2 =
      ((n : ℚ) - 1) * n * (2 * n - 1) / (6 * k ^ 2) - (n - 1) * n / (2 * k) + n / 4 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have h := sum_sq k
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk, zero_add,
    ← dedekindSum_one_eq_sum_sq] at h
  rw [Nat.cast_zero, zero_div] at h
  field_simp at h ⊢
  linear_combination h / 8

end DedekindSumSanity

