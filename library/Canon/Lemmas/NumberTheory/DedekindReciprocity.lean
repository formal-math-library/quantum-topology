/-
Reciprocity of Dedekind sums.
-/
import Canon.NumberTheory.ArithmeticFunction.DedekindSum
import Canon.Lemmas.NumberTheory.FloorSums
import Mathlib.Data.Sign.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Reciprocity of Dedekind sums

For coprime positive integers `12 s(h, k) + 12 s(k, h) = h / k + k / h + 1 / (h k) - 3`. For non-zero
coprime integers of any signs the same holds for `h ↦ s(sgn k * h, |k|)`, with `3 sgn (h k)` in
place of `3`.

## Main results

* `dedekindSum_neg`, `dedekindSum_add_intCast_mul`: oddness and periodicity in the first argument.
* `dedekindSum_eq_residues`: the sum through residues of multiples.
* `dedekindSum_reciprocity`: reciprocity for positive numbers.
* `dedekindSum_sign_reciprocity`: reciprocity for numbers of any signs.
-/

open Finset

/-- The Dedekind sum is odd in its first argument. -/
theorem dedekindSum_neg (h : ℤ) (k : ℕ) : dedekindSum (-h) k = -dedekindSum h k := by
  unfold dedekindSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hodd : ∀ x : ℚ, Int.sawtooth (-x) = -Int.sawtooth x := fun x => by
    by_cases hx : Int.fract x = 0
    · simp [Int.sawtooth, hx, Int.fract_neg_eq_zero]
    · rw [Int.sawtooth, Int.sawtooth, if_neg hx, Int.fract_neg hx,
        if_neg (by linarith [Int.fract_lt_one x])]
      ring
  rw [Int.cast_neg, neg_mul, neg_div, hodd]
  ring

/-- The Dedekind sum is periodic in its first argument. -/
theorem dedekindSum_add_intCast_mul (h m : ℤ) (k : ℕ) :
    dedekindSum (h + m * k) k = dedekindSum h k := by
  unfold dedekindSum
  refine Finset.sum_congr rfl fun r hr => ?_
  have hk : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by simp at hr; omega)
  have e : (((h + m * k : ℤ) : ℚ) * r) / k = (h * r : ℚ) / k + ((m * r : ℤ) : ℚ) := by
    push_cast
    field_simp
  rw [e]
  simp only [Int.sawtooth, Int.fract_add_intCast]

/-- The Dedekind sum through the residues of the multiples. -/
theorem dedekindSum_eq_residues {M N : ℕ} (hN : 0 < N) (hMN : M.Coprime N) :
    (dedekindSum M N : ℚ) =
      ((∑ j ∈ range N, (j : ℤ) * (M * j % N : ℕ) : ℤ) : ℚ) / N ^ 2 - ((N : ℚ) - 1) / 4 := by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsaw : ∀ a : ℕ, a % N ≠ 0 →
      Int.sawtooth ((a : ℚ) / N) = ((a % N : ℕ) : ℚ) / N - 1 / 2 := fun a ha => by
    rw [Int.sawtooth, Int.fract_div_natCast_eq_div_natCast_mod]
    exact if_neg (div_ne_zero (Nat.cast_ne_zero.2 ha) hN')
  have hterm : ∀ j ∈ Finset.Ico 1 N,
      Int.sawtooth ((j : ℚ) / N) * Int.sawtooth ((((M : ℤ) : ℚ) * j) / N) =
        ((j : ℚ) / N - 1 / 2) * (((M * j % N : ℕ) : ℚ) / N - 1 / 2) := fun j hj => by
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    have h2 : M * j % N ≠ 0 := fun h => by
      have hd := Nat.le_of_dvd hj1 (hMN.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h))
      omega
    rw [Int.cast_natCast, ← Nat.cast_mul M j, hsaw j (by rw [Nat.mod_eq_of_lt hj2]; omega),
      hsaw (M * j) h2, Nat.mod_eq_of_lt hj2]
  have hsum : ∀ F : ℕ → ℚ, ∑ j ∈ range N, F j = F 0 + ∑ j ∈ Finset.Ico 1 N, F j := fun F => by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN]
  have h0 := hsum fun j => ((j : ℚ) / N - 1 / 2) * (((M * j % N : ℕ) : ℚ) / N - 1 / 2)
  have h1 : ∑ j ∈ range N, ((M * j % N : ℕ) : ℚ) = ∑ j ∈ range N, (j : ℚ) :=
    Nat.sum_range_mul_mod hN hMN fun r => (r : ℚ)
  have h2 : 2 * ∑ j ∈ range N, (j : ℚ) = (N : ℚ) * ((N : ℚ) - 1) := by
    have := congrArg (fun x : ℤ => (x : ℚ)) (Nat.two_mul_sum_range N)
    push_cast at this
    exact this
  have h3 : ∑ j ∈ range N, ((j : ℚ) / N - 1 / 2) * (((M * j % N : ℕ) : ℚ) / N - 1 / 2) =
      (∑ j ∈ range N, (j : ℚ) * (M * j % N : ℕ)) / N ^ 2
        - (∑ j ∈ range N, (j : ℚ)) / (2 * N)
        - (∑ j ∈ range N, ((M * j % N : ℕ) : ℚ)) / (2 * N) + (N : ℚ) / 4 := by
    have hr : (N : ℚ) / 4 = ∑ _j ∈ range N, (1 / 4 : ℚ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hr, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  rw [dedekindSum, Finset.sum_congr rfl hterm]
  simp only [Nat.mul_zero, Nat.zero_mod, Nat.cast_zero, zero_div, zero_sub] at h0
  rw [h1] at h3
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  have h4 : ∑ j ∈ range N, (j : ℚ) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by linarith
  rw [h4] at h3
  have e : ∀ S : ℚ, S / N ^ 2 - (N : ℚ) * ((N : ℚ) - 1) / 2 / (2 * N)
      - (N : ℚ) * ((N : ℚ) - 1) / 2 / (2 * N) + (N : ℚ) / 4
        = S / N ^ 2 - ((N : ℚ) - 1) / 4 + 1 / 4 := fun S => by
    field_simp
    ring
  rw [e] at h3
  linarith

/-- **Dedekind reciprocity** for coprime positive numbers. -/
theorem dedekindSum_reciprocity {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) :
    12 * dedekindSum M N + 12 * dedekindSum N M =
      (M : ℚ) / N + (N : ℚ) / M + 1 / ((M : ℚ) * N) - 3 := by
  have hM' : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h := Nat.sum_range_mul_mod_reciprocity hN hMN
  rw [dedekindSum_eq_residues hN hMN, dedekindSum_eq_residues hM hMN.symm]
  generalize ∑ j ∈ range N, (j : ℤ) * (M * j % N : ℕ) = S at h ⊢
  generalize ∑ i ∈ range M, (i : ℤ) * (N * i % M : ℕ) = T at h ⊢
  have h' := congrArg (fun x : ℤ => (x : ℚ)) h
  push_cast at h'
  field_simp
  linear_combination 4 * h'

/-- Reciprocity for non-zero coprime integers of any signs. -/
theorem dedekindSum_sign_reciprocity {h k : ℤ} (hh : h ≠ 0) (hk : k ≠ 0) (hhk : IsCoprime h k) :
    12 * dedekindSum (Int.sign k * h) k.natAbs + 12 * dedekindSum (Int.sign h * k) h.natAbs =
      (h : ℚ) / k + (k : ℚ) / h + 1 / ((h : ℚ) * k) - 3 * (Int.sign (h * k) : ℚ) := by
  have hc : h.natAbs.Coprime k.natAbs := Int.isCoprime_iff_gcd_eq_one.1 hhk
  have key := dedekindSum_reciprocity (Int.natAbs_pos.2 hh) (Int.natAbs_pos.2 hk) hc
  have hcast : ∀ z : ℤ, ((z.natAbs : ℕ) : ℚ) = ((Int.sign z * z : ℤ) : ℚ) := fun z => by
    rw [Int.sign_mul_self_eq_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hflip : ∀ a b : ℤ, a ≠ 0 → Int.sign b * a = Int.sign (a * b) * (a.natAbs : ℤ) := fun a b _ => by
    rw [Int.sign_mul, mul_comm (Int.sign a) _, mul_assoc, Int.sign_mul_natAbs]
  rw [hflip h k hh, hflip k h hk, mul_comm k h]
  rw [hcast h, hcast k] at key
  rcases lt_or_gt_of_ne (mul_ne_zero hh hk) with hs | hs
  · rw [Int.sign_eq_neg_one_of_neg hs, neg_one_mul, neg_one_mul, dedekindSum_neg, dedekindSum_neg]
    rcases lt_or_gt_of_ne hh with hh' | hh'
    · have hk' : 0 < k := pos_of_mul_neg_left (by rwa [mul_comm] at hs) hh'.le
      rw [Int.sign_eq_neg_one_of_neg hh', Int.sign_eq_one_of_pos hk'] at key
      push_cast at key ⊢
      linear_combination (-1 : ℚ) * key
    · have hk' : k < 0 := by
        rcases lt_or_gt_of_ne hk with h1 | h1
        · exact h1
        · exact absurd (mul_pos hh' h1) (not_lt.2 hs.le)
      rw [Int.sign_eq_one_of_pos hh', Int.sign_eq_neg_one_of_neg hk'] at key
      push_cast at key ⊢
      linear_combination (-1 : ℚ) * key
  · rw [Int.sign_eq_one_of_pos hs, one_mul, one_mul]
    rcases lt_or_gt_of_ne hh with hh' | hh'
    · have hk' : k < 0 := by
        rcases lt_or_gt_of_ne hk with h1 | h1
        · exact h1
        · exact absurd (mul_neg_of_neg_of_pos hh' h1) (not_lt.2 hs.le)
      rw [Int.sign_eq_neg_one_of_neg hh', Int.sign_eq_neg_one_of_neg hk'] at key
      push_cast at key ⊢
      linear_combination key
    · have hk' : 0 < k := pos_of_mul_pos_right hs hh'.le
      rw [Int.sign_eq_one_of_pos hh', Int.sign_eq_one_of_pos hk'] at key
      push_cast at key ⊢
      linear_combination key
