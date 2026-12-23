/-
Dedekind sums at inverse residues.
-/
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

/-!
# Dedekind sums at inverse residues

The Dedekind sum `s(h, k)` depends on `h` only through its residue modulo `k`, and it takes the
same value at two residues that are inverse to each other: multiplication by one of them permutes
the residues and exchanges the two sawtooth factors.

## Main results

* `dedekindSum_congr`: the sum depends on the residue of the first argument.
* `dedekindSum_eq_of_mul_modEq_one`: equal values at inverse residues.
* `dedekindSum_eq_neg_of_mul_modEq_neg_one`: opposite values at residues with product `-1`.
-/

open Finset

/-- The Dedekind sum depends only on the residue of its first argument. -/
theorem dedekindSum_congr {h h' : ℤ} {k : ℕ} (hh : h ≡ h' [ZMOD k]) :
    dedekindSum h k = dedekindSum h' k := by
  obtain ⟨m, hm⟩ := hh.dvd
  rw [show h' = h + m * k by linear_combination hm, dedekindSum_add_intCast_mul]

/-- The sawtooth of a fraction depends on the numerator modulo the denominator. -/
theorem Int.sawtooth_intCast_div_eq_of_modEq {a b : ℤ} {k : ℕ} (hk : k ≠ 0)
    (hab : a ≡ b [ZMOD k]) :
    Int.sawtooth ((a : ℚ) / k) = Int.sawtooth ((b : ℚ) / k) := by
  obtain ⟨m, hm⟩ := hab.dvd
  have e : (b : ℚ) / k = (a : ℚ) / k + (m : ℤ) := by
    rw [show b = a + m * k by linear_combination hm]
    push_cast
    field_simp
  simp only [e, Int.sawtooth, Int.fract_add_intCast]

/-- The Dedekind sum over all residues. -/
theorem dedekindSum_eq_sum_range_residues (h : ℤ) (k : ℕ) :
    dedekindSum h k = ∑ r ∈ range k,
      Int.sawtooth (((r : ℤ) : ℚ) / k) * Int.sawtooth (((h * r : ℤ) : ℚ) / k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [dedekindSum]
  rw [dedekindSum, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hk]
  simp [Int.sawtooth]

/-- **The Dedekind sum has one value at inverse residues.** -/
theorem dedekindSum_eq_of_mul_modEq_one {h h' : ℤ} {k : ℕ} (hh : h * h' ≡ 1 [ZMOD k]) :
    dedekindSum h k = dedekindSum h' k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [dedekindSum]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = h' % k :=
    ⟨(h' % k).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
  have hMh : (M : ℤ) ≡ h' [ZMOD k] := by rw [hM]; exact Int.mod_modEq _ _
  have hcop : M.Coprime k := by
    obtain ⟨m, hm⟩ := ((hMh.mul_left h).trans hh).dvd
    refine Nat.isCoprime_iff_coprime.1 ⟨h, m, ?_⟩
    linear_combination -hm
  rw [dedekindSum_eq_sum_range_residues h, dedekindSum_eq_sum_range_residues h',
    ← Nat.sum_range_mul_mod hk hcop fun r =>
      Int.sawtooth (((r : ℤ) : ℚ) / k) * Int.sawtooth (((h * r : ℤ) : ℚ) / k)]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  have e₀ : ((M * j % k : ℕ) : ℤ) ≡ h' * j [ZMOD k] := by
    push_cast
    exact (Int.mod_modEq _ _).trans (hMh.mul_right _)
  refine congrArg₂ (· * ·) (Int.sawtooth_intCast_div_eq_of_modEq hk.ne' ?_)
    (Int.sawtooth_intCast_div_eq_of_modEq hk.ne' e₀)
  calc h * ((M * j % k : ℕ) : ℤ) ≡ h * (h' * j) [ZMOD k] := e₀.mul_left _
    _ = h * h' * j := (mul_assoc _ _ _).symm
    _ ≡ 1 * j [ZMOD k] := hh.mul_right _
    _ = (j : ℤ) := one_mul _

/-- The Dedekind sum takes opposite values at residues with product `-1`. -/
theorem dedekindSum_eq_neg_of_mul_modEq_neg_one {h h' : ℤ} {k : ℕ}
    (hh : h * h' ≡ -1 [ZMOD k]) : dedekindSum h k = -dedekindSum h' k := by
  rw [← dedekindSum_neg]
  refine dedekindSum_eq_of_mul_modEq_one ?_
  simpa using hh.neg
