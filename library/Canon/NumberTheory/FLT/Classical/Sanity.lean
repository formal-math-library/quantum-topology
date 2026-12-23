import Canon.NumberTheory.FLT.Classical
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.FLT.Basic
import Mathlib.Tactic.NormNum.DivMod

namespace FLTClassicalSanity

/-- Characterisation: for a prime exponent `ℓ`, a solution is in the first case exactly when `ℓ`
divides none of `x`, `y`, `z` (the source's `xyz ≢ 0 mod ℓ` against Wieferich's form).
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
theorem isFermatFirstCase_iff_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (x y z : ℤ) :
    IsFermatFirstCase ℓ x y z ↔
      x ^ ℓ + y ^ ℓ = z ^ ℓ ∧ ¬ (ℓ : ℤ) ∣ x ∧ ¬ (ℓ : ℤ) ∣ y ∧ ¬ (ℓ : ℤ) ∣ z := by
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  unfold IsFermatFirstCase
  rw [hp.dvd_mul, hp.dvd_mul]
  tauto

/-- Non-instance: the Pythagorean triple `(3, 4, 5)` is not a first-case solution for `ℓ = 2`,
since `2 ∣ 60`.
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
theorem not_isFermatFirstCase_two_three_four_five : ¬ IsFermatFirstCase 2 3 4 5 :=
  fun h => h.2 ⟨30, by norm_num⟩

/-- Non-instance: the trivial solution `1³ + (−1)³ = 0³` is not a first-case solution, although
`3` divides neither `1` nor `−1`.
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
theorem not_isFermatFirstCase_three_one_neg_one_zero : ¬ IsFermatFirstCase 3 1 (-1) 0 :=
  fun h => h.2 (by simp)

/-- Instance: the Pythagorean triple `(3, 4, 5)` is a second-case solution for `ℓ = 2`.
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
theorem isFermatSecondCase_two_three_four_five : IsFermatSecondCase 2 3 4 5 :=
  ⟨by norm_num, by norm_num, ⟨30, by norm_num⟩⟩

/-- Non-instance: the trivial solution `0³ + 1³ = 1³` is not a second-case solution, although
`3 ∣ 0 · 1 · 1`.
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
theorem not_isFermatSecondCase_three_zero_one_one : ¬ IsFermatSecondCase 3 0 1 1 :=
  fun h => h.2.1 (by simp)

/-- Characterisation: every nontrivial solution is in exactly one of the two cases.
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
theorem isFermatFirstCase_xor_isFermatSecondCase {ℓ : ℕ} {x y z : ℤ}
    (h : x ^ ℓ + y ^ ℓ = z ^ ℓ) (h0 : x * y * z ≠ 0) :
    (IsFermatFirstCase ℓ x y z ∨ IsFermatSecondCase ℓ x y z) ∧
      ¬ (IsFermatFirstCase ℓ x y z ∧ IsFermatSecondCase ℓ x y z) := by
  unfold IsFermatFirstCase IsFermatSecondCase
  by_cases hd : (ℓ : ℤ) ∣ x * y * z <;> tauto

/-- The first case of Fermat's Last Theorem holds for `ℓ = 2`: if `x² + y² = z²` then one
of `x`, `y`, `z` is even (otherwise the left side is even and the right side odd).
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
theorem fermatLastTheoremFirstCaseFor_two : FermatLastTheoremFirstCaseFor 2 := by
  rintro x y z ⟨h, hd⟩
  have he := congrArg Even h
  push_cast at hd
  rw [← even_iff_two_dvd] at hd
  simp [parity_simps] at he hd
  simp only [← Int.not_even_iff_odd] at hd
  tauto

/-- The second case of Fermat's Last Theorem fails for `ℓ = 2`, at `(3, 4, 5)`.
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
theorem not_fermatLastTheoremSecondCaseFor_two : ¬ FermatLastTheoremSecondCaseFor 2 :=
  fun h => h 3 4 5 isFermatSecondCase_two_three_four_five

/-- Agreement: for every exponent `ℓ`, Mathlib's Fermat's Last Theorem over `ℤ` is the
conjunction of its first and its second case.
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
theorem fermatLastTheoremWith_int_iff (ℓ : ℕ) :
    FermatLastTheoremWith ℤ ℓ ↔
      FermatLastTheoremFirstCaseFor ℓ ∧ FermatLastTheoremSecondCaseFor ℓ := by
  constructor
  · intro h
    refine ⟨fun x y z hf => ?_, fun x y z hs => ?_⟩
    · obtain ⟨he, hd⟩ := hf
      have h0 : x * y * z ≠ 0 := fun h0 => hd (h0 ▸ dvd_zero _)
      simp only [ne_eq, mul_eq_zero, not_or] at h0
      exact h x y z h0.1.1 h0.1.2 h0.2 he
    · obtain ⟨he, h0, -⟩ := hs
      simp only [ne_eq, mul_eq_zero, not_or] at h0
      exact h x y z h0.1.1 h0.1.2 h0.2 he
  · rintro ⟨h1, h2⟩ x y z hx hy hz he
    have h0 : x * y * z ≠ 0 := by simp [hx, hy, hz]
    rcases (isFermatFirstCase_xor_isFermatSecondCase he h0).1 with h | h
    · exact h1 x y z h
    · exact h2 x y z h

end FLTClassicalSanity
