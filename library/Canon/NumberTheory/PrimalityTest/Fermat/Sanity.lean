import Canon.NumberTheory.PrimalityTest.Fermat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace FermatSanity

open Nat

/-- Helper (Fermat's little theorem, exponent a multiple of `p - 1`): if `a` is coprime to the
prime `p` and `p - 1 ∣ k`, then `a ^ k ≡ 1 (mod p)`. -/
private theorem pow_modEq_one_of_dvd {a : ℤ} {p k : ℕ} (hp : p.Prime) (ha : IsCoprime a p)
    (hk : p - 1 ∣ k) : a ^ k ≡ 1 [ZMOD p] := by
  obtain ⟨m, rfl⟩ := hk
  have h := (Int.ModEq.pow_card_sub_one_eq_one hp ha).pow m
  rwa [← pow_mul, one_pow] at h

/-- The Carmichael number `561 = 3 · 11 · 17` satisfies `a ^ 560 ≡ 1 (mod 561)` for every
`a` coprime to `561`, so it is a pseudoprime to every such base.
Catalogue: nt-def-fermat-pseudoprime. -/
theorem fermatPseudoprime_561 : FermatPseudoprime 561 {a : ℤ | IsCoprime a 561} := by
  refine ⟨by norm_num, by norm_num, fun a ha => ?_⟩
  have ha' : IsCoprime a (3 * (11 * 17)) := by norm_num; exact ha
  have h3 := pow_modEq_one_of_dvd (k := 560) (by norm_num : (3 : ℕ).Prime)
    (by exact_mod_cast ha'.of_mul_right_left) (by norm_num)
  have h11 := pow_modEq_one_of_dvd (k := 560) (by norm_num : (11 : ℕ).Prime)
    (by exact_mod_cast ha'.of_mul_right_right.of_mul_right_left) (by norm_num)
  have h17 := pow_modEq_one_of_dvd (k := 560) (by norm_num : (17 : ℕ).Prime)
    (by exact_mod_cast ha'.of_mul_right_right.of_mul_right_right) (by norm_num)
  push_cast at h3 h11 h17
  have h187 := (Int.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨h11, h17⟩
  have h561 := (Int.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨h3, h187⟩
  norm_num at h561 ⊢
  exact h561

/-- Agreement: for a single base `b ≥ 1`, being a Fermat pseudoprime to `{b}` is Mathlib's
`Nat.FermatPsp n b`.
Catalogue: nt-def-fermat-pseudoprime. -/
theorem fermatPseudoprime_singleton_iff {n b : ℕ} (hb : 1 ≤ b) :
    FermatPseudoprime n {(b : ℤ)} ↔ FermatPsp n b := by
  simp only [FermatPseudoprime, Set.mem_singleton_iff, forall_eq, FermatPsp,
    probablePrime_iff_modEq n hb, ← Int.natCast_modEq_iff]
  push_cast
  tauto

/-- Degenerate: `0` and `1` are not composite, so they are pseudoprimes to no set of bases, not
even the empty one.
Catalogue: nt-def-fermat-pseudoprime. -/
theorem not_fermatPseudoprime_zero_one (S : Set ℤ) :
    ¬FermatPseudoprime 0 S ∧ ¬FermatPseudoprime 1 S :=
  ⟨fun h => absurd h.1 (by norm_num), fun h => absurd h.1 (by norm_num)⟩

/-- Non-instance: the prime `7` is not a pseudoprime to base `2` (although `2 ^ 6 ≡ 1 (mod 7)`).
And `4` is not a pseudoprime to base `0`, whereas Mathlib's truncated test makes every
composite a `Nat.FermatPsp` to base `0`.
Catalogue: nt-def-fermat-pseudoprime. -/
theorem not_fermatPseudoprime_seven_two_four_zero :
    ¬FermatPseudoprime 7 {2} ∧ ¬FermatPseudoprime 4 {0} ∧ FermatPsp 4 0 := by
  refine ⟨fun h => h.2.1 (by norm_num), fun h => ?_, by decide⟩
  have h0 := h.2.2 0 rfl
  norm_num [Int.ModEq] at h0

/-- For `n = 5959`, `⌈√n⌉ = 78`. The trials `t = 78, 79` give the non-squares `125` and
`282`. Then `t = 80` gives `441 = 21 ^ 2`, so the method outputs `(80 + 21, 80 - 21) = (101, 59)`.
Catalogue: nt-con-fermat-s-factorization-method. -/
theorem fermatFactorization_5959 : fermatFactorization 5959 = some (101, 59) := by
  have hex : ∃ t : ℕ, 5959 ≤ t ^ 2 ∧ IsSquare (t ^ 2 - 5959) :=
      ⟨80, by norm_num, 21, by norm_num⟩
  have hfind : Nat.find hex = 80 := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨by norm_num, 21, by norm_num⟩, fun t ht ⟨hle, r, hr⟩ => ?_⟩
    have h77 : ¬t ≤ 77 := fun h => by
      have := Nat.pow_le_pow_left h 2
      omega
    obtain rfl | rfl : t = 78 ∨ t = 79 := by omega
    · exact Nat.not_exists_sq (m := 11) (n := 125) (by norm_num) (by norm_num)
          ⟨r, by norm_num at hr ⊢; omega⟩
    · exact Nat.not_exists_sq (m := 16) (n := 282) (by norm_num) (by norm_num)
          ⟨r, by norm_num at hr ⊢; omega⟩
  rw [fermatFactorization, dif_pos hex]
  show some (Nat.find hex + Nat.sqrt (Nat.find hex ^ 2 - 5959),
    Nat.find hex - Nat.sqrt (Nat.find hex ^ 2 - 5959)) = some (101, 59)
  rw [hfind, show (80 : ℕ) ^ 2 - 5959 = 21 ^ 2 by norm_num, Nat.sqrt_eq']

/-- Degenerate: on the odd prime `7` the method stops at `t = 4 = (7 + 1) / 2` with the trivial
factorization `(7, 1)`. On the perfect square `9` it stops at once at `t = 3`, `s = 0`, giving
`(3, 3)`.
Catalogue: nt-con-fermat-s-factorization-method. -/
theorem fermatFactorization_seven_nine :
    fermatFactorization 7 = some (7, 1) ∧ fermatFactorization 9 = some (3, 3) := by
  constructor
  · have hex : ∃ t : ℕ, 7 ≤ t ^ 2 ∧ IsSquare (t ^ 2 - 7) :=
        ⟨4, by norm_num, 3, by norm_num⟩
    have hfind : Nat.find hex = 4 := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨by norm_num, 3, by norm_num⟩, fun t ht ⟨hle, r, hr⟩ => ?_⟩
      have h2 : ¬t ≤ 2 := fun h => by
        have := Nat.pow_le_pow_left h 2
        omega
      obtain rfl : t = 3 := by omega
      exact Nat.not_exists_sq (m := 1) (n := 2) (by norm_num) (by norm_num)
          ⟨r, by norm_num at hr ⊢; omega⟩
    rw [fermatFactorization, dif_pos hex]
    show some (Nat.find hex + Nat.sqrt (Nat.find hex ^ 2 - 7),
      Nat.find hex - Nat.sqrt (Nat.find hex ^ 2 - 7)) = some (7, 1)
    rw [hfind, show (4 : ℕ) ^ 2 - 7 = 3 ^ 2 by norm_num, Nat.sqrt_eq']
  · have hex : ∃ t : ℕ, 9 ≤ t ^ 2 ∧ IsSquare (t ^ 2 - 9) :=
        ⟨3, by norm_num, 0, by norm_num⟩
    have hfind : Nat.find hex = 3 := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨by norm_num, 0, by norm_num⟩, fun t ht ⟨hle, _⟩ => ?_⟩
      have := Nat.pow_le_pow_left (show t ≤ 2 by omega) 2
      omega
    rw [fermatFactorization, dif_pos hex]
    show some (Nat.find hex + Nat.sqrt (Nat.find hex ^ 2 - 9),
      Nat.find hex - Nat.sqrt (Nat.find hex ^ 2 - 9)) = some (3, 3)
    rw [hfind, show (3 : ℕ) ^ 2 - 9 = 0 ^ 2 by norm_num, Nat.sqrt_eq']

/-- Non-instance: if `n ≡ 2 (mod 4)` then `n` is never `t ^ 2 - s ^ 2`, so the method never stops
and its value is `none`.
Catalogue: nt-con-fermat-s-factorization-method. -/
theorem fermatFactorization_eq_none_of_mod_four {n : ℕ} (hn : n % 4 = 2) :
    fermatFactorization n = none := by
  have hne : ¬∃ t : ℕ, n ≤ t ^ 2 ∧ IsSquare (t ^ 2 - n) := by
    rintro ⟨t, hle, r, hr⟩
    have e : t ^ 2 = r * r + n := by omega
    have e4 := congrArg (Nat.cast : ℕ → ZMod 4) e
    have hn4 : (n : ZMod 4) = 2 := by
      rw [← ZMod.natCast_mod, hn]
      rfl
    push_cast at e4
    rw [hn4] at e4
    generalize (t : ZMod 4) = x at e4
    generalize (r : ZMod 4) = y at e4
    revert x y
    decide
  rw [fermatFactorization, dif_neg hne]

/-- Characterisation (correctness): whenever the method stops with output `(p, q)`,
`p * q = n`.
Catalogue: nt-con-fermat-s-factorization-method. -/
theorem fermatFactorization_mul_eq {n p q : ℕ} (h : fermatFactorization n = some (p, q)) :
    p * q = n := by
  have key : ∀ T : ℕ, n ≤ T ^ 2 → IsSquare (T ^ 2 - n) →
      (T + Nat.sqrt (T ^ 2 - n)) * (T - Nat.sqrt (T ^ 2 - n)) = n := by
    rintro T hle ⟨r, hr⟩
    rw [hr, Nat.sqrt_eq]
    have hrr : r * r ≤ T ^ 2 := by omega
    have hrt : r ≤ T := by nlinarith
    zify [hrt, hle] at hr ⊢
    linear_combination hr
  unfold fermatFactorization at h
  split_ifs at h with hex
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact key _ (Nat.find_spec hex).1 (Nat.find_spec hex).2

end FermatSanity
