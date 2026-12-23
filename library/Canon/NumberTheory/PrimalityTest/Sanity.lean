import Canon.NumberTheory.PrimalityTest
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace PrimalityTestSanity

/-- If `n = 2^k m` with `m` odd, then Mathlib's decomposition used by the Miller–Rabin
test returns `k` and `m`. -/
theorem padicValNat_two_divMaxPow_of_eq {n k m : ℕ} (h : n = 2 ^ k * m) (hm : ¬2 ∣ m) :
    padicValNat 2 n = k ∧ Nat.divMaxPow n 2 = m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 2)
  have hk : padicValNat 2 n = k := by
    rw [h, padicValNat.mul (pow_ne_zero _ two_ne_zero) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm, add_zero]
  refine ⟨hk, Nat.eq_of_mul_eq_mul_left (pow_pos two_pos k) ?_⟩
  rw [← hk, Nat.pow_padicValNat_mul_divMaxPow, hk, ← h]

/-- `561 = 3 · 11 · 17` is a Carmichael number.
Catalogue: nt-def-carmichael-number. -/
theorem isCarmichael_561 : Nat.IsCarmichael 561 := by
  refine ⟨by norm_num, by norm_num, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · norm_num at hb
    · exact h
  have key : ∀ p : ℕ, p.Prime → p ∣ 561 → p - 1 ∣ 560 → b ^ 560 ≡ 1 [MOD p] := by
    intro p hp hdvd hsub
    obtain ⟨c, hc⟩ := hsub
    have := (Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.Coprime.coprime_dvd_right hdvd hb)).pow c
    rwa [← pow_mul, ← hc, one_pow] at this
  have h3 := key 3 (by norm_num) (by norm_num) (by norm_num)
  have h11 := key 11 (by norm_num) (by norm_num) (by norm_num)
  have h17 := key 17 (by norm_num) (by norm_num) (by norm_num)
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime (3 * 11) 17)).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 3 11)).mp ⟨h3, h11⟩, h17⟩
  rw [Nat.probablePrime_iff_modEq _ hb1]
  simpa using h

/-- `561` is the smallest Carmichael number (no `n < 561` is one; in particular `0`,
`1` and the primes are not).
Catalogue: nt-def-carmichael-number. -/
theorem not_isCarmichael_of_lt_561 {n : ℕ} (hn : n < 561) : ¬Nat.IsCarmichael n := by
  rintro ⟨h1, hp, hf⟩
  have h2 := hf 2
  have h3 := hf 3
  have hm := hf (n - 1)
  interval_cases n <;> first
    | exact absurd (h2 (by decide)) (by decide +kernel)
    | exact absurd (hm (by decide)) (by decide +kernel)
    | exact absurd (h3 (by decide)) (by decide +kernel)
    | exact hp (by norm_num)

/-- Agreement: `n` is a Carmichael number exactly when it is a Fermat pseudoprime (Mathlib's
`Nat.FermatPsp`) to every base coprime to it.
Catalogue: nt-def-carmichael-number. -/
theorem isCarmichael_iff_forall_fermatPsp (n : ℕ) :
    Nat.IsCarmichael n ↔ ∀ b : ℕ, b.Coprime n → n.FermatPsp b := by
  constructor
  · rintro ⟨h1, hp, hf⟩ b hb
    exact ⟨hf b hb, hp, h1⟩
  · intro h
    obtain ⟨-, hp, h1⟩ := h 1 (Nat.coprime_one_left n)
    exact ⟨h1, hp, fun b hb => (h b hb).1⟩

/-- Characterisation: the Miller–Rabin test with base `2` declares the Carmichael number `561`
composite (`2^35 ≡ 263`, then `166`, `67`, `1`: never `−1`).
Catalogue: nt-con-miller-rabin-primality-test. -/
theorem millerRabinTest_561_two : Nat.millerRabinTest 561 2 = false := by
  obtain ⟨hk, hm⟩ := padicValNat_two_divMaxPow_of_eq (n := 561 - 1) (k := 4) (m := 35) rfl
    (by decide)
  simp only [Nat.millerRabinTest, hk, hm]
  decide +kernel

/-- Characterisation: the test answers `true` on the composite `2047 = 23 · 89` with base `2`
(a strong pseudoprime: `2^1023 ≡ 1 (mod 2047)`), so `true` means only ⸢probably prime⸣.
Catalogue: nt-con-miller-rabin-primality-test. -/
theorem millerRabinTest_2047_two : Nat.millerRabinTest 2047 2 = true := by
  obtain ⟨hk, hm⟩ := padicValNat_two_divMaxPow_of_eq (n := 2047 - 1) (k := 1) (m := 1023) rfl
    (by decide)
  simp only [Nat.millerRabinTest, hk, hm]
  decide +kernel

/-- Characterisation: on the prime `13` (`12 = 2^2 · 3`) the test answers `true` for every base
`1 ≤ a ≤ 12`; the bases `4, 10, 12` pass only through `b ≡ −1`, the base `3` only through
`b ≡ 1`, and the base `2` only through `b^2 ≡ −1`.
Catalogue: nt-con-miller-rabin-primality-test. -/
theorem millerRabinTest_thirteen (a : ℕ) (h0 : 0 < a) (h13 : a < 13) :
    Nat.millerRabinTest 13 a = true := by
  obtain ⟨hk, hm⟩ := padicValNat_two_divMaxPow_of_eq (n := 13 - 1) (k := 2) (m := 3) rfl
    (by decide)
  interval_cases a <;>
    simp only [Nat.millerRabinTest, hk, hm, Nat.cast_ofNat, Nat.cast_one] <;> decide +kernel

/-- Degenerate (`k = 0`, outside the source's `n ≥ 5` odd range): for `n = 6`, `a = 5` the
source's step 3 sees `b = 5^5 ≡ −1 (mod 6)` and answers `true`, although step 4 is empty.
Catalogue: nt-con-miller-rabin-primality-test. -/
theorem millerRabinTest_six_five : Nat.millerRabinTest 6 5 = true := by
  obtain ⟨hk, hm⟩ := padicValNat_two_divMaxPow_of_eq (n := 6 - 1) (k := 0) (m := 5) rfl
    (by decide)
  simp only [Nat.millerRabinTest, hk, hm]
  decide +kernel

/-- Agreement: `2^7 − 1 = 127` is a Mersenne prime, certified by Mathlib's Lucas–Lehmer test.
Catalogue: nt-def-mersenne-prime. -/
theorem isMersennePrime_mersenne_seven : Nat.IsMersennePrime (mersenne 7) :=
  ⟨lucas_lehmer_sufficiency 7 (by norm_num) (by norm_num), 7, rfl⟩

/-- Non-instance: `2047 = 2^11 − 1 = 23 · 89` is not a Mersenne prime, although its exponent
`11` is prime.
Catalogue: nt-def-mersenne-prime. -/
theorem not_isMersennePrime_2047 : ¬Nat.IsMersennePrime 2047 := fun h =>
  absurd h.1 (by norm_num)

/-- Non-instance: the prime `5` is not a Mersenne prime (it is not of the form `2^q − 1`).
Catalogue: nt-def-mersenne-prime. -/
theorem not_isMersennePrime_five : ¬Nat.IsMersennePrime 5 := by
  rintro ⟨-, q, hq⟩
  rcases Nat.lt_or_ge q 3 with h | h
  · interval_cases q <;> simp [mersenne] at hq
  · have := mersenne_le_mersenne.2 h
    rw [hq] at this
    norm_num [mersenne] at this

/-- Characterisation: a Mersenne prime is `2^p − 1` with `p` prime.
Catalogue: nt-def-mersenne-prime. -/
theorem isMersennePrime_exists_prime_exponent {n : ℕ} (h : Nat.IsMersennePrime n) :
    ∃ p : ℕ, p.Prime ∧ mersenne p = n := by
  obtain ⟨hn, q, rfl⟩ := h
  exact ⟨q, Nat.Prime.of_mersenne hn, rfl⟩

end PrimalityTestSanity
