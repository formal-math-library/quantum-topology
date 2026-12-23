import Canon.NumberTheory.PrimeCounting.Chebyshev
import Mathlib.Data.Complex.Basic

namespace Int

/-- If `gcd(a, d) > 1`, at most one term of the progression is a prime number (every term
is divisible by `gcd(a, d)`, so a prime term equals it).
Catalogue: nt-def-arithmetic-progression. -/
theorem arithmeticProgression_prime_subsingleton (a : ℤ) (d : ℕ) (h : 1 < Int.gcd a d) :
    {x ∈ arithmeticProgression a d | ∃ p : ℕ, p.Prime ∧ x = p}.Subsingleton := by
  have key : ∀ x ∈ {x ∈ arithmeticProgression a d | ∃ p : ℕ, p.Prime ∧ x = p},
      x = (Int.gcd a d : ℤ) := by
    rintro x ⟨⟨m, rfl⟩, p, hp, hx⟩
    have hdvd : (Int.gcd a d : ℤ) ∣ (p : ℤ) := by
      rw [← hx]
      exact dvd_add (Int.gcd_dvd_left (a := a) (b := d))
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right (a := a) (b := d)))
    rcases hp.eq_one_or_self_of_dvd _ (Int.natCast_dvd_natCast.1 hdvd) with h1 | h1
    · omega
    · rw [hx, h1]
  intro x hx y hy
  rw [key x hx, key y hy]

/-- Characterisation: for `d > 0`, `x` lies in the progression iff `a ≤ x` and `x ≡ a (mod d)`
(the progression is one-sided and starts at `a`).
Catalogue: nt-def-arithmetic-progression. -/
theorem mem_arithmeticProgression_iff (a x : ℤ) (d : ℕ) (hd : 0 < d) :
    x ∈ arithmeticProgression a d ↔ a ≤ x ∧ x ≡ a [ZMOD d] := by
  constructor
  · rintro ⟨m, rfl⟩
    show a ≤ a + (d : ℤ) * m ∧ a + (d : ℤ) * m ≡ a [ZMOD d]
    exact ⟨le_add_of_nonneg_right (by positivity), Int.modEq_iff_dvd.2 ⟨-(m : ℤ), by ring⟩⟩
  · rintro ⟨hax, hmod⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    have hk0 : k ≤ 0 := by nlinarith
    refine ⟨(-k).toNat, ?_⟩
    show a + (d : ℤ) * (((-k).toNat : ℕ) : ℤ) = x
    rw [Int.toNat_of_nonneg (by omega)]
    linear_combination hk

/-- Concrete progression `3, 7, 11, …`: it contains its first term `3` and `7`, but neither
`-1 = 3 - 4` (one-sided) nor `5` (wrong residue).
Catalogue: nt-def-arithmetic-progression. -/
theorem arithmeticProgression_three_four :
    (3 : ℤ) ∈ arithmeticProgression 3 4 ∧ (7 : ℤ) ∈ arithmeticProgression 3 4 ∧
      (-1 : ℤ) ∉ arithmeticProgression 3 4 ∧ (5 : ℤ) ∉ arithmeticProgression 3 4 := by
  refine ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ?_, ?_⟩ <;>
    rw [mem_arithmeticProgression_iff _ _ _ (by norm_num)] <;> decide

/-- Degenerate difference: with `d = 0` the progression is the singleton `{a}`.
Catalogue: nt-def-arithmetic-progression. -/
theorem arithmeticProgression_zero (a : ℤ) : arithmeticProgression a 0 = {a} := by
  simp [arithmeticProgression]

end Int

namespace Real

/-- Concrete counts: `π(10; 4, 7) = 2` (`3, 7`), `π(7; 4, 3) = 2` (a prime at `x` counts),
`π(10; 4, -3) = 1` (`5`; negative residues), `π(10; 0, 7) = 1` and `π(10; 0, 8) = 0`
(modulus `0`: the congruence is equality).
Catalogue: nt-not-prime-counting-function-in-an-arithmetic-progression-x-d-a. -/
theorem primeCountingAP_values :
    primeCountingAP 10 4 7 = 2 ∧ primeCountingAP 7 4 3 = 2 ∧ primeCountingAP 10 4 (-3) = 1 ∧
      primeCountingAP 10 0 7 = 1 ∧ primeCountingAP 10 0 8 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [primeCountingAP, Nat.floor_ofNat] <;> decide

/-- Agreement: modulo `1` every prime is in the class, so `π(x; 1, a) = π(x)`.
Catalogue: nt-not-prime-counting-function-in-an-arithmetic-progression-x-d-a. -/
theorem primeCountingAP_one (x : ℝ) (a : ℤ) : primeCountingAP x 1 a = primeCounting x := by
  unfold primeCountingAP primeCounting
  rw [Finset.filter_true_of_mem fun p _ => by simp [Int.modEq_one],
    Nat.primesLE_card_eq_primeCounting]

end Real

namespace ArithmeticFunction

/-- `Λ(8) = log 2`, since `8 = 2 ^ 3`, and `Λ(6) = 0`, since `6` is not a prime power.
Catalogue: nt-def-von-mangoldt-function. -/
theorem vonMangoldt_eight_six : Λ 8 = Real.log 2 ∧ Λ 6 = 0 := by
  refine ⟨?_, vonMangoldt_eq_zero_iff.2 (by decide)⟩
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, vonMangoldt_apply_pow (by norm_num),
    vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]

/-- Degenerate values: `Λ(1) = 0`, since `1` is not a prime power (a prime is `p ≥ 2`), and
`Λ(0) = 0`, the value of every arithmetic function at `0`.
Catalogue: nt-def-von-mangoldt-function. -/
theorem vonMangoldt_one_and_zero : Λ 1 = 0 ∧ Λ 0 = 0 :=
  ⟨vonMangoldt_eq_zero_iff.2 not_isPrimePow_one, ArithmeticFunction.map_zero⟩

/-- Euler's function `φ` as a complex-valued arithmetic function. -/
noncomputable def totientC : ArithmeticFunction ℂ :=
  ⟨fun n => (Nat.totient n : ℂ), by simp⟩

/-- Euler's `φ` is multiplicative in Stein's sense (Stein, Proposition 2.2.7).
Catalogue: nt-def-multiplicative-function-2. -/
theorem isWeaklyMultiplicative_totient : IsWeaklyMultiplicative totientC := by
  intro m n h
  show ((Nat.totient (m * n) : ℕ) : ℂ) = (Nat.totient m : ℂ) * (Nat.totient n : ℂ)
  rw [Nat.totient_mul h, Nat.cast_mul]

/-- Degenerate case: the zero function is multiplicative in Stein's sense (Stein does not require
`f(1) = 1`), although it is not multiplicative in Mathlib's sense.
Catalogue: nt-def-multiplicative-function-2. -/
theorem isWeaklyMultiplicative_zero :
    IsWeaklyMultiplicative (0 : ArithmeticFunction ℂ) ∧
      ¬ IsMultiplicative (0 : ArithmeticFunction ℂ) := by
  refine ⟨fun _ => by simp, fun h => by simpa using h.map_one⟩

/-- Non-instance: `2 • I` (value `2` at `1`, `0` elsewhere) is not multiplicative in Stein's sense,
since `f(1 · 1) = 2 ≠ 4 = f(1) f(1)`.
Catalogue: nt-def-multiplicative-function-2. -/
theorem not_isWeaklyMultiplicative_two : ¬ IsWeaklyMultiplicative (2 : ArithmeticFunction ℂ) := by
  intro h
  have h1 := @h 1 1 (Nat.coprime_one_left 1)
  rw [← one_add_one_eq_two] at h1
  simp only [mul_one, add_apply, one_one] at h1
  norm_num at h1

end ArithmeticFunction

