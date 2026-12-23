import Canon.Lemmas.Skein.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Roots of unity in skein theory

Skein theory at a root of unity works with a parameter `A` such that `A ^ 4` is a primitive
`N`-th root of unity, and with the companion parameter `ε = A ^ N ^ 2`. This file collects the
elementary arithmetic of that situation:

* `Skein.RootOfUnity.eval_S_unknot`: for any `A`, the Chebyshev polynomial `S_n` (with `S_0 = 1`)
  sends the value of the trivial knot to `(-1) ^ n` times the quantum integer `[n + 1]`;
* `Skein.RootOfUnity.pow_two_mul_eq_neg_one`: over an integral domain, `A ^ (2 * N) = -1` for
  even `N`;
* `Skein.RootOfUnity.eval_C_unknot`: over an integral domain, the Chebyshev polynomial `T_N`
  (with `T_0 = 2`) sends the value `-A ^ 2 - A⁻¹ ^ 2` of the trivial knot at `A` to its value
  `-ε ^ 2 - ε⁻¹ ^ 2` at `ε`.
-/

namespace Skein.RootOfUnity

section Ring

variable {R : Type*} [CommRing R]

/-- In a commutative ring, the Chebyshev polynomial `S_n` (with `S_0 = 1`, `S_1 = x`) satisfies
`S_n (a + b) * (a - b) = a ^ (n + 1) - b ^ (n + 1)` whenever `a * b = 1`. -/
theorem eval_S_add_mul_sub {a b : R} (hab : a * b = 1) (n : ℕ) :
    (Polynomial.Chebyshev.S R n).eval (a + b) * (a - b) = a ^ (n + 1) - b ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X]
    ring
  | more n ih1 ih2 =>
    have h := Polynomial.Chebyshev.S_add_two R (n : ℤ)
    push_cast at ih1 ih2 ⊢
    rw [h, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    linear_combination (a + b) * ih2 - ih1 + (a ^ (n + 1) - b ^ (n + 1)) * hab

/-- The Chebyshev polynomial `S_n` maps the value `-A ^ 2 - B ^ 2` of the trivial knot, where
`A * B = 1`, to `(-1) ^ n` times the quantum integer `[n + 1]`, with the denominator cleared:
`S_n (-A ^ 2 - B ^ 2) * (A ^ 2 - B ^ 2) = (-1) ^ n * (A ^ (2 * (n + 1)) - B ^ (2 * (n + 1)))`. -/
theorem eval_S_unknot {A B : R} (hAB : A * B = 1) (n : ℕ) :
    (Polynomial.Chebyshev.S R n).eval (-A ^ 2 - B ^ 2) * (A ^ 2 - B ^ 2) =
      (-1) ^ n * (A ^ (2 * (n + 1)) - B ^ (2 * (n + 1))) := by
  have hab : (-A ^ 2) * (-B ^ 2) = 1 := by
    calc (-A ^ 2) * (-B ^ 2) = (A * B) ^ 2 := by ring
      _ = 1 := by rw [hAB, one_pow]
  have key := eval_S_add_mul_sub hab n
  rw [← sub_eq_add_neg] at key
  have e1 : (-A ^ 2) ^ (n + 1) = -((-1) ^ n * A ^ (2 * (n + 1))) := by ring
  have e2 : (-B ^ 2) ^ (n + 1) = -((-1) ^ n * B ^ (2 * (n + 1))) := by ring
  rw [e1, e2] at key
  linear_combination -key

end Ring

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] {A : R} {N : ℕ}

/-- If `A ^ 4` is an `N`-th root of unity then `A ^ (2 * N)` is `1` or `-1`. -/
theorem pow_two_mul_eq_one_or_neg_one (h : IsPrimitiveRoot (A ^ 4) N) :
    A ^ (2 * N) = 1 ∨ A ^ (2 * N) = -1 := by
  have h1 : (A ^ 4) ^ N = 1 := h.pow_eq_one
  apply sq_eq_one_iff.mp
  calc (A ^ (2 * N)) ^ 2 = (A ^ 4) ^ N := by ring
    _ = 1 := h1

/-- If `A ^ 4` is a primitive `N`-th root of unity with `N` even and nonzero, then
`A ^ (2 * N) = -1`. -/
theorem pow_two_mul_eq_neg_one (h : IsPrimitiveRoot (A ^ 4) N) (hN : Even N) (hN0 : N ≠ 0) :
    A ^ (2 * N) = -1 := by
  refine (pow_two_mul_eq_one_or_neg_one h).resolve_left fun h3 => ?_
  obtain ⟨m, rfl⟩ := hN
  have hm : m ≠ 0 := by rintro rfl; exact hN0 rfl
  have h4 : (A ^ 4) ^ m = 1 := by
    calc (A ^ 4) ^ m = A ^ (2 * (m + m)) := by ring
      _ = 1 := h3
  have h5 : m + m ∣ m := (h.pow_eq_one_iff_dvd m).mp h4
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h5
  omega

/-- The Chebyshev polynomial `T_N` (normalised by `T_0 = 2`) maps the value of the trivial
knot at `A` to its value at `ε = A ^ N ^ 2`: if `A * B = 1` and `A ^ 4` is a primitive `N`-th
root of unity, `N ≠ 0`, then `T_N (-A ^ 2 - B ^ 2) = -ε ^ 2 - (B ^ N ^ 2) ^ 2`. -/
theorem eval_C_unknot {B : R} (hAB : A * B = 1) (h : IsPrimitiveRoot (A ^ 4) N) (hN0 : N ≠ 0) :
    (Polynomial.Chebyshev.C R N).eval (-A ^ 2 - B ^ 2) = -(A ^ N ^ 2) ^ 2 - (B ^ N ^ 2) ^ 2 := by
  have hab : (-A ^ 2) * (-B ^ 2) = 1 := by
    calc (-A ^ 2) * (-B ^ 2) = (A * B) ^ 2 := by ring
      _ = 1 := by rw [hAB, one_pow]
  have key := Polynomial.Chebyshev.eval_C_add_of_mul_eq_one hab N
  have hAB' : A ^ (2 * N) * B ^ (2 * N) = 1 := by rw [← mul_pow, hAB, one_pow]
  have e1 : (A ^ N ^ 2) ^ 2 = (A ^ (2 * N)) ^ N := by ring
  have e2 : (B ^ N ^ 2) ^ 2 = (B ^ (2 * N)) ^ N := by ring
  have e3 : (-A ^ 2) ^ N = (-1) ^ N * A ^ (2 * N) := by ring
  have e4 : (-B ^ 2) ^ N = (-1) ^ N * B ^ (2 * N) := by ring
  rw [sub_eq_add_neg, key, e1, e2, e3, e4]
  rcases Nat.even_or_odd N with hN | hN
  · have hA := pow_two_mul_eq_neg_one h hN hN0
    have hB : B ^ (2 * N) = -1 := by
      have := hAB'
      rw [hA] at this
      linear_combination -this
    rw [hA, hB, hN.neg_one_pow]
    ring
  · rcases pow_two_mul_eq_one_or_neg_one h with hA | hA
    · have hB : B ^ (2 * N) = 1 := by
        have := hAB'
        rw [hA] at this
        linear_combination this
      rw [hA, hB, hN.neg_one_pow]
      ring
    · have hB : B ^ (2 * N) = -1 := by
        have := hAB'
        rw [hA] at this
        linear_combination -this
      rw [hA, hB, hN.neg_one_pow]
      ring

end Domain

end Skein.RootOfUnity
