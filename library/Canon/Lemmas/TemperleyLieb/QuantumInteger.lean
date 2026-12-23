import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quantum integers as values of the Chebyshev polynomials `S`

The scalars that govern the Jones–Wenzl idempotents of the Temperley–Lieb algebras with loop
value `δ` form the sequence `Δ 0 = 1`, `Δ 1 = δ`, `Δ (k + 2) = δ * Δ (k + 1) - Δ k`. This is the
sequence of values at `δ` of Mathlib's rescaled Chebyshev polynomials of the second kind,
`Polynomial.Chebyshev.S`. This file collects what is needed about these values, without
introducing a new sequence:

* `eq_eval_S`: every sequence given by the recursion is `k ↦ (S R k).eval δ`;
* `S_add`, `S_mul_S_eq_sum`: the addition formula and the Clebsch–Gordan rule for `S`;
* `eval_S_mul_sub`, `eval_S_eq_sum`: for `δ = q + q'` with `q * q' = 1` the value is the
  quantum integer `(q ^ (k + 1) - q' ^ (k + 1)) / (q - q')`, written without division;
* `eval_S_neg`: the sign variant `δ ↦ -δ`;
* `eval_S_eq_zero_iff`, `eval_S_ne_zero`, `eval_S_eq_zero_iff_dvd`: vanishing in a domain, in
  particular at roots of unity;
* `sq_eq_one_of_eval_eq_zero`, `eval_S_sub_of_eval_eq_zero`, `eval_S_add_of_eval_eq_zero`: the
  reflection and translation symmetries of the sequence once one of its members vanishes;
* `S_mul_C`, `S_mul_sub_one`: the product rule `S a * C m = S (a + m) + S (a - m)` with the
  companion polynomials `Polynomial.Chebyshev.C`, whose value at `q + q'` is `q ^ n + q' ^ n`,
  and the factorisation `S (m * (i + 1) - 1) = S (m - 1) * (S i).comp (C m)`, which says that
  `[m * (i + 1)]` is `[m]` times the quantum integer `[i + 1]` formed with `q ^ m`;
* `eval_C_eq_pow_add_pow`, `eval_C_eq_two_mul`, `eval_S_two_mul`, `eval_S_comp_C`: the values of
  the factors at `q + q'`, in particular when `q ^ m` squares to one;
* `rootMultiplicity_S_add`: over a domain of characteristic zero in which `q ^ 2` is a primitive
  `m`-th root of unity, the polynomials `S n` and `S (n + m)` vanish to the same order at
  `q + q'`.
-/

namespace TemperleyLiebB
namespace QuantumInteger

open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- A sequence with `Δ 0 = 1`, `Δ 1 = δ` and `Δ (n + 2) = δ * Δ (n + 1) - Δ n` is the sequence
of values at `δ` of the Chebyshev polynomials `S`. -/
theorem eq_eval_S (δ : R) (Δ : ℕ → R) (h0 : Δ 0 = 1) (h1 : Δ 1 = δ)
    (h : ∀ n, Δ (n + 2) = δ * Δ (n + 1) - Δ n) (k : ℕ) :
    Δ k = (Chebyshev.S R k).eval δ := by
  induction k using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more n ih1 ih2 =>
    rw [h, ih1, ih2]
    push_cast
    rw [Chebyshev.S_add_two]
    simp

/-- The values of the polynomials `S` at `δ` satisfy the three-term recursion. -/
theorem eval_S_add_two (δ : R) (n : ℤ) :
    (Chebyshev.S R (n + 2)).eval δ =
      δ * (Chebyshev.S R (n + 1)).eval δ - (Chebyshev.S R n).eval δ := by
  rw [Chebyshev.S_add_two]
  simp

/-- The addition formula for the Chebyshev polynomials `S`, for all integer indices. -/
theorem S_add (a b : ℤ) :
    Chebyshev.S R (a + b) =
      Chebyshev.S R a * Chebyshev.S R b - Chebyshev.S R (a - 1) * Chebyshev.S R (b - 1) := by
  induction b using Polynomial.Chebyshev.induct with
  | zero => simp
  | one =>
    have h := Chebyshev.S_add_one R a
    simp only [Chebyshev.S_one, sub_self, Chebyshev.S_zero, mul_one]
    linear_combination h
  | add_two n ih1 ih2 =>
    have e1 : a + ((n : ℤ) + 2) = (a + n) + 2 := by ring
    have e2 : a + ((n : ℤ) + 1) = (a + n) + 1 := by ring
    have e3 : (n : ℤ) + 2 - 1 = n + 1 := by ring
    have e4 : (n : ℤ) + 1 - 1 = n := by ring
    have h1 := Chebyshev.S_add_two R (a + n)
    have h2 := Chebyshev.S_add_two R (n : ℤ)
    have h3 := Chebyshev.S_add_one R (n : ℤ)
    rw [e2, e4] at ih1
    rw [e1, e3]
    linear_combination h1 + X * ih1 - ih2 - Chebyshev.S R a * h2 + Chebyshev.S R (a - 1) * h3
  | neg_add_one n ih1 ih2 =>
    have e1 : a + (-(n : ℤ) - 1) = (a + -n) - 1 := by ring
    have e2 : a + (-(n : ℤ) + 1) = (a + -n) + 1 := by ring
    have e3 : -(n : ℤ) - 1 - 1 = -n - 2 := by ring
    have e4 : -(n : ℤ) + 1 - 1 = -n := by ring
    have h1 := Chebyshev.S_sub_one R (a + -n)
    have h2 := Chebyshev.S_sub_one R (-(n : ℤ))
    have h3 := Chebyshev.S_sub_two R (-(n : ℤ))
    rw [e2, e4] at ih2
    rw [e1, e3]
    linear_combination h1 + X * ih1 - ih2 - Chebyshev.S R a * h2 + Chebyshev.S R (a - 1) * h3

/-- The Clebsch–Gordan rule for the Chebyshev polynomials `S`: the product of `S a` and `S b`
is the sum of the `S (a + b - 2 * k)` for `k = 0, …, b`. -/
theorem S_mul_S_eq_sum (a : ℤ) (b : ℕ) :
    Chebyshev.S R a * Chebyshev.S R b =
      ∑ k ∈ range (b + 1), Chebyshev.S R (a + b - 2 * k) := by
  induction b using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := Chebyshev.S_add_one R a
    have e : a + ((1 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = a - 1 := by push_cast; ring
    rw [sum_range_succ, sum_range_one, e]
    simp only [Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero, Chebyshev.S_one]
    linear_combination -h
  | more n ih1 ih2 =>
    push_cast at ih2 ⊢
    have h2 := Chebyshev.S_add_two R (n : ℤ)
    have key : ∀ k : ℕ, X * Chebyshev.S R (a + ((n : ℤ) + 1) - 2 * k) =
        Chebyshev.S R (a + ((n : ℤ) + 2) - 2 * k) + Chebyshev.S R (a + n - 2 * k) := by
      intro k
      have h := Chebyshev.S_add_one R (a + ((n : ℤ) + 1) - 2 * k)
      have e1 : a + ((n : ℤ) + 1) - 2 * k + 1 = a + ((n : ℤ) + 2) - 2 * k := by ring
      have e2 : a + ((n : ℤ) + 1) - 2 * k - 1 = a + (n : ℤ) - 2 * k := by ring
      rw [e1, e2] at h
      linear_combination -h
    have hsum : X * ∑ k ∈ range (n + 1 + 1), Chebyshev.S R (a + ((n : ℤ) + 1) - 2 * k) =
        ∑ k ∈ range (n + 1 + 1), Chebyshev.S R (a + ((n : ℤ) + 2) - 2 * k) +
          ∑ k ∈ range (n + 1 + 1), Chebyshev.S R (a + n - 2 * k) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => key k
    have e5 : a + ((n : ℤ) + 2) - 2 * ((n + 1 + 1 : ℕ) : ℤ) =
        a + (n : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have hlast : ∑ k ∈ range (n + 1 + 1), Chebyshev.S R (a + n - 2 * k) =
        ∑ k ∈ range (n + 1), Chebyshev.S R (a + n - 2 * k) +
          Chebyshev.S R (a + (n : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) := sum_range_succ _ _
    have hgoal : ∑ k ∈ range (n + 2 + 1), Chebyshev.S R (a + ((n : ℤ) + 2) - 2 * k) =
        ∑ k ∈ range (n + 1 + 1), Chebyshev.S R (a + ((n : ℤ) + 2) - 2 * k) +
          Chebyshev.S R (a + (n : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) := by
      rw [sum_range_succ, e5]
    rw [hgoal]
    linear_combination Chebyshev.S R a * h2 + X * ih2 - ih1 + hsum + hlast

/-- For `q * q' = 1` the value of `S n` at `q + q'` is the quantum integer
`(q ^ (n + 1) - q' ^ (n + 1)) / (q - q')`, stated without division. -/
theorem eval_S_mul_sub {q q' : R} (h : q * q' = 1) (n : ℕ) :
    (Chebyshev.S R n).eval (q + q') * (q - q') = q ^ (n + 1) - q' ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp only [Nat.cast_one, Chebyshev.S_one, eval_X]; ring
  | more n ih1 ih2 =>
    have hrec := eval_S_add_two (q + q') (n : ℤ)
    push_cast at hrec ih2 ⊢
    rw [hrec]
    linear_combination (q + q') * ih2 - ih1 + (q ^ (n + 1) - q' ^ (n + 1)) * h

/-- For `q * q' = 1` the value of `S n` at `q + q'` is the balanced sum
`q ^ n + q ^ (n - 1) * q' + ⋯ + q' ^ n`, that is `q ^ n + q ^ (n - 2) + ⋯ + q ^ (-n)`. -/
theorem eval_S_eq_sum {q q' : R} (h : q * q' = 1) (n : ℕ) :
    (Chebyshev.S R n).eval (q + q') = ∑ j ∈ range (n + 1), q ^ j * q' ^ (n - j) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Chebyshev.S_one, eval_X, sum_range_succ, sum_range_zero]
    simp
    ring
  | more n ih1 ih2 =>
    have hrec := eval_S_add_two (q + q') (n : ℤ)
    push_cast at hrec ih2 ⊢
    rw [hrec, ih2, ih1]
    have h1 : ∑ j ∈ range (n + 2 + 1), q ^ j * q' ^ (n + 2 - j) =
        q ^ (n + 2) + q' * ∑ j ∈ range (n + 1 + 1), q ^ j * q' ^ (n + 1 - j) :=
      (Commute.all q q').geom_sum₂_succ_eq (n := n + 2)
    have h2 : ∑ j ∈ range (n + 1 + 1), q ^ j * q' ^ (n + 1 - j) =
        q ^ (n + 1) + q' * ∑ j ∈ range (n + 1), q ^ j * q' ^ (n - j) :=
      (Commute.all q q').geom_sum₂_succ_eq (n := n + 1)
    linear_combination -h1 + q * h2 + (∑ j ∈ range (n + 1), q ^ j * q' ^ (n - j)) * h

/-- The sign variant: replacing `δ` by `-δ` multiplies the `n`-th value by `(-1) ^ n`. -/
theorem eval_S_neg (δ : R) (n : ℕ) :
    (Chebyshev.S R n).eval (-δ) = (-1) ^ n * (Chebyshev.S R n).eval δ := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    have h1 := eval_S_add_two (-δ) (n : ℤ)
    have h2 := eval_S_add_two δ (n : ℤ)
    push_cast at h1 h2 ih2 ⊢
    rw [h1, h2, ih1, ih2]
    ring

/-- If the value of `S (m - 1)` at `δ` vanishes, then the value of `S (m - 2)` at `δ` squares
to one. -/
theorem sq_eq_one_of_eval_eq_zero {δ : R} {m : ℤ} (hm : (Chebyshev.S R (m - 1)).eval δ = 0) :
    (Chebyshev.S R (m - 2)).eval δ ^ 2 = 1 := by
  have h := congrArg (eval δ) (Chebyshev.S_sq_add_S_sq R (m - 2))
  have e : m - 2 + 1 = m - 1 := by ring
  rw [e] at h
  simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_one, hm] at h
  linear_combination h

/-- Reflection symmetry of a truncated sequence: if the value of `S (m - 1)` at `δ` vanishes,
then the value of `S (m - 2 - n)` is the value of `S n` times the value of `S (m - 2)`. -/
theorem eval_S_sub_of_eval_eq_zero {δ : R} {m : ℤ} (hm : (Chebyshev.S R (m - 1)).eval δ = 0)
    (n : ℤ) :
    (Chebyshev.S R (m - 2 - n)).eval δ =
      (Chebyshev.S R (m - 2)).eval δ * (Chebyshev.S R n).eval δ := by
  have h := congrArg (eval δ) (S_add (R := R) (m - 1) (-n - 1))
  have e1 : m - 1 + (-n - 1) = m - 2 - n := by ring
  have e2 : m - 1 - 1 = m - 2 := by ring
  have e3 : -n - 1 - 1 = -n - 2 := by ring
  rw [e1, e2, e3, Chebyshev.S_neg_sub_two] at h
  simp only [eval_sub, eval_mul, eval_neg, hm] at h
  linear_combination h

/-- Translation symmetry of a truncated sequence: if the value of `S (m - 1)` at `δ` vanishes,
then the value of `S (n + m)` is minus the value of `S n` times the value of `S (m - 2)`. -/
theorem eval_S_add_of_eval_eq_zero {δ : R} {m : ℤ} (hm : (Chebyshev.S R (m - 1)).eval δ = 0)
    (n : ℤ) :
    (Chebyshev.S R (n + m)).eval δ =
      -((Chebyshev.S R (m - 2)).eval δ * (Chebyshev.S R n).eval δ) := by
  have h := congrArg (eval δ) (S_add (R := R) (m - 1) (n + 1))
  have e1 : m - 1 + (n + 1) = n + m := by ring
  have e2 : m - 1 - 1 = m - 2 := by ring
  have e3 : n + 1 - 1 = n := by ring
  rw [e1, e2, e3] at h
  simp only [eval_sub, eval_mul, hm] at h
  linear_combination h

section Domain

variable [IsDomain R]

/-- In a domain, for `q * q' = 1` and `q ^ 2 ≠ 1`, the value of `S n` at `q + q'` vanishes
exactly when `(q ^ 2) ^ (n + 1) = 1`. -/
theorem eval_S_eq_zero_iff {q q' : R} (h : q * q' = 1) (hq : q ^ 2 ≠ 1) (n : ℕ) :
    (Chebyshev.S R n).eval (q + q') = 0 ↔ (q ^ 2) ^ (n + 1) = 1 := by
  have hsub : q - q' ≠ 0 := by
    intro h0
    apply hq
    linear_combination q * h0 + h
  have hq0 : q ^ (n + 1) ≠ 0 := by
    apply pow_ne_zero
    rintro rfl
    simp at h
  have hpow : q ^ (n + 1) * q' ^ (n + 1) = 1 := by rw [← mul_pow, h, one_pow]
  have key := eval_S_mul_sub h n
  constructor
  · intro h0
    rw [h0, zero_mul] at key
    linear_combination -q ^ (n + 1) * key + hpow
  · intro h1
    have h2 : (Chebyshev.S R n).eval (q + q') * (q - q') = 0 := by
      rw [key]
      have h3 : q ^ (n + 1) * (q ^ (n + 1) - q' ^ (n + 1)) = 0 := by
        linear_combination h1 - hpow
      exact (mul_eq_zero.mp h3).resolve_left hq0
    exact (mul_eq_zero.mp h2).resolve_right hsub

/-- In a domain, if `q * q' = 1` and no positive power of `q ^ 2` is one, then no value of the
polynomials `S` at `q + q'` vanishes. -/
theorem eval_S_ne_zero {q q' : R} (h : q * q' = 1) (hq : ∀ k : ℕ, 0 < k → (q ^ 2) ^ k ≠ 1)
    (n : ℕ) : (Chebyshev.S R n).eval (q + q') ≠ 0 := by
  have h1 : q ^ 2 ≠ 1 := by simpa using hq 1 one_pos
  rw [Ne, eval_S_eq_zero_iff h h1]
  exact hq (n + 1) n.succ_pos

/-- In a domain, if `q * q' = 1` and `q ^ 2` is a primitive `m`-th root of unity with `2 ≤ m`,
then the value of `S n` at `q + q'` vanishes exactly when `m` divides `n + 1`. -/
theorem eval_S_eq_zero_iff_dvd {q q' : R} (h : q * q' = 1) {m : ℕ}
    (hm : IsPrimitiveRoot (q ^ 2) m) (h2 : 2 ≤ m) (n : ℕ) :
    (Chebyshev.S R n).eval (q + q') = 0 ↔ m ∣ n + 1 := by
  rw [eval_S_eq_zero_iff h (hm.ne_one (by omega)), hm.pow_eq_one_iff_dvd]

/-- In a domain, if `q * q' = 1` and `q ^ 2` is a primitive `m`-th root of unity with `2 ≤ m`,
then the values of `S n` at `q + q'` with `n + 1 < m` do not vanish. -/
theorem eval_S_ne_zero_of_lt {q q' : R} (h : q * q' = 1) {m : ℕ}
    (hm : IsPrimitiveRoot (q ^ 2) m) (h2 : 2 ≤ m) {n : ℕ} (hn : n + 1 < m) :
    (Chebyshev.S R n).eval (q + q') ≠ 0 := by
  rw [Ne, eval_S_eq_zero_iff_dvd h hm h2]
  exact Nat.not_dvd_of_pos_of_lt n.succ_pos hn

/-- In a domain, if `q * q' = 1` and `q ^ 2` is a primitive `m`-th root of unity with `2 ≤ m`,
then the value of `S (m - 1)` at `q + q'` vanishes. -/
theorem eval_S_pred_eq_zero {q q' : R} (h : q * q' = 1) {m : ℕ}
    (hm : IsPrimitiveRoot (q ^ 2) m) (h2 : 2 ≤ m) :
    (Chebyshev.S R ((m : ℤ) - 1)).eval (q + q') = 0 := by
  have e : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [e, eval_S_eq_zero_iff_dvd h hm h2]
  have : m - 1 + 1 = m := by omega
  rw [this]

/-- In a domain, if `q * q' = 1` and `q ^ 2` is a primitive `m`-th root of unity with `2 ≤ m`,
then the value of `S (m - 2)` at `q + q'` is `-q ^ m`, a square root of one. -/
theorem eval_S_sub_two_eq {q q' : R} (h : q * q' = 1) {m : ℕ}
    (hm : IsPrimitiveRoot (q ^ 2) m) (h2 : 2 ≤ m) :
    (Chebyshev.S R ((m : ℤ) - 2)).eval (q + q') = -q ^ m := by
  have hq1 : q ^ 2 ≠ 1 := hm.ne_one (by omega)
  have hsub : q - q' ≠ 0 := by
    intro h0
    apply hq1
    linear_combination q * h0 + h
  have e : ((m : ℤ) - 2) = ((m - 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub h2]
    simp
  have key := eval_S_mul_sub h (m - 2)
  have e2 : m - 2 + 1 = m - 1 := by omega
  rw [e2] at key
  have hqm : q ^ m * q ^ m = 1 := by
    have := hm.pow_eq_one
    rw [← this]
    ring
  have hq'm : q' ^ m = q ^ m := by
    have h3 : q ^ m * q' ^ m = 1 := by rw [← mul_pow, h, one_pow]
    have hu : q ^ m ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hqm
      exact zero_ne_one hqm
    have h4 : q ^ m * (q' ^ m - q ^ m) = 0 := by linear_combination h3 - hqm
    have := (mul_eq_zero.mp h4).resolve_left hu
    linear_combination this
  have hm1 : m - 1 + 1 = m := by omega
  have a1 : q ^ (m - 1) = q ^ m * q' := by
    have : q ^ m = q ^ (m - 1) * q := by rw [← pow_succ, hm1]
    rw [this]
    linear_combination -q ^ (m - 1) * h
  have a2 : q' ^ (m - 1) = q ^ m * q := by
    have : q' ^ m = q' ^ (m - 1) * q' := by rw [← pow_succ, hm1]
    rw [← hq'm, this]
    linear_combination -q' ^ (m - 1) * h
  rw [e]
  have h5 : ((Chebyshev.S R ((m - 2 : ℕ) : ℤ)).eval (q + q') + q ^ m) * (q - q') = 0 := by
    rw [add_mul, key, a1, a2]
    ring
  have := (mul_eq_zero.mp h5).resolve_right hsub
  linear_combination this

end Domain

/-! ### Factorisation at a root of unity -/

/-- The product rule for the two rescaled Chebyshev families:
`S a * C m = S (a + m) + S (a - m)`, for all integer indices. -/
theorem S_mul_C (a m : ℤ) :
    Chebyshev.S R a * Chebyshev.C R m = Chebyshev.S R (a + m) + Chebyshev.S R (a - m) := by
  induction m using Polynomial.Chebyshev.induct with
  | zero =>
    simp only [Chebyshev.C_zero, add_zero, sub_zero]
    ring
  | one =>
    have h := Chebyshev.S_add_one R a
    simp only [Chebyshev.C_one]
    linear_combination -h
  | add_two n ih1 ih2 =>
    have h1 := Chebyshev.C_add_two R (n : ℤ)
    have h2 := Chebyshev.S_add_two R (a + n)
    have h3 := Chebyshev.S_sub_two R (a - n)
    have e1 : a + ((n : ℤ) + 2) = a + n + 2 := by ring
    have e2 : a - ((n : ℤ) + 2) = a - n - 2 := by ring
    have e3 : a + ((n : ℤ) + 1) = a + n + 1 := by ring
    have e4 : a - ((n : ℤ) + 1) = a - n - 1 := by ring
    rw [e3, e4] at ih1
    rw [e1, e2]
    linear_combination Chebyshev.S R a * h1 + X * ih1 - ih2 - h2 - h3
  | neg_add_one n ih1 ih2 =>
    have h1 := Chebyshev.C_sub_one R (-(n : ℤ))
    have h2 := Chebyshev.S_sub_one R (a + -n)
    have h3 := Chebyshev.S_add_one R (a - -n)
    have e1 : a + (-(n : ℤ) - 1) = a + -n - 1 := by ring
    have e2 : a - (-(n : ℤ) - 1) = a - -n + 1 := by ring
    have e3 : a + (-(n : ℤ) + 1) = a + -n + 1 := by ring
    have e4 : a - (-(n : ℤ) + 1) = a - -n - 1 := by ring
    rw [e3, e4] at ih2
    rw [e1, e2]
    linear_combination Chebyshev.S R a * h1 + X * ih1 - ih2 - h2 - h3

/-- The polynomial `C m` is the difference `S m - S (m - 2)`. -/
theorem C_eq_S_sub_S (m : ℤ) :
    Chebyshev.C R m = Chebyshev.S R m - Chebyshev.S R (m - 2) := by
  have h := S_mul_C (R := R) 0 m
  have e : (0 : ℤ) - m = -m := by ring
  rw [Chebyshev.S_zero, one_mul, zero_add, e, Chebyshev.S_neg] at h
  linear_combination h

/-- The factorisation of the quantum integer `[m * (i + 1)]` as `[m]` times the quantum integer
`[i + 1]` formed with `q ^ m`, as an identity of polynomials:
`S (m * (i + 1) - 1) = S (m - 1) * (S i).comp (C m)`. -/
theorem S_mul_sub_one (m i : ℤ) :
    Chebyshev.S R (m * (i + 1) - 1) =
      Chebyshev.S R (m - 1) * (Chebyshev.S R i).comp (Chebyshev.C R m) := by
  induction i using Polynomial.Chebyshev.induct with
  | zero => simp
  | one =>
    have h := S_mul_C (R := R) (m - 1) m
    have e1 : m * ((1 : ℤ) + 1) - 1 = m - 1 + m := by ring
    have e2 : m - 1 - m = -1 := by ring
    rw [e2, Chebyshev.S_neg_one, add_zero] at h
    rw [e1, Chebyshev.S_one, X_comp, h]
  | add_two n ih1 ih2 =>
    have h := S_mul_C (R := R) (m * ((n : ℤ) + 1 + 1) - 1) m
    have e1 : m * ((n : ℤ) + 1 + 1) - 1 + m = m * ((n : ℤ) + 2 + 1) - 1 := by ring
    have e2 : m * ((n : ℤ) + 1 + 1) - 1 - m = m * ((n : ℤ) + 1) - 1 := by ring
    rw [e1, e2] at h
    have hc : (Chebyshev.S R ((n : ℤ) + 2)).comp (Chebyshev.C R m) =
        Chebyshev.C R m * (Chebyshev.S R ((n : ℤ) + 1)).comp (Chebyshev.C R m) -
          (Chebyshev.S R (n : ℤ)).comp (Chebyshev.C R m) := by
      rw [Chebyshev.S_add_two, sub_comp, mul_comp, X_comp]
    rw [hc]
    linear_combination -h + Chebyshev.C R m * ih1 - ih2
  | neg_add_one n ih1 ih2 =>
    have h := S_mul_C (R := R) (m * (-(n : ℤ) + 1) - 1) m
    have e1 : m * (-(n : ℤ) + 1) - 1 + m = m * (-(n : ℤ) + 1 + 1) - 1 := by ring
    have e2 : m * (-(n : ℤ) + 1) - 1 - m = m * (-(n : ℤ) - 1 + 1) - 1 := by ring
    rw [e1, e2] at h
    have hc : (Chebyshev.S R (-(n : ℤ) - 1)).comp (Chebyshev.C R m) =
        Chebyshev.C R m * (Chebyshev.S R (-(n : ℤ))).comp (Chebyshev.C R m) -
          (Chebyshev.S R (-(n : ℤ) + 1)).comp (Chebyshev.C R m) := by
      rw [Chebyshev.S_sub_one, sub_comp, mul_comp, X_comp]
    rw [hc]
    linear_combination -h + Chebyshev.C R m * ih1 - ih2

/-- The doubling case of `S_mul_sub_one`: `S (2 * m - 1) = S (m - 1) * C m`. -/
theorem S_two_mul_sub_one (m : ℤ) :
    Chebyshev.S R (2 * m - 1) = Chebyshev.S R (m - 1) * Chebyshev.C R m := by
  have h := S_mul_sub_one (R := R) m 1
  have e : m * ((1 : ℤ) + 1) - 1 = 2 * m - 1 := by ring
  rw [e, Chebyshev.S_one, X_comp] at h
  exact h

/-- For `q * q' = 1` the value of `C n` at `q + q'` is `q ^ n + q' ^ n`. -/
theorem eval_C_eq_pow_add_pow {q q' : R} (h : q * q' = 1) (n : ℕ) :
    (Chebyshev.C R n).eval (q + q') = q ^ n + q' ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, Chebyshev.C_zero, pow_zero, eval_ofNat]
    norm_num
  | one => simp
  | more n ih1 ih2 =>
    have hrec := congrArg (eval (q + q')) (Chebyshev.C_add_two R (n : ℤ))
    simp only [eval_sub, eval_mul, eval_X] at hrec
    push_cast at hrec ih2 ⊢
    rw [hrec, ih1, ih2]
    linear_combination (q ^ n + q' ^ n) * h

/-- If `η ^ 2 = 1` then the value of `S i` at `2 * η` is `(i + 1) * η ^ i`. -/
theorem eval_S_two_mul {η : R} (h : η ^ 2 = 1) (i : ℕ) :
    (Chebyshev.S R i).eval (2 * η) = (i + 1) * η ^ i := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n ih1 ih2 =>
    have hrec := eval_S_add_two (2 * η) (n : ℤ)
    push_cast at hrec ih2 ⊢
    rw [hrec, ih1, ih2]
    linear_combination ((n : R) + 1) * η ^ n * h

/-- For `q * q' = 1` and `(q ^ 2) ^ m = 1` the powers `q ^ m` and `q' ^ m` agree. -/
theorem pow_eq_pow_of_sq_pow_eq_one {q q' : R} (h : q * q' = 1) {m : ℕ}
    (hm : (q ^ 2) ^ m = 1) : q' ^ m = q ^ m := by
  have h1 : q ^ m * q' ^ m = 1 := by rw [← mul_pow, h, one_pow]
  have h2 : q ^ m * q ^ m = 1 := by rw [← hm]; ring
  linear_combination q ^ m * h1 - q' ^ m * h2

/-- For `q * q' = 1` and `(q ^ 2) ^ m = 1` the value of `C m` at `q + q'` is `2 * q ^ m`, twice
a square root of one. -/
theorem eval_C_eq_two_mul {q q' : R} (h : q * q' = 1) {m : ℕ} (hm : (q ^ 2) ^ m = 1) :
    (Chebyshev.C R m).eval (q + q') = 2 * q ^ m := by
  rw [eval_C_eq_pow_add_pow h, pow_eq_pow_of_sq_pow_eq_one h hm]
  ring

/-- For `q * q' = 1` and `(q ^ 2) ^ m = 1` the value at `q + q'` of the second factor of
`S_mul_sub_one` is `(i + 1) * (q ^ m) ^ i`. -/
theorem eval_S_comp_C {q q' : R} (h : q * q' = 1) {m : ℕ} (hm : (q ^ 2) ^ m = 1) (i : ℕ) :
    ((Chebyshev.S R i).comp (Chebyshev.C R m)).eval (q + q') = (i + 1) * (q ^ m) ^ i := by
  have h2 : (q ^ m) ^ 2 = 1 := by rw [← hm]; ring
  rw [eval_comp, eval_C_eq_two_mul h hm, eval_S_two_mul h2]

/-- In characteristic zero, for `q * q' = 1` and `(q ^ 2) ^ m = 1`, the second factor of
`S_mul_sub_one` does not vanish at `q + q'`. -/
theorem eval_S_comp_C_ne_zero [CharZero R] {q q' : R} (h : q * q' = 1) {m : ℕ}
    (hm : (q ^ 2) ^ m = 1) (i : ℕ) :
    ((Chebyshev.S R i).comp (Chebyshev.C R m)).eval (q + q') ≠ 0 := by
  rw [eval_S_comp_C h hm]
  intro h0
  have h2 : (q ^ m) ^ i * (q ^ m) ^ i = 1 := by
    have : (q ^ m) ^ i * (q ^ m) ^ i = ((q ^ 2) ^ m) ^ i := by ring
    rw [this, hm, one_pow]
  have h3 : ((i : R) + 1) = 0 := by
    linear_combination (q ^ m) ^ i * h0 - ((i : R) + 1) * h2
  exact Nat.cast_add_one_ne_zero i h3

/-- In characteristic zero the polynomials `S n` with `n` a natural number are nonzero. -/
theorem S_ne_zero [CharZero R] (n : ℕ) : Chebyshev.S R n ≠ 0 := by
  intro h0
  have h := Chebyshev.S_eval_two (R := R) (n : ℤ)
  rw [h0, eval_zero] at h
  have h1 : ((n : R) + 1) = 0 := by
    rw [h]
    push_cast
    ring
  exact Nat.cast_add_one_ne_zero n h1

section DomainCharZero

variable [IsDomain R] [CharZero R]

/-- Over a domain of characteristic zero, for `q * q' = 1`, `(q ^ 2) ^ m = 1` and `0 < m`, the
polynomial `S (m * (i + 1) - 1)` vanishes at `q + q'` to the same order as `S (m - 1)`. -/
theorem rootMultiplicity_S_mul_sub_one {q q' : R} (h : q * q' = 1) {m : ℕ}
    (hm : (q ^ 2) ^ m = 1) (i : ℕ) :
    rootMultiplicity (q + q') (Chebyshev.S R ((m : ℤ) * (i + 1) - 1)) =
      rootMultiplicity (q + q') (Chebyshev.S R ((m : ℤ) - 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  have hne : Chebyshev.S R ((m : ℤ) * (i + 1) - 1) ≠ 0 := by
    have e : (m : ℤ) * (i + 1) - 1 = ((m * (i + 1) - 1 : ℕ) : ℤ) := by
      have : 1 ≤ m * (i + 1) := Nat.mul_pos hpos i.succ_pos
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [e]
    exact S_ne_zero _
  have hfac := S_mul_sub_one (R := R) (m : ℤ) (i : ℤ)
  rw [hfac] at hne ⊢
  rw [rootMultiplicity_mul hne,
    rootMultiplicity_eq_zero (p := (Chebyshev.S R (i : ℤ)).comp (Chebyshev.C R (m : ℤ)))
      (eval_S_comp_C_ne_zero h hm i), add_zero]

/-- Over a domain of characteristic zero in which `q ^ 2` is a primitive `m`-th root of unity,
`2 ≤ m` and `q * q' = 1`, the polynomials `S (n + m)` and `S n` vanish to the same order at
`q + q'`. In terms of quantum integers: `[n + 1 + m]` and `[n + 1]` have the same order of
vanishing at this root of unity. -/
theorem rootMultiplicity_S_add {q q' : R} (h : q * q' = 1) {m : ℕ}
    (hm : IsPrimitiveRoot (q ^ 2) m) (h2 : 2 ≤ m) (n : ℕ) :
    rootMultiplicity (q + q') (Chebyshev.S R ((n : ℤ) + m)) =
      rootMultiplicity (q + q') (Chebyshev.S R (n : ℤ)) := by
  by_cases hd : m ∣ n + 1
  · obtain ⟨c, hc⟩ := hd
    obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := by
      rcases c with _ | i
      · simp at hc
      · exact ⟨i, rfl⟩
    have e1 : (n : ℤ) = (m : ℤ) * ((i : ℤ) + 1) - 1 := by
      have : ((n + 1 : ℕ) : ℤ) = ((m * (i + 1) : ℕ) : ℤ) := by rw [hc]
      push_cast at this
      linear_combination this
    have e2 : (n : ℤ) + m = (m : ℤ) * (((i + 1 : ℕ) : ℤ) + 1) - 1 := by
      push_cast
      linear_combination e1
    rw [e2, rootMultiplicity_S_mul_sub_one h hm.pow_eq_one (i + 1), e1,
      rootMultiplicity_S_mul_sub_one h hm.pow_eq_one i]
  · have hd' : ¬ m ∣ n + m + 1 := by
      intro hdiv
      apply hd
      have : n + m + 1 = n + 1 + m := by ring
      rw [this] at hdiv
      exact (Nat.dvd_add_left (dvd_refl m)).mp hdiv
    have r1 : ¬ IsRoot (Chebyshev.S R (n : ℤ)) (q + q') := by
      rw [IsRoot, eval_S_eq_zero_iff_dvd h hm h2]
      exact hd
    have r2 : ¬ IsRoot (Chebyshev.S R ((n : ℤ) + m)) (q + q') := by
      have e : (n : ℤ) + m = ((n + m : ℕ) : ℤ) := by push_cast; ring
      rw [e, IsRoot, eval_S_eq_zero_iff_dvd h hm h2]
      exact hd'
    rw [rootMultiplicity_eq_zero r1, rootMultiplicity_eq_zero r2]

end DomainCharZero

end QuantumInteger
end TemperleyLiebB
