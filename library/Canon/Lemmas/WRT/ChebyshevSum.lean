/-
Sums of products of Chebyshev polynomials at roots of unity: the algebra behind the Kirby colour.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Chebyshev sums at roots of unity

The Chebyshev polynomials `S_n` (Mathlib's `Polynomial.Chebyshev.S`: `S_0 = 1`, `S_1 = X`,
`S_{n+2} = X S_{n+1} - S_n`) satisfy `S_n(x + x⁻¹) (x - x⁻¹) = x^(n+1) - x^(-(n+1))`.  This file
derives from it the two sums that make the Kirby colour work at a primitive `4r`-th root of
unity `A`:

* `WRT.sum_eval_S_mul_eval_S_eq_zero`: for `1 ≤ j ≤ r - 2`,
  `∑_{i < r-1} S_i(-A² - A⁻²) S_i(-A^(2j+2) - A^(-2j-2)) = 0`;
* `WRT.sq_mul_sum_eval_S_sq`: `(A² - A⁻²)² ∑_{i < r-1} S_i(-A² - A⁻²)² = -2r`.

Nothing here mentions links or skein modules.
-/

open Polynomial Finset

namespace WRT

variable {R : Type*} [CommRing R]

/-- `S_n(x + y) (x - y) = x^(n+1) - y^(n+1)` when `x y = 1`. -/
theorem eval_S_mul_sub {x y : R} (h : x * y = 1) (n : ℕ) :
    (Chebyshev.S R n).eval (x + y) * (x - y) = x ^ (n + 1) - y ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Chebyshev.S_one, eval_X]
    ring
  | more n ih0 ih1 =>
    have hS : Chebyshev.S R ((n + 2 : ℕ) : ℤ) =
        X * Chebyshev.S R ((n + 1 : ℕ) : ℤ) - Chebyshev.S R (n : ℤ) := by
      push_cast
      exact Chebyshev.S_add_two R n
    rw [hS, eval_sub, eval_mul, eval_X, sub_mul, mul_assoc, ih1, ih0]
    linear_combination (x ^ (n + 1) - y ^ (n + 1)) * h

/-- A telescoping sum: `(z - 1) ∑_{i < n} (z^(i+1) + z'^(i+1)) = z^(n+1) - z - z'^n + 1` when
`z z' = 1`. -/
theorem sub_one_mul_sum_pow_add_pow {z z' : R} (h : z * z' = 1) (n : ℕ) :
    (z - 1) * ∑ i ∈ range n, (z ^ (i + 1) + z' ^ (i + 1)) = z ^ (n + 1) - z - z' ^ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    linear_combination z' ^ n * h

/-- If `z z' = 1`, `z ≠ 1` and `z ^ r = e` with `e² = 1`, then
`∑_{i < r-1} (z^(i+1) + z'^(i+1)) = -(1 + e)`. -/
theorem sum_pow_add_pow_of_pow_eq [IsDomain R] {z z' e : R} (h : z * z' = 1) (hz : z ≠ 1)
    {r : ℕ} (hr : 1 ≤ r) (he : z ^ r = e) (hee : e * e = 1) :
    ∑ i ∈ range (r - 1), (z ^ (i + 1) + z' ^ (i + 1)) = -(1 + e) := by
  have h1 := sub_one_mul_sum_pow_add_pow h (r - 1)
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  rw [hr1, he] at h1
  have h2 : z' ^ r = e := by
    have : z' ^ r * (z ^ r * e) = e := by
      rw [← mul_assoc, ← mul_pow, mul_comm z' z, h, one_pow, one_mul]
    rwa [he, hee, mul_one] at this
  have h3 : z' ^ (r - 1) = e * z := by
    have : z' ^ (r - 1) * (z' * z) = e * z := by
      rw [← mul_assoc, ← pow_succ, hr1, h2]
    rwa [mul_comm z' z, h, mul_one] at this
  rw [h3] at h1
  have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz
  apply mul_left_cancel₀ hz'
  rw [h1]
  ring

/-- The sum of products of Chebyshev polynomials at `x + y` and `u + v`, for `x y = 1` and
`u v = 1`, in terms of powers. -/
theorem mul_mul_sum_eval_S_mul_eval_S {x y u v : R} (hxy : x * y = 1) (huv : u * v = 1) (n : ℕ) :
    (x - y) * (u - v) * ∑ i ∈ range n,
        (Chebyshev.S R i).eval (x + y) * (Chebyshev.S R i).eval (u + v) =
      ∑ i ∈ range n, ((x * u) ^ (i + 1) + (y * v) ^ (i + 1)) -
        ∑ i ∈ range n, ((x * v) ^ (i + 1) + (y * u) ^ (i + 1)) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h1 := eval_S_mul_sub hxy i
  have h2 := eval_S_mul_sub huv i
  calc (x - y) * (u - v) * ((Chebyshev.S R i).eval (x + y) * (Chebyshev.S R i).eval (u + v))
      = ((Chebyshev.S R i).eval (x + y) * (x - y)) *
          ((Chebyshev.S R i).eval (u + v) * (u - v)) := by ring
    _ = (x ^ (i + 1) - y ^ (i + 1)) * (u ^ (i + 1) - v ^ (i + 1)) := by rw [h1, h2]
    _ = _ := by ring

section RootOfUnity

variable [IsDomain R] {A B : R} {r : ℕ}

/-- For a primitive `4r`-th root of unity `A`, `A ^ (2 r) = -1`. -/
theorem pow_two_mul_eq_neg_one (hA : IsPrimitiveRoot A (4 * r)) (hr : r ≠ 0) :
    A ^ (2 * r) = -1 :=
  (hA.pow (by omega) (by ring : 4 * r = 2 * r * 2)).eq_neg_one_of_two_right

omit [IsDomain R] in
/-- For a primitive `4r`-th root of unity `A` and `0 < k < 4r`, `A ^ k ≠ 1`. -/
theorem pow_ne_one_of_lt (hA : IsPrimitiveRoot A (4 * r)) {k : ℕ} (hk : 0 < k)
    (hk' : k < 4 * r) : A ^ k ≠ 1 :=
  hA.pow_ne_one_of_pos_of_lt hk.ne' hk'

/-- The inverse of a primitive `4r`-th root of unity satisfies `B ^ (2 r) = -1` as well. -/
theorem inv_pow_two_mul_eq_neg_one (hA : IsPrimitiveRoot A (4 * r)) (hr : r ≠ 0)
    (hAB : A * B = 1) : B ^ (2 * r) = -1 := by
  have h1 := pow_two_mul_eq_neg_one hA hr
  have h2 : (A * B) ^ (2 * r) = 1 := by rw [hAB, one_pow]
  rw [mul_pow, h1] at h2
  linear_combination -h2

omit [IsDomain R] in
/-- The inverse of a primitive `4r`-th root of unity has no power `B ^ k = 1` with
`0 < k < 4r`. -/
theorem inv_pow_ne_one_of_lt (hA : IsPrimitiveRoot A (4 * r)) (hAB : A * B = 1) {k : ℕ}
    (hk : 0 < k) (hk' : k < 4 * r) : B ^ k ≠ 1 := by
  intro h
  apply pow_ne_one_of_lt hA hk hk'
  have h2 : (A * B) ^ k = 1 := by rw [hAB, one_pow]
  rwa [mul_pow, h, mul_one] at h2

/-- **Killing property.**  Let `A` be a primitive `4r`-th root of unity with inverse `B` and let
`1 ≤ j ≤ r - 2`.  Then `∑_{i < r-1} S_i(-A² - B²) S_i(-A^(2j+2) - B^(2j+2)) = 0`. -/
theorem sum_eval_S_mul_eval_S_eq_zero (hA : IsPrimitiveRoot A (4 * r)) (hAB : A * B = 1)
    {j : ℕ} (hj : 1 ≤ j) (hjr : j + 2 ≤ r) :
    ∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) *
        (Chebyshev.S R i).eval (-A ^ (2 * j + 2) - B ^ (2 * j + 2)) = 0 := by
  have hr : r ≠ 0 := by omega
  have hAr := pow_two_mul_eq_neg_one hA hr
  have hBr := inv_pow_two_mul_eq_neg_one hA hr hAB
  have hAB' : ∀ k : ℕ, A ^ k * B ^ k = 1 := fun k => by rw [← mul_pow, hAB, one_pow]
  have hxy : (-A ^ 2) * (-B ^ 2) = 1 := by linear_combination hAB' 2
  have huv : (-A ^ (2 * j + 2)) * (-B ^ (2 * j + 2)) = 1 := by
    linear_combination hAB' (2 * j + 2)
  have key := mul_mul_sum_eval_S_mul_eval_S hxy huv (r - 1)
  -- the four products
  have e1 : (-A ^ 2) * (-A ^ (2 * j + 2)) = A ^ (2 * j + 4) := by ring
  have e2 : (-B ^ 2) * (-B ^ (2 * j + 2)) = B ^ (2 * j + 4) := by ring
  have e3 : (-A ^ 2) * (-B ^ (2 * j + 2)) = B ^ (2 * j) := by
    have : A ^ 2 * B ^ (2 * j + 2) = B ^ (2 * j) := by
      rw [pow_add B (2 * j) 2, mul_left_comm, hAB' 2, mul_one]
    linear_combination this
  have e4 : (-B ^ 2) * (-A ^ (2 * j + 2)) = A ^ (2 * j) := by
    have : B ^ 2 * A ^ (2 * j + 2) = A ^ (2 * j) := by
      rw [pow_add A (2 * j) 2, mul_left_comm, mul_comm (B ^ 2), hAB' 2, mul_one]
    linear_combination this
  rw [e1, e2, e3, e4] at key
  have hz1 : A ^ (2 * j + 4) * B ^ (2 * j + 4) = 1 := hAB' _
  have hz2 : B ^ (2 * j) * A ^ (2 * j) = 1 := by rw [mul_comm]; exact hAB' _
  have hne1 : A ^ (2 * j + 4) ≠ 1 := pow_ne_one_of_lt hA (by omega) (by omega)
  have hne2 : B ^ (2 * j) ≠ 1 := inv_pow_ne_one_of_lt hA hAB (by omega) (by omega)
  have hp1 : (A ^ (2 * j + 4)) ^ r = (-1) ^ j := by
    rw [← pow_mul, show (2 * j + 4) * r = 2 * r * (j + 2) by ring, pow_mul, hAr]
    rw [pow_add]; norm_num
  have hp2 : (B ^ (2 * j)) ^ r = (-1) ^ j := by
    rw [← pow_mul, show 2 * j * r = 2 * r * j by ring, pow_mul, hBr]
  have hee : ((-1 : R) ^ j) * (-1) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have s1 := sum_pow_add_pow_of_pow_eq hz1 hne1 (by omega : 1 ≤ r) hp1 hee
  have s2 := sum_pow_add_pow_of_pow_eq hz2 hne2 (by omega : 1 ≤ r) hp2 hee
  rw [s1, s2, sub_self] at key
  have hx : (-A ^ 2) - (-B ^ 2) ≠ 0 := by
    intro h
    have h4 : A ^ 4 = 1 := by
      have : A ^ 2 = B ^ 2 := by linear_combination -h
      calc A ^ 4 = A ^ 2 * A ^ 2 := by ring
        _ = A ^ 2 * B ^ 2 := by rw [← this]
        _ = 1 := hAB' 2
    exact pow_ne_one_of_lt hA (by norm_num) (by omega) h4
  have hu : (-A ^ (2 * j + 2)) - (-B ^ (2 * j + 2)) ≠ 0 := by
    intro h
    have h4 : A ^ (4 * j + 4) = 1 := by
      have : A ^ (2 * j + 2) = B ^ (2 * j + 2) := by linear_combination -h
      calc A ^ (4 * j + 4) = A ^ (2 * j + 2) * A ^ (2 * j + 2) := by ring
        _ = A ^ (2 * j + 2) * B ^ (2 * j + 2) := by rw [← this]
        _ = 1 := hAB' _
    exact pow_ne_one_of_lt hA (by omega) (by omega) h4
  have hprod := mul_ne_zero hx hu
  have hfin := (mul_eq_zero.1 key).resolve_left hprod
  simpa [sub_eq_add_neg] using hfin

/-- **Value on the unknot.**  Let `A` be a primitive `4r`-th root of unity with inverse `B`,
`r ≥ 2`.  Then `(A² - B²)² ∑_{i < r-1} S_i(-A² - B²)² = -2r`. -/
theorem sq_mul_sum_eval_S_sq (hA : IsPrimitiveRoot A (4 * r)) (hAB : A * B = 1) (hr : 2 ≤ r) :
    (A ^ 2 - B ^ 2) ^ 2 * ∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) ^ 2 =
      -2 * (r : R) := by
  have hr0 : r ≠ 0 := by omega
  have hAr := pow_two_mul_eq_neg_one hA hr0
  have hAB' : ∀ k : ℕ, A ^ k * B ^ k = 1 := fun k => by rw [← mul_pow, hAB, one_pow]
  have hxy : (-A ^ 2) * (-B ^ 2) = 1 := by linear_combination hAB' 2
  have key := mul_mul_sum_eval_S_mul_eval_S hxy hxy (r - 1)
  have e1 : (-A ^ 2) * (-A ^ 2) = A ^ 4 := by ring
  have e2 : (-B ^ 2) * (-B ^ 2) = B ^ 4 := by ring
  have e3 : (-B ^ 2) * (-A ^ 2) = 1 := by linear_combination hAB' 2
  rw [e1, e2, hxy, e3] at key
  have hz1 : A ^ 4 * B ^ 4 = 1 := hAB' _
  have hne1 : A ^ 4 ≠ 1 := pow_ne_one_of_lt hA (by norm_num) (by omega)
  have hp1 : (A ^ 4) ^ r = 1 := by
    rw [← pow_mul, show 4 * r = 2 * r * 2 by ring, pow_mul, hAr]; norm_num
  have s1 := sum_pow_add_pow_of_pow_eq hz1 hne1 (by omega : 1 ≤ r) hp1 (one_mul 1)
  rw [s1] at key
  have s2 : ∑ i ∈ range (r - 1), ((1 : R) ^ (i + 1) + 1 ^ (i + 1)) = 2 * ((r : R) - 1) := by
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast; ring
  rw [s2] at key
  have hsq : ∀ i : ℕ, (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) ^ 2 =
      (Chebyshev.S R i).eval (-A ^ 2 + -B ^ 2) * (Chebyshev.S R i).eval (-A ^ 2 + -B ^ 2) := by
    intro i; rw [sq, sub_eq_add_neg]
  simp only [hsq]
  linear_combination key

end RootOfUnity

end WRT
