/-
The product of the two twisted sums of squares of Chebyshev values at a primitive `4r`-th root of
unity.
-/
import Canon.Lemmas.WRT.ChebyshevSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Twisted sums of squares of Chebyshev values

Let `A` be a primitive `4r`-th root of unity with inverse `B`, `r ≥ 2`, and let `S_i` be the value
of the `i`-th Chebyshev polynomial at `-A² - B²`, for `i < r - 1`.  The twist acts on the `i`-th
Chebyshev polynomial by the scalar `(-1)^i A^(i(i+2))`, and the two twisted sums
`∑ S_i² (-1)^i A^(i(i+2))` and `∑ S_i² (-1)^i B^(i(i+2))` are the values of the Kirby colour on
the unknots with framing `+1` and `-1`.

* `WRT.twistedSum_mul_twistedSum`: the product of the two twisted sums is the untwisted sum
  `∑ S_i²`; since `(A² - B²)² ∑ S_i² = -2r`, both twisted sums are non-zero.
* `WRT.twistedSum_mul_twistedSum_units`: the same for a unit `A` of a field.

The proof writes each twisted sum as a quadratic Gauss sum over a period `2r`, with `a = -A`:
`(a² - b²)² (∑ S_i² a^(i(i+2))) a⁵ = (1 - a⁴) ∑_{n < 2r} a^(n²)`
(`WRT.sq_mul_twistedSum_mul`), and the product of the Gauss sums of `a` and of its inverse is
`2r` (`WRT.sum_pow_sq_mul_sum_pow_sq`).  Nothing here mentions links or skein modules.
-/

open Polynomial Finset

namespace WRT

section Periodic

variable {M : Type*} [AddCommGroup M]

/-- A sum over one period of a periodic function on the natural numbers does not change when the
function is shifted. -/
theorem sum_range_add_of_forall_add_eq (P : ℕ → M) (N : ℕ) (hP : ∀ n, P (n + N) = P n) (k : ℕ) :
    ∑ n ∈ range N, P (n + k) = ∑ n ∈ range N, P n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun n => P (n + k)) N
    have h2 := sum_range_succ' (fun n => P (n + k)) N
    have h3 : P (N + k) = P (0 + k) := by
      rw [add_comm N k, hP, zero_add]
    rw [h1, h3] at h2
    have h4 : ∑ n ∈ range N, P (n + (k + 1)) = ∑ n ∈ range N, P (n + 1 + k) :=
      sum_congr rfl fun n _ => by rw [add_right_comm, add_assoc]
    rw [h4]
    exact (add_right_cancel h2).symm

end Periodic

section Gauss

variable {R : Type*} [CommRing R] [IsDomain R] {a b : R} {r : ℕ}

omit [IsDomain R] in
/-- The quadratic exponent is periodic: `a ^ ((n + 2r)²) = a ^ (n²)` when `a ^ (2r) = -1`. -/
theorem pow_sq_add_two_mul (ha : a ^ (2 * r) = -1) (n : ℕ) :
    a ^ ((n + 2 * r) ^ 2) = a ^ (n ^ 2) := by
  have h4 : a ^ (4 * r) = 1 := by
    rw [show 4 * r = 2 * r * 2 by ring, pow_mul, ha]; norm_num
  rw [show (n + 2 * r) ^ 2 = n ^ 2 + 4 * r * (n + r) by ring, pow_add, pow_mul, h4, one_pow,
    mul_one]

/-- The product of the quadratic Gauss sum `∑_{n < 2r} a ^ (n²)` and the same sum for the inverse
`b` of `a` is `2r`, when `a ^ (2r) = -1` and `a ^ (2m) ≠ 1` for `0 < m < 2r`. -/
theorem sum_pow_sq_mul_sum_pow_sq (hab : a * b = 1) (ha : a ^ (2 * r) = -1)
    (hne : ∀ m : ℕ, 0 < m → m < 2 * r → a ^ (2 * m) ≠ 1) :
    (∑ m ∈ range (2 * r), a ^ (m ^ 2)) * (∑ n ∈ range (2 * r), b ^ (n ^ 2)) = 2 * (r : R) := by
  have hab' : ∀ k : ℕ, a ^ k * b ^ k = 1 := fun k => by rw [← mul_pow, hab, one_pow]
  rw [sum_mul_sum, sum_comm]
  have step : ∀ n ∈ range (2 * r), ∑ m ∈ range (2 * r), a ^ (m ^ 2) * b ^ (n ^ 2) =
      ∑ m ∈ range (2 * r), a ^ (m ^ 2) * (a ^ (2 * m)) ^ n := by
    intro n _
    rw [← sum_range_add_of_forall_add_eq (fun m => a ^ (m ^ 2) * b ^ (n ^ 2)) (2 * r)
      (fun m => by simp only [pow_sq_add_two_mul ha]) n]
    refine sum_congr rfl fun m _ => ?_
    rw [show (m + n) ^ 2 = m ^ 2 + 2 * m * n + n ^ 2 by ring, pow_add, pow_add, pow_mul, mul_assoc,
      hab', mul_one]
  rw [sum_congr rfl step, sum_comm]
  have inner : ∀ m ∈ range (2 * r), ∑ n ∈ range (2 * r), a ^ (m ^ 2) * (a ^ (2 * m)) ^ n =
      if m = 0 then 2 * (r : R) else 0 := by
    intro m hm
    rw [← mul_sum]
    split_ifs with h0
    · subst h0
      simp
    · have hx : a ^ (2 * m) ≠ 1 := hne m (Nat.pos_of_ne_zero h0) (mem_range.mp hm)
      have hx2 : (a ^ (2 * m)) ^ (2 * r) = 1 := by
        rw [← pow_mul, show 2 * m * (2 * r) = 2 * r * (2 * m) by ring, pow_mul, ha, pow_mul]
        norm_num
      have hg := mul_geom_sum (a ^ (2 * m)) (2 * r)
      rw [hx2, sub_self] at hg
      rcases mul_eq_zero.mp hg with h | h
      · exact absurd (sub_eq_zero.mp h) hx
      · rw [h, mul_zero]
  rw [sum_congr rfl inner, sum_ite_eq' (range (2 * r)) 0 (fun _ => 2 * (r : R))]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [if_pos (mem_range.mpr (by omega))]

/-- Folding a sum over a period `2r`: if `g 0 = 0`, `g r = 0` and `g (k + 2 j) = g k` whenever
`k + j = r`, then `∑_{n < 2r} g n = 2 ∑_{i < r-1} g (i + 1)`. -/
theorem sum_range_two_mul_eq_two_mul_sum {M : Type*} [AddCommGroup M] (g : ℕ → M) {r : ℕ}
    (hr : 1 ≤ r) (h0 : g 0 = 0) (hmid : g r = 0)
    (hsymm : ∀ k j : ℕ, k + j = r → g (r + j) = g k) :
    ∑ n ∈ range (2 * r), g n = ∑ i ∈ range (r - 1), g (i + 1) + ∑ i ∈ range (r - 1), g (i + 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [two_mul, sum_range_add, sum_range_succ' g s, h0, add_zero,
    sum_range_succ' (fun x => g (s + 1 + x)) s, add_zero, hmid, add_zero, Nat.add_sub_cancel]
  congr 1
  rw [← sum_range_reflect (fun i => g (i + 1)) s]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < s := mem_range.mp hi
  rw [hsymm (s - 1 - i + 1) (i + 1) (by omega)]

/-- The twisted sum of squares of Chebyshev values as a quadratic Gauss sum: for `a b = 1`,
`a ^ (2r) = -1` and `a ^ (2m) ≠ 1` for `0 < m < 2r`,
`(a² - b²)² (∑_{i < r-1} S_i(-a² - b²)² a ^ (i (i + 2))) a⁵ = (1 - a⁴) ∑_{n < 2r} a ^ (n²)`. -/
theorem sq_mul_twistedSum_mul (hab : a * b = 1) (ha : a ^ (2 * r) = -1)
    (hne : ∀ m : ℕ, 0 < m → m < 2 * r → a ^ (2 * m) ≠ 1) (hr : 1 ≤ r) :
    (a ^ 2 - b ^ 2) ^ 2 *
        (∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) ^ 2 * a ^ (i * (i + 2))) *
        a ^ 5 =
      (1 - a ^ 4) * ∑ n ∈ range (2 * r), a ^ (n ^ 2) := by
  have hab' : ∀ k : ℕ, a ^ k * b ^ k = 1 := fun k => by rw [← mul_pow, hab, one_pow]
  have h4 : a ^ (4 * r) = 1 := by
    rw [show 4 * r = 2 * r * 2 by ring, pow_mul, ha]; norm_num
  have hb4 : b ^ (4 * r) = 1 := by
    have := hab' (4 * r)
    rwa [h4, one_mul] at this
  have h2 : (2 : R) ≠ 0 := by
    intro h
    apply hne r (by omega) (by omega)
    rw [ha]
    linear_combination -h
  set G := ∑ n ∈ range (2 * r), a ^ (n ^ 2) with hG
  -- the summand of the folded Gauss sum
  obtain ⟨g, hg⟩ : ∃ g : ℕ → R, ∀ n, g n = (a ^ (4 * n) + b ^ (4 * n) - 2) * a ^ (n ^ 2) :=
    ⟨fun n => (a ^ (4 * n) + b ^ (4 * n) - 2) * a ^ (n ^ 2), fun _ => rfl⟩
  -- the full sum of the terms
  have hfull : (∑ n ∈ range (2 * r), g n) * a ^ 4 = (2 - 2 * a ^ 4) * G := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have e1 : ∀ n : ℕ, g n * a ^ 4 =
        a ^ ((n + 2) ^ 2) + a ^ ((n + 2 * s) ^ 2) - 2 * a ^ 4 * a ^ (n ^ 2) := by
      intro n
      have p1 : a ^ ((n + 2) ^ 2) = a ^ (4 * n) * a ^ (n ^ 2) * a ^ 4 := by
        rw [show (n + 2) ^ 2 = 4 * n + n ^ 2 + 4 by ring, pow_add, pow_add]
      have p2 : a ^ ((n + 2 * s) ^ 2) = b ^ (4 * n) * a ^ (n ^ 2) * a ^ 4 := by
        have q : a ^ ((n + 2 * s) ^ 2) * a ^ (4 * n) = a ^ (n ^ 2) * a ^ 4 := by
          have : (n + 2 * s) ^ 2 + 4 * n + 4 * (s + 1) = n ^ 2 + 4 + 4 * (s + 1) * (n + s) := by
            ring
          have e1 : a ^ ((n + 2 * s) ^ 2 + 4 * n + 4 * (s + 1)) =
              a ^ ((n + 2 * s) ^ 2) * a ^ (4 * n) := by
            rw [pow_add, pow_add, h4, mul_one]
          have e2 : a ^ (n ^ 2 + 4 + 4 * (s + 1) * (n + s)) = a ^ (n ^ 2) * a ^ 4 := by
            rw [pow_add, pow_add, pow_mul, h4, one_pow, mul_one]
          rw [← e1, this, e2]
        calc a ^ ((n + 2 * s) ^ 2) = a ^ ((n + 2 * s) ^ 2) * (a ^ (4 * n) * b ^ (4 * n)) := by
              rw [hab', mul_one]
          _ = a ^ ((n + 2 * s) ^ 2) * a ^ (4 * n) * b ^ (4 * n) := by ring
          _ = b ^ (4 * n) * a ^ (n ^ 2) * a ^ 4 := by rw [q]; ring
      rw [p1, p2, hg]
      ring
    rw [sum_mul, sum_congr rfl fun n _ => e1 n, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have hper : ∀ n, a ^ ((n + 2 * (s + 1)) ^ 2) = a ^ (n ^ 2) := pow_sq_add_two_mul ha
    rw [sum_range_add_of_forall_add_eq (fun n => a ^ (n ^ 2)) (2 * (s + 1)) hper 2,
      sum_range_add_of_forall_add_eq (fun n => a ^ (n ^ 2)) (2 * (s + 1)) hper (2 * s)]
    ring
  -- folding
  have hfold := sum_range_two_mul_eq_two_mul_sum g hr
    (by rw [hg]; simp; ring)
    (by rw [hg, h4, hb4]; ring)
    (by
      intro k j hkj
      subst hkj
      have a1 : a ^ (4 * (k + j + j)) = a ^ (4 * j) := by
        rw [show 4 * (k + j + j) = 4 * (k + j) + 4 * j by ring, pow_add, h4, one_mul]
      have b1 : b ^ (4 * (k + j + j)) = b ^ (4 * j) := by
        rw [show 4 * (k + j + j) = 4 * (k + j) + 4 * j by ring, pow_add, hb4, one_mul]
      have a2 : a ^ (4 * k) = b ^ (4 * j) := by
        have : a ^ (4 * k) * a ^ (4 * j) = 1 := by
          rw [← pow_add, show 4 * k + 4 * j = 4 * (k + j) by ring, h4]
        calc a ^ (4 * k) = a ^ (4 * k) * (a ^ (4 * j) * b ^ (4 * j)) := by rw [hab', mul_one]
          _ = a ^ (4 * k) * a ^ (4 * j) * b ^ (4 * j) := by ring
          _ = b ^ (4 * j) := by rw [this, one_mul]
      have b2 : b ^ (4 * k) = a ^ (4 * j) := by
        have : b ^ (4 * k) * b ^ (4 * j) = 1 := by
          rw [← pow_add, show 4 * k + 4 * j = 4 * (k + j) by ring, hb4]
        calc b ^ (4 * k) = b ^ (4 * k) * (a ^ (4 * j) * b ^ (4 * j)) := by rw [hab', mul_one]
          _ = b ^ (4 * k) * b ^ (4 * j) * a ^ (4 * j) := by ring
          _ = a ^ (4 * j) := by rw [this, one_mul]
      have c1 : a ^ ((k + j + j) ^ 2) = a ^ (k ^ 2) := by
        rw [show (k + j + j) ^ 2 = k ^ 2 + 4 * (k + j) * j by ring, pow_add, pow_mul, h4, one_pow,
          mul_one]
      rw [hg, hg, a1, b1, a2, b2, c1]
      ring)
  -- the terms are the summands of the twisted sum
  have hxy : (-a ^ 2) * (-b ^ 2) = 1 := by linear_combination hab' 2
  have hterm : ∀ i : ℕ, g (i + 1) =
      (a ^ 2 - b ^ 2) ^ 2 * ((Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) ^ 2 * a ^ (i * (i + 2))) * a := by
    intro i
    have hS := eval_S_mul_sub hxy i
    have e : (-a ^ 2 + -b ^ 2 : R) = -a ^ 2 - b ^ 2 := by ring
    rw [e] at hS
    have hsq : (Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) ^ 2 * (a ^ 2 - b ^ 2) ^ 2 =
        a ^ (4 * (i + 1)) + b ^ (4 * (i + 1)) - 2 := by
      have : (Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) ^ 2 * (a ^ 2 - b ^ 2) ^ 2 =
          ((Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) * (-a ^ 2 - -b ^ 2)) ^ 2 := by ring
      rw [this, hS]
      have h1 : ((-a ^ 2) ^ (i + 1)) ^ 2 = a ^ (4 * (i + 1)) := by
        rw [← pow_mul, show 4 * (i + 1) = 2 * ((i + 1) * 2) by ring, pow_mul a 2]
        rw [neg_pow, show (i + 1) * 2 = 2 * (i + 1) by ring, pow_mul (-1 : R)]
        norm_num
      have h2 : ((-b ^ 2) ^ (i + 1)) ^ 2 = b ^ (4 * (i + 1)) := by
        rw [← pow_mul, show 4 * (i + 1) = 2 * ((i + 1) * 2) by ring, pow_mul b 2]
        rw [neg_pow, show (i + 1) * 2 = 2 * (i + 1) by ring, pow_mul (-1 : R)]
        norm_num
      have h3 : (-a ^ 2) ^ (i + 1) * (-b ^ 2) ^ (i + 1) = 1 := by
        rw [← mul_pow, hxy, one_pow]
      linear_combination h1 + h2 - 2 * h3
    rw [hg, ← hsq, show (i + 1) ^ 2 = i * (i + 2) + 1 by ring, pow_add, pow_one]
    ring
  rw [hfold, sum_congr rfl fun i _ => hterm i, ← sum_mul, ← mul_sum] at hfull
  apply mul_left_cancel₀ h2
  linear_combination hfull

/-- The product of the two twisted sums, in Gauss-sum form: for `a b = 1`, `a ^ (2r) = -1`,
`a ^ (2m) ≠ 1` for `0 < m < 2r` and `r ≥ 2`,
`(a² - b²)² (∑ S_i(-a² - b²)² a ^ (i (i + 2))) (∑ S_i(-a² - b²)² b ^ (i (i + 2))) = -2r`, the
sums being over `i < r - 1`. -/
theorem sq_mul_twistedSum_mul_twistedSum (hab : a * b = 1) (ha : a ^ (2 * r) = -1)
    (hne : ∀ m : ℕ, 0 < m → m < 2 * r → a ^ (2 * m) ≠ 1) (hr : 2 ≤ r) :
    (a ^ 2 - b ^ 2) ^ 2 *
        ((∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) ^ 2 * a ^ (i * (i + 2))) *
          ∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) ^ 2 * b ^ (i * (i + 2))) =
      -2 * (r : R) := by
  have hab' : ∀ k : ℕ, a ^ k * b ^ k = 1 := fun k => by rw [← mul_pow, hab, one_pow]
  have hba : b * a = 1 := by rw [mul_comm, hab]
  have hb : b ^ (2 * r) = -1 := by
    have := hab' (2 * r)
    rw [ha] at this
    linear_combination -this
  have hneb : ∀ m : ℕ, 0 < m → m < 2 * r → b ^ (2 * m) ≠ 1 := by
    intro m hm hm' h
    apply hne m hm hm'
    have := hab' (2 * m)
    rwa [h, mul_one] at this
  have h1 := sq_mul_twistedSum_mul hab ha hne (by omega)
  have h2 := sq_mul_twistedSum_mul hba hb hneb (by omega)
  rw [show (-b ^ 2 - a ^ 2 : R) = -a ^ 2 - b ^ 2 by ring] at h2
  have hG := sum_pow_sq_mul_sum_pow_sq hab ha hne
  set Ta := ∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) ^ 2 * a ^ (i * (i + 2))
  set Tb := ∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) ^ 2 * b ^ (i * (i + 2))
  set G := ∑ n ∈ range (2 * r), a ^ (n ^ 2)
  set G' := ∑ n ∈ range (2 * r), b ^ (n ^ 2)
  have hE : (a ^ 2 - b ^ 2) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h
    apply hne 2 (by norm_num) (by omega)
    have h22 := hab' 2
    have : a ^ 2 = b ^ 2 := by linear_combination h
    calc a ^ (2 * 2) = a ^ 2 * a ^ 2 := by ring
      _ = a ^ 2 * b ^ 2 := by rw [← this]
      _ = 1 := h22
  have hprod : (a ^ 2 - b ^ 2) ^ 2 * ((a ^ 2 - b ^ 2) ^ 2 * (Ta * Tb)) =
      (1 - a ^ 4) * (1 - b ^ 4) * (2 * (r : R)) := by
    linear_combination ((b ^ 2 - a ^ 2) ^ 2 * Tb * b ^ 5) * h1 + ((1 - a ^ 4) * G) * h2 +
      ((1 - a ^ 4) * (1 - b ^ 4)) * hG - ((a ^ 2 - b ^ 2) ^ 2 * (a ^ 2 - b ^ 2) ^ 2 * Ta * Tb) *
        hab' 5
  have hEE : (1 - a ^ 4) * (1 - b ^ 4) = -(a ^ 2 - b ^ 2) ^ 2 := by
    linear_combination hab' 4 - 2 * hab' 2
  apply mul_left_cancel₀ hE
  rw [hprod, hEE]
  ring

end Gauss

section Chebyshev

variable {R : Type*} [CommRing R] [IsDomain R] {A B : R} {r : ℕ}

omit [IsDomain R] in
/-- The sign of the twist factor: `(-1) ^ (i (i + 2)) = (-1) ^ i`. -/
theorem neg_one_pow_mul_add_two_eq (i : ℕ) : (-1 : R) ^ (i * (i + 2)) = (-1) ^ i := by
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, (h.mul_right _).neg_one_pow]
  · rw [h.neg_one_pow, (h.mul (by simpa [Nat.odd_add, Nat.not_even_iff_odd] using h)).neg_one_pow]

/-- **The twisted sums.**  Let `A` be a primitive `4r`-th root of unity with inverse `B`, `r ≥ 2`,
and write `S_i` for the value of the `i`-th Chebyshev polynomial at `-A² - B²`.  Then the product
of the twisted sums `∑_{i < r-1} S_i² (-1)^i A^(i(i+2))` and `∑_{i < r-1} S_i² (-1)^i B^(i(i+2))`
is the untwisted sum `∑_{i < r-1} S_i²`.  In particular both twisted sums are non-zero. -/
theorem twistedSum_mul_twistedSum (hA : IsPrimitiveRoot A (4 * r)) (hAB : A * B = 1)
    (hr : 2 ≤ r) :
    (∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) ^ 2 *
          ((-1) ^ i * A ^ (i * (i + 2)))) *
        (∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) ^ 2 *
          ((-1) ^ i * B ^ (i * (i + 2)))) =
      ∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) ^ 2 := by
  have hr0 : r ≠ 0 := by omega
  have hab : (-A) * (-B) = 1 := by rw [neg_mul_neg, hAB]
  have ha : (-A) ^ (2 * r) = -1 := by
    rw [(even_two_mul r).neg_pow, pow_two_mul_eq_neg_one hA hr0]
  have hne : ∀ m : ℕ, 0 < m → m < 2 * r → (-A) ^ (2 * m) ≠ 1 := by
    intro m hm hm'
    rw [(even_two_mul m).neg_pow]
    exact pow_ne_one_of_lt hA (by omega) (by omega)
  have key := sq_mul_twistedSum_mul_twistedSum hab ha hne hr
  have hpowA : ∀ i : ℕ, (-A) ^ (i * (i + 2)) = (-1) ^ i * A ^ (i * (i + 2)) := fun i => by
    rw [neg_pow, neg_one_pow_mul_add_two_eq]
  have hpowB : ∀ i : ℕ, (-B) ^ (i * (i + 2)) = (-1) ^ i * B ^ (i * (i + 2)) := fun i => by
    rw [neg_pow, neg_one_pow_mul_add_two_eq]
  simp only [neg_sq, hpowA, hpowB] at key
  have hS := sq_mul_sum_eval_S_sq hA hAB hr
  have hE : (A ^ 2 - B ^ 2) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h
    apply pow_ne_one_of_lt hA (by norm_num : 0 < 4) (by omega : 4 < 4 * r)
    have h22 : A ^ 2 * B ^ 2 = 1 := by rw [← mul_pow, hAB, one_pow]
    have : A ^ 2 = B ^ 2 := by linear_combination h
    calc A ^ 4 = A ^ 2 * A ^ 2 := by ring
      _ = A ^ 2 * B ^ 2 := by rw [← this]
      _ = 1 := h22
  apply mul_left_cancel₀ hE
  rw [key, hS]

end Chebyshev

/-- The twisted sums at a unit of a field: for a unit `A` of a field which is a primitive
`4r`-th root of unity, `r ≥ 2`, with `d = -A² - A⁻²`, the product of
`∑_{i < r-1} S_i(d)² (-1)^i A^(i(i+2))` and `∑_{i < r-1} S_i(d)² (-1)^i A⁻¹^(i(i+2))` is
`∑_{i < r-1} S_i(d)²`. -/
theorem twistedSum_mul_twistedSum_units {K : Type*} [Field K] (A : Kˣ) (r : ℕ) (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : K) (4 * r)) :
    (∑ i ∈ range (r - 1),
          (Chebyshev.S K i).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 *
            ((-1) ^ i * (A : K) ^ (i * (i + 2)))) *
        (∑ i ∈ range (r - 1),
          (Chebyshev.S K i).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 *
            ((-1) ^ i * ((A⁻¹ : Kˣ) : K) ^ (i * (i + 2)))) =
      ∑ i ∈ range (r - 1), (Chebyshev.S K i).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 :=
  twistedSum_mul_twistedSum hA (Units.mul_inv A) hr

end WRT
