/-
Sums of products of Chebyshev polynomials at roots of unity of order twice an odd number.
-/
import Canon.Lemmas.WRT.ChebyshevSum

/-!
# Chebyshev sums at roots of unity of order `2r`, `r` odd

Let `A` be a primitive `2r`-th root of unity with `r` odd, so that `A²` is a primitive `r`-th
root of unity.  The Kirby colour of this case has the `(r - 1) / 2` terms `S_0, …, S_{(r-3)/2}`.
This file proves for it the two sums that `Canon.Lemmas.WRT.ChebyshevSum` proves for primitive
`4r`-th roots:

* `WRT.sum_eval_S_mul_eval_S_eq_zero_of_odd`: for `1 ≤ j ≤ r - 3`,
  `∑_{i < (r-1)/2} S_i(-A² - A⁻²) S_i(-A^(2j+2) - A^(-2j-2)) = 0`;
* `WRT.sq_mul_sum_eval_S_sq_of_odd`: `(A² - A⁻²)² ∑_{i < (r-1)/2} S_i(-A² - A⁻²)² = -r`.

Nothing here mentions links or skein modules.
-/

open Polynomial Finset

namespace WRT

variable {R : Type*} [CommRing R]

/-- If `z z' = 1`, `z ≠ 1` and `z ^ (2 n + 1) = 1`, then `∑_{i < n} (z^(i+1) + z'^(i+1)) = -1`:
the powers `z, …, z^n` and their inverses are all the powers `z, …, z^(2n)`. -/
theorem sum_pow_add_pow_of_pow_two_mul_add_one [IsDomain R] {z z' : R} (h : z * z' = 1)
    (hz : z ≠ 1) {n : ℕ} (hn : z ^ (2 * n + 1) = 1) :
    ∑ i ∈ range n, (z ^ (i + 1) + z' ^ (i + 1)) = -1 := by
  have h1 := sub_one_mul_sum_pow_add_pow h n
  have h3 : z' ^ n = z ^ (n + 1) := by
    have e : z' ^ n * z ^ (2 * n + 1) = z ^ (n + 1) := by
      have e1 : z ^ (2 * n + 1) = z ^ n * z ^ (n + 1) := by rw [← pow_add]; congr 1; omega
      rw [e1, ← mul_assoc, ← mul_pow, mul_comm z' z, h, one_pow, one_mul]
    rwa [hn, mul_one] at e
  rw [h3] at h1
  have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz
  apply mul_left_cancel₀ hz'
  rw [h1]
  ring

section RootOfUnity

variable [IsDomain R] {A B : R} {r : ℕ}

omit [IsDomain R] in
/-- For a primitive `2r`-th root of unity `A`, `A ^ (2 r) = 1`. -/
theorem pow_two_mul_eq_one (hA : IsPrimitiveRoot A (2 * r)) : A ^ (2 * r) = 1 :=
  hA.pow_eq_one

omit [IsDomain R] in
/-- For a primitive `2r`-th root of unity `A` and a number `m` that `r` does not divide,
`A ^ (2 m) ≠ 1`. -/
theorem pow_two_mul_ne_one_of_not_dvd (hA : IsPrimitiveRoot A (2 * r)) {m : ℕ} (hm : ¬ r ∣ m) :
    A ^ (2 * m) ≠ 1 := by
  intro h
  have h1 : 2 * r ∣ 2 * m := (hA.pow_eq_one_iff_dvd _).1 h
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    simp only [mul_zero, zero_dvd_iff] at h1
    exact hm (by rw [show m = 0 by omega])
  · exact hm ((Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).1 h1)

/-- **Killing property, odd case.**  Let `r` be odd, `A` a primitive `2r`-th root of unity with
inverse `B`, and `1 ≤ j ≤ r - 3`.  Then
`∑_{i < (r-1)/2} S_i(-A² - B²) S_i(-A^(2j+2) - B^(2j+2)) = 0`. -/
theorem sum_eval_S_mul_eval_S_eq_zero_of_odd (hA : IsPrimitiveRoot A (2 * r)) (hr : Odd r)
    (hAB : A * B = 1) {j : ℕ} (hj : 1 ≤ j) (hjr : j + 3 ≤ r) :
    ∑ i ∈ range ((r - 1) / 2), (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) *
        (Chebyshev.S R i).eval (-A ^ (2 * j + 2) - B ^ (2 * j + 2)) = 0 := by
  obtain ⟨n, rfl⟩ := hr
  have hn : (2 * n + 1 - 1) / 2 = n := by omega
  rw [hn]
  have hA2 := pow_two_mul_eq_one hA
  have hAB' : ∀ k : ℕ, A ^ k * B ^ k = 1 := fun k => by rw [← mul_pow, hAB, one_pow]
  have hBA' : ∀ k : ℕ, B ^ k * A ^ k = 1 := fun k => by rw [mul_comm]; exact hAB' k
  have hB2 : B ^ (2 * (2 * n + 1)) = 1 := by
    have := hAB' (2 * (2 * n + 1))
    rwa [hA2, one_mul] at this
  have hxy : (-A ^ 2) * (-B ^ 2) = 1 := by linear_combination hAB' 2
  have huv : (-A ^ (2 * j + 2)) * (-B ^ (2 * j + 2)) = 1 := by
    linear_combination hAB' (2 * j + 2)
  have key := mul_mul_sum_eval_S_mul_eval_S hxy huv n
  -- the four products
  have e1 : (-A ^ 2) * (-A ^ (2 * j + 2)) = A ^ (2 * (j + 2)) := by ring
  have e2 : (-B ^ 2) * (-B ^ (2 * j + 2)) = B ^ (2 * (j + 2)) := by ring
  have e3 : (-A ^ 2) * (-B ^ (2 * j + 2)) = B ^ (2 * j) := by
    have : A ^ 2 * B ^ (2 * j + 2) = B ^ (2 * j) := by
      rw [pow_add B (2 * j) 2, mul_left_comm, hAB' 2, mul_one]
    linear_combination this
  have e4 : (-B ^ 2) * (-A ^ (2 * j + 2)) = A ^ (2 * j) := by
    have : B ^ 2 * A ^ (2 * j + 2) = A ^ (2 * j) := by
      rw [pow_add A (2 * j) 2, mul_left_comm, mul_comm (B ^ 2), hAB' 2, mul_one]
    linear_combination this
  rw [e1, e2, e3, e4] at key
  have hne1 : A ^ (2 * (j + 2)) ≠ 1 :=
    pow_two_mul_ne_one_of_not_dvd hA (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hne2' : A ^ (2 * j) ≠ 1 :=
    pow_two_mul_ne_one_of_not_dvd hA (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hne2 : B ^ (2 * j) ≠ 1 := by
    intro h
    apply hne2'
    have := hAB' (2 * j)
    rwa [h, mul_one] at this
  have hp1 : (A ^ (2 * (j + 2))) ^ (2 * n + 1) = 1 := by
    rw [← pow_mul, show 2 * (j + 2) * (2 * n + 1) = 2 * (2 * n + 1) * (j + 2) by ring, pow_mul,
      hA2, one_pow]
  have hp2 : (B ^ (2 * j)) ^ (2 * n + 1) = 1 := by
    rw [← pow_mul, show 2 * j * (2 * n + 1) = 2 * (2 * n + 1) * j by ring, pow_mul, hB2, one_pow]
  have s1 := sum_pow_add_pow_of_pow_two_mul_add_one (hAB' (2 * (j + 2))) hne1 hp1
  have s2 := sum_pow_add_pow_of_pow_two_mul_add_one (hBA' (2 * j)) hne2 hp2
  rw [s1, s2, sub_self] at key
  have hx : (-A ^ 2) - (-B ^ 2) ≠ 0 := by
    intro h
    have h4 : A ^ (2 * 2) = 1 := by
      have : A ^ 2 = B ^ 2 := by linear_combination -h
      calc A ^ (2 * 2) = A ^ 2 * A ^ 2 := by ring
        _ = A ^ 2 * B ^ 2 := by rw [← this]
        _ = 1 := hAB' 2
    exact pow_two_mul_ne_one_of_not_dvd hA (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h4
  have hu : (-A ^ (2 * j + 2)) - (-B ^ (2 * j + 2)) ≠ 0 := by
    intro h
    have h4 : A ^ (2 * (2 * (j + 1))) = 1 := by
      have : A ^ (2 * j + 2) = B ^ (2 * j + 2) := by linear_combination -h
      calc A ^ (2 * (2 * (j + 1))) = A ^ (2 * j + 2) * A ^ (2 * j + 2) := by ring
        _ = A ^ (2 * j + 2) * B ^ (2 * j + 2) := by rw [← this]
        _ = 1 := hAB' _
    refine pow_two_mul_ne_one_of_not_dvd hA ?_ h4
    intro hdvd
    have hcop : Nat.Coprime (2 * n + 1) 2 := Nat.coprime_two_right.2 ⟨n, rfl⟩
    have := hcop.dvd_of_dvd_mul_left hdvd
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) this
  have hprod := mul_ne_zero hx hu
  have hfin := (mul_eq_zero.1 key).resolve_left hprod
  simpa [sub_eq_add_neg] using hfin

/-- **Value on the unknot, odd case.**  Let `r ≥ 3` be odd and `A` a primitive `2r`-th root of
unity with inverse `B`.  Then `(A² - B²)² ∑_{i < (r-1)/2} S_i(-A² - B²)² = -r`. -/
theorem sq_mul_sum_eval_S_sq_of_odd (hA : IsPrimitiveRoot A (2 * r)) (hr : Odd r) (hr3 : 3 ≤ r)
    (hAB : A * B = 1) :
    (A ^ 2 - B ^ 2) ^ 2 * ∑ i ∈ range ((r - 1) / 2), (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) ^ 2 =
      -(r : R) := by
  obtain ⟨n, rfl⟩ := hr
  have hn : (2 * n + 1 - 1) / 2 = n := by omega
  rw [hn]
  have hA2 := pow_two_mul_eq_one hA
  have hAB' : ∀ k : ℕ, A ^ k * B ^ k = 1 := fun k => by rw [← mul_pow, hAB, one_pow]
  have hxy : (-A ^ 2) * (-B ^ 2) = 1 := by linear_combination hAB' 2
  have key := mul_mul_sum_eval_S_mul_eval_S hxy hxy n
  have e1 : (-A ^ 2) * (-A ^ 2) = A ^ (2 * 2) := by ring
  have e2 : (-B ^ 2) * (-B ^ 2) = B ^ (2 * 2) := by ring
  have e3 : (-B ^ 2) * (-A ^ 2) = 1 := by linear_combination hAB' 2
  rw [e1, e2, hxy, e3] at key
  have hne1 : A ^ (2 * 2) ≠ 1 :=
    pow_two_mul_ne_one_of_not_dvd hA (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hp1 : (A ^ (2 * 2)) ^ (2 * n + 1) = 1 := by
    rw [← pow_mul, show 2 * 2 * (2 * n + 1) = 2 * (2 * n + 1) * 2 by ring, pow_mul, hA2, one_pow]
  have s1 := sum_pow_add_pow_of_pow_two_mul_add_one (hAB' (2 * 2)) hne1 hp1
  rw [s1] at key
  have s2 : ∑ i ∈ range n, ((1 : R) ^ (i + 1) + 1 ^ (i + 1)) = 2 * (n : R) := by
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [s2] at key
  have hsq : ∀ i : ℕ, (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) ^ 2 =
      (Chebyshev.S R i).eval (-A ^ 2 + -B ^ 2) * (Chebyshev.S R i).eval (-A ^ 2 + -B ^ 2) := by
    intro i; rw [sq, sub_eq_add_neg]
  simp only [hsq]
  push_cast
  linear_combination key

end RootOfUnity

end WRT
