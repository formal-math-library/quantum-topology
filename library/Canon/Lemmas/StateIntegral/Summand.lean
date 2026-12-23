/-
The algebra of the summands of the state sums.
-/
import Canon.StateIntegral.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.FieldTheory.KummerExtension

/-!
# The summands of the state sums

The quasi-periodic extension `k ↦ g_k(x; q)` is a cocycle for the shift `x ↦ x q`, and over a
period of a primitive root of unity it multiplies by `g(x ^ N)`.  So the product of the two
summands of the state sum at `k + MN` is that at `k` times `g(z)`, where `x ^ N = z = y ^ M`.

## Main results

* `StateIntegral.summand_add_one`, `StateIntegral.summand_add`: the recursion and the cocycle.
* `StateIntegral.summand_add_mul`: the quasi-periodicity at a primitive root of unity.
* `StateIntegral.stateSum_shift`: the functional equation of the state sum.
* `StateIntegral.stateSum_independent`, `StateIntegral.stateSum_of_M_eq_one`: independence of
  `P` and `Q`, and the reduction for `M = 1`.
-/

noncomputable section

open Complex Finset

namespace StateIntegral

variable {A B M N : ℕ} {P Q : ℤ} {x y z q : ℂ}

/-- The gluing function has no zero and no pole off `0` and `1`. -/
theorem gluingFunction_ne_zero (hz : z ≠ 0) (hz1 : z ≠ 1) : gluingFunction A B z ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hz)) (pow_ne_zero _ (sub_ne_zero.2 hz1.symm))

/-- The gluing function at `0`. -/
theorem gluingFunction_zero (hA : 0 < A) : gluingFunction A B 0 = 0 := by
  simp [gluingFunction, zero_pow hA.ne']

/-- The summand of index `0`. -/
@[simp]
theorem summand_zero : summand A B x q 0 = 1 := by simp [summand]

/-- The summand at a natural number is a product of values of the gluing function. -/
theorem summand_natCast (n : ℕ) :
    summand A B x q n = ∏ j ∈ range n, gluingFunction A B (x * q ^ (j + 1)) := by
  simp only [summand, ← zpow_natCast]
  norm_cast

/-- The recursion of the summand, at every integer. -/
theorem summand_add_one (hg : ∀ j : ℤ, gluingFunction A B (x * q ^ j) ≠ 0) (n : ℤ) :
    summand A B x q (n + 1) = summand A B x q n * gluingFunction A B (x * q ^ (n + 1)) := by
  rcases n with k | k
  · rw [show Int.ofNat k + 1 = Int.ofNat (k + 1) from rfl]
    simp only [summand, prod_range_succ, Int.ofNat_eq_natCast]
    push_cast
    rfl
  · rcases k with _ | k
    · simp [summand, inv_mul_cancel₀ (show gluingFunction A B x ≠ 0 by simpa using hg 0)]
    · rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega]
      simp only [summand]
      rw [prod_range_succ _ (k + 1), mul_inv, mul_assoc]
      have e : (-((k + 1 : ℕ) : ℤ)) = Int.negSucc k := by omega
      rw [e, inv_mul_cancel₀ (hg _), mul_one]

/-- The cocycle law of the summand. -/
theorem summand_add (hq : q ≠ 0) (hg : ∀ j : ℤ, gluingFunction A B (x * q ^ j) ≠ 0) (m n : ℤ) :
    summand A B x q (m + n) = summand A B x q m * summand A B (x * q ^ m) q n := by
  have hg' : ∀ j : ℤ, gluingFunction A B (x * q ^ m * q ^ j) ≠ 0 := fun j => by
    rw [mul_assoc, ← zpow_add₀ hq]; exact hg _
  have step : ∀ n : ℤ, gluingFunction A B (x * q ^ (m + n + 1)) =
      gluingFunction A B (x * q ^ m * q ^ (n + 1)) := fun n => by
    rw [mul_assoc, ← zpow_add₀ hq, add_assoc]
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, summand_add_one hg, summand_add_one hg', ih, step, mul_assoc]
  | pred i ih =>
    have h1 := summand_add_one hg (m + (-(i : ℤ) - 1))
    have h2 := summand_add_one hg' (-(i : ℤ) - 1)
    rw [show m + (-(i : ℤ) - 1) + 1 = m + -(i : ℤ) by ring, ih] at h1
    rw [sub_add_cancel] at h2
    rw [h2] at h1
    have hs : gluingFunction A B (x * q ^ (m + -(i : ℤ))) =
        gluingFunction A B (x * q ^ m * q ^ (-(i : ℤ))) := by rw [mul_assoc, ← zpow_add₀ hq]
    rw [hs, ← mul_assoc] at h1
    exact (mul_right_cancel₀ (hg' _) h1).symm

/-- The product of `1 - q ^ j x` over the powers of a primitive root of unity. -/
theorem prod_one_sub_pow_mul (hq : IsPrimitiveRoot q N) (hN : 0 < N) (x : ℂ) :
    ∏ j ∈ range N, (1 - q ^ j * x) = 1 - x ^ N := by
  have := congrArg (Polynomial.eval (1 : ℂ)) (X_pow_sub_C_eq_prod hq hN (rfl : x ^ N = x ^ N))
  simpa [Polynomial.eval_prod] using this.symm

/-- The product of `-q ^ j x` over the powers of a primitive root of unity. -/
theorem prod_neg_pow_mul (hq : IsPrimitiveRoot q N) (hN : 0 < N) (x : ℂ) :
    ∏ j ∈ range N, (-(q ^ j * x)) = -(x ^ N) := by
  have := congrArg (Polynomial.eval (0 : ℂ)) (X_pow_sub_C_eq_prod hq hN (rfl : x ^ N = x ^ N))
  simpa [Polynomial.eval_prod, zero_pow hN.ne'] using this.symm

/-- The product of the gluing function over the orbit of a primitive root of unity. -/
theorem prod_gluingFunction_pow (hq : IsPrimitiveRoot q N) (hN : 0 < N) (x : ℂ) :
    ∏ j ∈ range N, gluingFunction A B (x * q ^ j) = gluingFunction A B (x ^ N) := by
  simp only [gluingFunction, prod_div_distrib, prod_pow]
  rw [← prod_one_sub_pow_mul hq hN x, ← prod_neg_pow_mul hq hN x]
  simp only [mul_comm x]

/-- The summand over a period of a primitive root of unity. -/
theorem summand_period (hq : IsPrimitiveRoot q N) (hN : 0 < N) (x : ℂ) :
    summand A B x q N = gluingFunction A B (x ^ N) := by
  rw [summand_natCast]
  have h : (x * q) ^ N = x ^ N := by rw [mul_pow, hq.pow_eq_one, mul_one]
  rw [← h, ← prod_gluingFunction_pow hq hN (x * q)]
  exact prod_congr rfl fun j _ => by ring_nf

/-- Off `0` and off the `N`th roots of unity all values of the gluing function on the orbit are
non-zero. -/
theorem gluingFunction_orbit_ne_zero (hqN : q ^ N = 1) (hN : 0 < N) (hx : x ≠ 0)
    (hx1 : x ^ N ≠ 1) (j : ℤ) : gluingFunction A B (x * q ^ j) ≠ 0 := by
  have hq : q ≠ 0 := fun h => by simp [h, zero_pow hN.ne'] at hqN
  have hj : (q ^ j) ^ N = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hqN, one_zpow]
  refine gluingFunction_ne_zero (mul_ne_zero hx (zpow_ne_zero _ hq)) fun h => hx1 ?_
  rw [show x ^ N = (x * q ^ j) ^ N by rw [mul_pow, hj, mul_one], h, one_pow]

/-- Quasi-periodicity of the summand at a primitive root of unity. -/
theorem summand_add_mul (hq : IsPrimitiveRoot q N) (hN : 0 < N) (hx : x ≠ 0) (hx1 : x ^ N ≠ 1)
    (n e : ℤ) :
    summand A B x q (n + N * e) = summand A B x q n * gluingFunction A B (x ^ N) ^ e := by
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  have hqN : q ^ (N : ℤ) = 1 := by rw [zpow_natCast, hq.pow_eq_one]
  have hg := fun j => gluingFunction_orbit_ne_zero (A := A) (B := B) hq.pow_eq_one hN hx hx1 j
  have key : ∀ e : ℤ, summand A B x q (n + N * (e + 1)) =
      summand A B x q (n + N * e) * gluingFunction A B (x ^ N) := by
    intro e
    rw [show n + (N : ℤ) * (e + 1) = n + N * e + N by ring, summand_add hq0 hg,
      summand_period hq hN, mul_pow]
    congr 2
    rw [← zpow_natCast (q ^ (n + (N : ℤ) * e)), ← zpow_mul, mul_comm _ (N : ℤ), zpow_mul, hqN,
      one_zpow, mul_one]
  have hg0 : gluingFunction A B (x ^ N) ≠ 0 := gluingFunction_ne_zero (pow_ne_zero _ hx) hx1
  induction e using Int.induction_on with
  | zero => simp
  | succ i ih => rw [key, ih, zpow_add_one₀ hg0, mul_assoc]
  | pred i ih =>
    have h := key (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    rw [zpow_sub_one₀ hg0, ← mul_assoc, h, mul_assoc, mul_inv_cancel₀ hg0, mul_one]

/-- `exp (2πiM/N)` is a primitive `N`th root of unity for `M` prime to `N`. -/
theorem isPrimitiveRoot_rootOfUnity (hN : 0 < N) (hMN : M.Coprime N) :
    IsPrimitiveRoot (rootOfUnity M N) N := by
  have h := Complex.isPrimitiveRoot_exp_of_coprime M N hN.ne' hMN
  rwa [show rootOfUnity M N = exp (2 * Real.pi * I * ((M : ℂ) / N)) by
    rw [rootOfUnity]; ring_nf]

/-- The term of index `k` of the state sum. -/
def pairTerm (A B M N : ℕ) (P Q : ℤ) (x y : ℂ) (k : ℤ) : ℂ :=
  summand A B x (rootOfUnity M N) (k * P) * summand A B y (rootOfUnity N M) (k * Q)

/-- The state sum as a sum of terms. -/
theorem stateSum_eq_sum_pairTerm :
    stateSum A B M N P Q x y = ∑ k ∈ range (M * N), pairTerm A B M N P Q x y k := rfl

/-- The terms add up under the shift of the two variables. -/
theorem pairTerm_add (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : x ^ N = y ^ M) (hz1 : x ^ N ≠ 1) (k l : ℤ) :
    pairTerm A B M N P Q x y (k + l) = pairTerm A B M N P Q x y k *
      pairTerm A B M N P Q (x * rootOfUnity M N ^ (k * P)) (y * rootOfUnity N M ^ (k * Q)) l := by
  have h1 := isPrimitiveRoot_rootOfUnity hN hMN
  have h2 := isPrimitiveRoot_rootOfUnity hM hMN.symm
  simp only [pairTerm, add_mul]
  rw [summand_add (h1.ne_zero hN.ne')
      (gluingFunction_orbit_ne_zero h1.pow_eq_one hN hx hz1) (k * P),
    summand_add (h2.ne_zero hM.ne')
      (gluingFunction_orbit_ne_zero h2.pow_eq_one hM hy (hz ▸ hz1)) (k * Q)]
  ring

/-- The term of index `MN` is `g(z)`. -/
theorem pairTerm_mul (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hPQ : (M : ℤ) * P + N * Q = 1) (hx : x ≠ 0) (hy : y ≠ 0) (hz : x ^ N = y ^ M)
    (hz1 : x ^ N ≠ 1) :
    pairTerm A B M N P Q x y ((M : ℤ) * N) = gluingFunction A B (x ^ N) := by
  have h1 := summand_add_mul (A := A) (B := B) (isPrimitiveRoot_rootOfUnity hN hMN) hN hx hz1 0
    (M * P)
  have h2 := summand_add_mul (A := A) (B := B) (isPrimitiveRoot_rootOfUnity hM hMN.symm) hM hy
    (hz ▸ hz1) 0 (N * Q)
  simp only [zero_add, summand_zero, one_mul] at h1 h2
  rw [pairTerm, show ((M : ℤ) * N * P) = N * (M * P) by ring,
    show ((M : ℤ) * N * Q) = M * (N * Q) by ring, h1, h2, ← hz,
    ← zpow_add₀ (gluingFunction_ne_zero (pow_ne_zero _ hx) hz1), hPQ, zpow_one]

/-- The functional equation of the state sum under the shift of the two variables. -/
theorem stateSum_shift (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hPQ : (M : ℤ) * P + N * Q = 1) (hx : x ≠ 0) (hy : y ≠ 0) (hz : x ^ N = y ^ M)
    (hz1 : x ^ N ≠ 1) :
    pairTerm A B M N P Q x y 1 *
        stateSum A B M N P Q (x * rootOfUnity M N ^ P) (y * rootOfUnity N M ^ Q) =
      stateSum A B M N P Q x y + (gluingFunction A B (x ^ N) - 1) := by
  simp only [stateSum_eq_sum_pairTerm, mul_sum]
  have step : ∀ k : ℕ, pairTerm A B M N P Q x y 1 *
      pairTerm A B M N P Q (x * rootOfUnity M N ^ P) (y * rootOfUnity N M ^ Q) k =
        pairTerm A B M N P Q x y ((k + 1 : ℕ) : ℤ) := fun k => by
    rw [Nat.cast_succ, add_comm, pairTerm_add hM hN hMN hx hy hz hz1, one_mul, one_mul]
  simp only [step]
  have h0 : pairTerm A B M N P Q x y ((0 : ℕ) : ℤ) = 1 := by simp [pairTerm]
  have := sum_range_succ' (fun k : ℕ => pairTerm A B M N P Q x y k) (M * N)
  rw [sum_range_succ, h0, Nat.cast_mul, pairTerm_mul hM hN hMN hPQ hx hy hz hz1] at this
  rw [← add_left_inj (1 : ℂ), ← this]
  ring

/-- The terms of the state sum do not depend on the choice of `P` and `Q`. -/
theorem pairTerm_independent (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) {P' Q' : ℤ}
    (hPQ : (M : ℤ) * P + N * Q = 1) (hPQ' : (M : ℤ) * P' + N * Q' = 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : x ^ N = y ^ M) (hz1 : x ^ N ≠ 1) (k : ℤ) :
    pairTerm A B M N P Q x y k = pairTerm A B M N P' Q' x y k := by
  have hc : IsCoprime (N : ℤ) M := ⟨Q, P, by linarith⟩
  obtain ⟨t, ht⟩ : (N : ℤ) ∣ P' - P :=
    hc.dvd_of_dvd_mul_left ⟨Q - Q', by linarith⟩
  have hQ : Q' = Q - M * t := by
    refine mul_left_cancel₀ (show (N : ℤ) ≠ 0 by exact_mod_cast hN.ne') ?_
    linear_combination hPQ' - hPQ - (M : ℤ) * ht
  have hP : P' = P + N * t := by linarith
  simp only [pairTerm, hP, hQ, show k * (P + (N : ℤ) * t) = k * P + N * (k * t) by ring,
    show k * (Q - (M : ℤ) * t) = k * Q + M * (-(k * t)) by ring]
  rw [summand_add_mul (isPrimitiveRoot_rootOfUnity hN hMN) hN hx hz1,
    summand_add_mul (isPrimitiveRoot_rootOfUnity hM hMN.symm) hM hy (hz ▸ hz1), ← hz,
    zpow_neg]
  have hg := zpow_ne_zero (k * t) (gluingFunction_ne_zero (A := A) (B := B)
    (pow_ne_zero _ hx) hz1)
  field_simp

/-- For `M = 1` and `(P, Q) = (1, 0)` the terms are the summands of the first kind. -/
theorem pairTerm_one_zero (k : ℤ) :
    pairTerm A B 1 N 1 0 x y k = summand A B x (rootOfUnity 1 N) k := by
  simp [pairTerm]

/-- At `(0, 0)` the terms of non-zero index vanish. -/
theorem pairTerm_origin (hA : 0 < A)
    (hPQ : (M : ℤ) * P + N * Q = 1) {k : ℤ} (hk : k ≠ 0) :
    pairTerm A B M N P Q 0 0 k = 0 := by
  have h0 : ∀ (q : ℂ) (n : ℤ), n ≠ 0 → summand A B 0 q n = 0 := by
    rintro q (n | n) hn
    · rcases n with _ | n
      · exact absurd rfl hn
      · simp [summand, gluingFunction_zero hA]
    · simp [summand, gluingFunction_zero hA]
  by_cases hP : P = 0
  · have hQ : Q ≠ 0 := by rintro rfl; simp [hP] at hPQ
    simp [pairTerm, h0 _ _ (mul_ne_zero hk hQ)]
  · simp [pairTerm, h0 _ _ (mul_ne_zero hk hP)]

/-- The state sum does not depend on the choice of `P` and `Q`. -/
theorem stateSum_independent (hA : 0 < A) (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {P' Q' : ℤ} (hPQ : (M : ℤ) * P + N * Q = 1) (hPQ' : (M : ℤ) * P' + N * Q' = 1)
    (hz : x ^ N = y ^ M) (hz1 : x ^ N ≠ 1) :
    stateSum A B M N P Q x y = stateSum A B M N P' Q' x y := by
  simp only [stateSum_eq_sum_pairTerm]
  refine sum_congr rfl fun k _ => ?_
  by_cases hx : x = 0
  · have hy : y = 0 := eq_zero_of_pow_eq_zero (n := M) (by rw [← hz, hx, zero_pow hN.ne'])
    by_cases hk : (k : ℤ) = 0
    · simp [pairTerm, hk]
    · rw [hx, hy, pairTerm_origin hA hPQ hk, pairTerm_origin hA hPQ' hk]
  · refine pairTerm_independent hM hN hMN hPQ hPQ' hx (fun hy => hx ?_) hz hz1 k
    exact eq_zero_of_pow_eq_zero (n := N) (by rw [hz, hy, zero_pow hM.ne'])

/-- For `M = 1` the state sum is the sum of the summands `g_k(x; q)` over one period. -/
theorem stateSum_of_M_eq_one (hA : 0 < A) (hN : 0 < N) (hPQ : (1 : ℤ) * P + N * Q = 1)
    (hz : x ^ N = y) (hz1 : x ^ N ≠ 1) :
    stateSum A B 1 N P Q x y = ∑ k ∈ range N, summand A B x (rootOfUnity 1 N) k := by
  rw [stateSum_independent (P' := 1) (Q' := 0) hA one_pos hN (Nat.coprime_one_left N)
    (by simpa using hPQ) (by simp) (by simpa using hz) hz1]
  simp only [stateSum_eq_sum_pairTerm, one_mul, pairTerm_one_zero]

end StateIntegral
