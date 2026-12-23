import Canon.Lemmas.QuantumSl2.HabiroTwistInverse
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Habiro's elements `P_k` and the classes `V_n` of the irreducible representations

Let `v` be a unit of a field `𝕜` that is not a root of unity and write `{i} = v^i - v^{-i}`. In
the representation ring `𝕜[V₁]` the class of the irreducible representation of dimension `n + 1`
is `V_n = S_n(V₁)`, where `S_n` is the Chebyshev polynomial with `S_{n+2} = X S_{n+1} - S_n`, and
Habiro's elements are `P_k = ∏_{i < k} (V₁ - v^{2i+1} - v^{-2i-1})`.

* `chebyshev_S_eq_sum_habiroP` is Habiro's base change formula (6.2),
  `V_n = Σ_{k ≤ n} ({n+k+1}{n+k}⋯{n-k+1} / {2k+1}!) P_k`. It follows by induction on `n` from
  `V_{n+2} = V₁ V_{n+1} - V_n` and `V₁ P_k = P_{k+1} + (v^{2k+1} + v^{-2k-1}) P_k`
  (`X_mul_habiroP`), which reduce it to an identity between four products of the `{i}`.
* The coefficient of `P_n` in `V_n` is `1`, so the formula can be solved for the `P_k`: a linear
  map `Φ` on `𝕜[V₁]` with `Φ(V_n) = Σ_{k ≤ n} {n+k+1}{n+k}⋯{n-k+1} a_k` for all `n` has
  `Φ(P_k) = {2k+1}! a_k` (`map_habiroP_of_map_chebyshev_S`) and, for `P_k' = P_k / {k}!`,
  `Φ(P_k') = {2k+1}{2k}⋯{k+1} a_k` (`map_habiroPPrime_of_map_chebyshev_S`).
-/

noncomputable section

open Polynomial

namespace QuantumSl2

variable {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ)

/-- `{i} = v^i - v^{-i}` is not zero for `i ≠ 0` when `v` is not a root of unity. -/
theorem balancedNum_ne_zero (hv : ¬IsOfFinOrder v) {i : ℤ} (hi : i ≠ 0) :
    balancedNum v i ≠ 0 := by
  intro h
  refine hv (isOfFinOrder_iff_zpow_eq_one.2 ⟨2 * i, by omega, ?_⟩)
  rw [balancedNum, sub_eq_zero] at h
  have h' : v ^ i = v ^ (-i) := Units.ext h
  rw [two_mul, zpow_add]
  nth_rewrite 2 [h']
  rw [← zpow_add, add_neg_cancel, zpow_zero]

/-- `{i} = v^i - (v^i)⁻¹` in the field. -/
private theorem balancedNum_eq_zpow (i : ℤ) :
    balancedNum v i = (v : 𝕜) ^ i - ((v : 𝕜) ^ i)⁻¹ := by
  rw [balancedNum, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_neg]

/-- `{0} = 0`. -/
private theorem balancedNum_zero : balancedNum v 0 = 0 := by
  rw [balancedNum, neg_zero, sub_self]

/-- `{i+1}{i}⋯{i-m+1} = {i+1} · {i}{i-1}⋯{i-m+1}`. -/
private theorem balancedFallingProd_succ_succ (i : ℤ) (m : ℕ) :
    balancedFallingProd v (i + 1) (m + 1) = balancedNum v (i + 1) * balancedFallingProd v i m := by
  rw [balancedFallingProd, Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm,
    balancedFallingProd]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Nat.cast_succ, add_sub_add_right_eq_sub]

/-- `{i}{i-1}⋯{i-m} = {i}{i-1}⋯{i-m+1} · {i-m}`. -/
private theorem balancedFallingProd_succ (i : ℤ) (m : ℕ) :
    balancedFallingProd v i (m + 1) = balancedFallingProd v i m * balancedNum v (i - m) :=
  Finset.prod_range_succ _ _

/-- The product `{i}{i-1}⋯{i-m+1}` vanishes when `0 ≤ i < m`. -/
private theorem balancedFallingProd_eq_zero {i m : ℕ} (h : i < m) :
    balancedFallingProd v (i : ℤ) m = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (by rw [sub_self, balancedNum_zero])

/-- `{m}! = {m}{m-1}⋯{1}` is not zero when `v` is not a root of unity. -/
theorem balancedFallingProd_natCast_self_ne_zero (hv : ¬IsOfFinOrder v) (m : ℕ) :
    balancedFallingProd v (m : ℤ) m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun k hk => balancedNum_ne_zero v hv ?_
  have := Finset.mem_range.1 hk
  omega

/-- `V₁ P_k = P_{k+1} + (v^{2k+1} + v^{-2k-1}) P_k`. -/
theorem X_mul_habiroP (k : ℕ) :
    X * habiroP v k = habiroP v (k + 1) +
      C ((v : 𝕜) ^ (2 * k + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * k + 1)) * habiroP v k := by
  rw [habiroP, habiroP, Finset.prod_range_succ]
  ring

/-- The brace identity behind Habiro's formula (6.2), for `x = vⁿ`, `y = vᵏ` and `w = v`:
`{n+k+4}{n+k+3} = {2k+3}{2k+2} + (v^{2k+3} + v^{-2k-3}) {n+k+3}{n-k+1} - {n-k+1}{n-k}`. -/
private theorem brace_identity {x y w : 𝕜} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    (x * y * w ^ 4 - (x * y * w ^ 4)⁻¹) * (x * y * w ^ 3 - (x * y * w ^ 3)⁻¹) =
      (y ^ 2 * w ^ 3 - (y ^ 2 * w ^ 3)⁻¹) * (y ^ 2 * w ^ 2 - (y ^ 2 * w ^ 2)⁻¹) +
        (y ^ 2 * w ^ 3 + (y ^ 2 * w ^ 3)⁻¹) * (x * y * w ^ 3 - (x * y * w ^ 3)⁻¹) *
          (x * y⁻¹ * w - (x * y⁻¹ * w)⁻¹) -
        (x * y⁻¹ * w - (x * y⁻¹ * w)⁻¹) * (x * y⁻¹ - (x * y⁻¹)⁻¹) := by
  field_simp
  ring

/-- The coefficient of `P_k` in `V_n`: the balanced binomial coefficient
`{n+k+1}{n+k}⋯{n-k+1} / {2k+1}!`. -/
private def cCoeff (n k : ℕ) : 𝕜 :=
  (balancedFallingProd v (2 * k + 1 : ℕ) (2 * k + 1))⁻¹ *
    balancedFallingProd v (n + k + 1 : ℕ) (2 * k + 1)

/-- The root `v^{2k+1} + v^{-2k-1}` of `P_{k+1}`. -/
private def lam (k : ℕ) : 𝕜 := (v : 𝕜) ^ (2 * k + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * k + 1)

/-- The coefficient of `P_k` in `V_n` is zero for `n < k`. -/
private theorem cCoeff_eq_zero {n k : ℕ} (h : n < k) : cCoeff v n k = 0 := by
  rw [cCoeff, balancedFallingProd_eq_zero v (i := n + k + 1) (m := 2 * k + 1) (by omega), mul_zero]

/-- The coefficient of `P_n` in `V_n` is `1` when `v` is not a root of unity. -/
private theorem cCoeff_self (hv : ¬IsOfFinOrder v) (n : ℕ) : cCoeff v n n = 1 := by
  rw [cCoeff, show n + n + 1 = 2 * n + 1 by ring,
    inv_mul_cancel₀ (balancedFallingProd_natCast_self_ne_zero v hv _)]

/-- The recursion of the coefficients in `n`, for `k + 1`: the coefficient of `P_(k+1)` in `V_(n+2)`
is the coefficient of `P_k` in `V_(n+1)`, plus the root `v^{2k+3} + v^{-2k-3}` times the coefficient
of `P_(k+1)` in `V_(n+1)`, minus the coefficient of `P_(k+1)` in `V_n`. -/
private theorem cCoeff_add_two_succ (hv : ¬IsOfFinOrder v) (n k : ℕ) :
    cCoeff v (n + 2) (k + 1) =
      cCoeff v (n + 1) k + lam v (k + 1) * cCoeff v (n + 1) (k + 1) - cCoeff v n (k + 1) := by
  have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
  obtain ⟨i, hi⟩ : ∃ i : ℤ, i = ((n + k + 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * k + 1 := ⟨_, rfl⟩
  have e0 : ((2 * k + 1 : ℕ) : ℤ) = (m : ℤ) := by rw [hm]
  have e1 : ((2 * (k + 1) + 1 : ℕ) : ℤ) = (m : ℤ) + 1 + 1 := by rw [hm]; push_cast; ring
  have e2 : 2 * (k + 1) + 1 = m + 1 + 1 := by rw [hm]; ring
  have e3 : ((n + 2 + (k + 1) + 1 : ℕ) : ℤ) = i + 1 + 1 := by rw [hi]; push_cast; ring
  have e4 : ((n + 1 + k + 1 : ℕ) : ℤ) = i := by rw [hi]; push_cast; ring
  have e5 : ((n + 1 + (k + 1) + 1 : ℕ) : ℤ) = i + 1 := by rw [hi]; push_cast; ring
  have e6 : ((n + (k + 1) + 1 : ℕ) : ℤ) = i := by rw [hi]; push_cast; ring
  have hD : balancedFallingProd v (m : ℤ) m ≠ 0 := balancedFallingProd_natCast_self_ne_zero v hv _
  have hJ1 : balancedNum v ((m : ℤ) + 1) ≠ 0 := balancedNum_ne_zero v hv (by omega)
  have hJ2 : balancedNum v ((m : ℤ) + 1 + 1) ≠ 0 := balancedNum_ne_zero v hv (by omega)
  have hx : (v : 𝕜) ^ n ≠ 0 := pow_ne_zero _ hv0
  have hy : (v : 𝕜) ^ k ≠ 0 := pow_ne_zero _ hv0
  have key := brace_identity hx hy hv0
  have hA2 : balancedNum v (i + 1 + 1) =
      (v : 𝕜) ^ n * (v : 𝕜) ^ k * (v : 𝕜) ^ 4 - ((v : 𝕜) ^ n * (v : 𝕜) ^ k * (v : 𝕜) ^ 4)⁻¹ := by
    rw [balancedNum_eq_zpow, show i + 1 + 1 = ((n + k + 4 : ℕ) : ℤ) by rw [hi]; push_cast; ring,
      zpow_natCast, pow_add, pow_add]
  have hA1 : balancedNum v (i + 1) =
      (v : 𝕜) ^ n * (v : 𝕜) ^ k * (v : 𝕜) ^ 3 - ((v : 𝕜) ^ n * (v : 𝕜) ^ k * (v : 𝕜) ^ 3)⁻¹ := by
    rw [balancedNum_eq_zpow, show i + 1 = ((n + k + 3 : ℕ) : ℤ) by rw [hi]; push_cast; ring,
      zpow_natCast, pow_add, pow_add]
  have hT0 : balancedNum v (i - (m : ℤ)) =
      (v : 𝕜) ^ n * ((v : 𝕜) ^ k)⁻¹ * (v : 𝕜) - ((v : 𝕜) ^ n * ((v : 𝕜) ^ k)⁻¹ * (v : 𝕜))⁻¹ := by
    rw [balancedNum_eq_zpow, show i - (m : ℤ) = (n : ℤ) - (k : ℤ) + 1 by
      rw [hi, hm]; push_cast; ring, zpow_add₀ hv0, zpow_sub₀ hv0, zpow_natCast, zpow_natCast,
      zpow_one, div_eq_mul_inv]
  have hT1 : balancedNum v (i - ((m + 1 : ℕ) : ℤ)) =
      (v : 𝕜) ^ n * ((v : 𝕜) ^ k)⁻¹ - ((v : 𝕜) ^ n * ((v : 𝕜) ^ k)⁻¹)⁻¹ := by
    rw [balancedNum_eq_zpow, show i - ((m + 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by
      rw [hi, hm]; push_cast; ring, zpow_sub₀ hv0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  have hJ2' : balancedNum v ((m : ℤ) + 1 + 1) =
      ((v : 𝕜) ^ k) ^ 2 * (v : 𝕜) ^ 3 - (((v : 𝕜) ^ k) ^ 2 * (v : 𝕜) ^ 3)⁻¹ := by
    rw [balancedNum_eq_zpow, show (m : ℤ) + 1 + 1 = ((k * 2 + 3 : ℕ) : ℤ) by
      rw [hm]; push_cast; ring, zpow_natCast, pow_add, pow_mul]
  have hJ1' : balancedNum v ((m : ℤ) + 1) =
      ((v : 𝕜) ^ k) ^ 2 * (v : 𝕜) ^ 2 - (((v : 𝕜) ^ k) ^ 2 * (v : 𝕜) ^ 2)⁻¹ := by
    rw [balancedNum_eq_zpow, show (m : ℤ) + 1 = ((k * 2 + 2 : ℕ) : ℤ) by
      rw [hm]; push_cast; ring, zpow_natCast, pow_add, pow_mul]
  have hlam : lam v (k + 1) =
      ((v : 𝕜) ^ k) ^ 2 * (v : 𝕜) ^ 3 + (((v : 𝕜) ^ k) ^ 2 * (v : 𝕜) ^ 3)⁻¹ := by
    rw [lam, Units.val_inv_eq_inv_val, inv_pow, show 2 * (k + 1) + 1 = k * 2 + 3 by ring, pow_add,
      pow_mul]
  rw [← hA2, ← hA1, ← hT0, ← hT1, ← hJ2', ← hJ1', ← hlam] at key
  rw [cCoeff, cCoeff, cCoeff, cCoeff, e1, e2, e3, e4, e5, e6, e0, ← hm,
    balancedFallingProd_succ_succ, balancedFallingProd_succ_succ,
    balancedFallingProd_succ_succ, balancedFallingProd_succ_succ,
    balancedFallingProd_succ_succ, balancedFallingProd_succ v i m,
    balancedFallingProd_succ v i (m + 1), balancedFallingProd_succ v i m]
  field_simp
  linear_combination balancedFallingProd v i m * key

/-- `{i+2} = (v + v⁻¹) {i+1} - {i}`. -/
private theorem balancedNum_add_two (i : ℤ) :
    balancedNum v (i + 1 + 1) = lam v 0 * balancedNum v (i + 1) - balancedNum v i := by
  have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
  have hi : (v : 𝕜) ^ i ≠ 0 := zpow_ne_zero _ hv0
  rw [balancedNum_eq_zpow, balancedNum_eq_zpow, balancedNum_eq_zpow, lam, Units.val_inv_eq_inv_val,
    mul_zero, zero_add, pow_one, pow_one, zpow_add₀ hv0, zpow_add₀ hv0, zpow_one]
  field_simp
  ring

/-- The coefficient of `P_0` in `V_n` is `{n+1} / {1}`. -/
private theorem cCoeff_zero_right (n : ℕ) :
    cCoeff v n 0 = (balancedNum v 1)⁻¹ * balancedNum v ((n : ℤ) + 1) := by
  rw [cCoeff, mul_zero, zero_add, balancedFallingProd, balancedFallingProd, Finset.prod_range_one,
    Finset.prod_range_one, Nat.cast_zero, sub_zero, sub_zero, Nat.cast_one, add_zero,
    Nat.cast_succ]

/-- The recursion of the coefficients of `P_0`: the coefficient in `V_(n+2)` is `v + v⁻¹` times the
coefficient in `V_(n+1)` minus the coefficient in `V_n`. -/
private theorem cCoeff_add_two_zero (n : ℕ) :
    cCoeff v (n + 2) 0 = lam v 0 * cCoeff v (n + 1) 0 - cCoeff v n 0 := by
  rw [cCoeff_zero_right, cCoeff_zero_right, cCoeff_zero_right,
    show ((n + 2 : ℕ) : ℤ) + 1 = (n : ℤ) + 1 + 1 + 1 by push_cast; ring,
    show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 1 + 1 by push_cast; ring, balancedNum_add_two v (n + 1)]
  ring

/-- The coefficient of `P_0` in `V_1` is `v + v⁻¹` when `v` is not a root of unity. -/
private theorem cCoeff_one_zero (hv : ¬IsOfFinOrder v) : cCoeff v 1 0 = lam v 0 := by
  have h1 : balancedNum v 1 ≠ 0 := balancedNum_ne_zero v hv one_ne_zero
  have h2 := balancedNum_add_two v 0
  rw [zero_add, balancedNum_zero, sub_zero] at h2
  rw [cCoeff_zero_right, Nat.cast_one, h2, mul_left_comm, inv_mul_cancel₀ h1, mul_one]

/-- A sum whose term of index `M` vanishes, with the term of index `0` split off. -/
private theorem sum_range_shift (f : ℕ → 𝕜[X]) (M : ℕ) (hM : f M = 0) :
    ∑ k ∈ Finset.range M, f k = ∑ k ∈ Finset.range M, f (k + 1) + f 0 := by
  rw [← Finset.sum_range_succ' f M, Finset.sum_range_succ, hM, add_zero]

/-- The Chebyshev polynomial `S_n` is the sum over `k < N` of the coefficients times the polynomials
`P_k`, for every `N > n`, when `v` is not a root of unity. -/
private theorem chebyshev_S_eq_sum_aux (hv : ¬IsOfFinOrder v) (n : ℕ) : ∀ N : ℕ, n < N →
    Chebyshev.S 𝕜 (n : ℤ) = ∑ k ∈ Finset.range N, C (cCoeff v n k) * habiroP v k := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro N hN
    rw [Nat.cast_zero, Chebyshev.S_zero, Finset.sum_eq_single 0]
    · rw [cCoeff_self v hv, habiroP, Finset.prod_range_zero, C_1, one_mul]
    · intro k _ hk
      rw [cCoeff_eq_zero v (Nat.pos_of_ne_zero hk), C_0, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 hN) h
  | one =>
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero, zero_add,
      cCoeff_self v hv, cCoeff_one_zero v hv, Nat.cast_one, Chebyshev.S_one, habiroP, habiroP,
      Finset.prod_range_one, Finset.prod_range_zero, lam]
    · rw [C_1, one_mul, mul_one, sub_add_cancel]
    · intro k _
      rw [cCoeff_eq_zero v (by omega), C_0, zero_mul]
  | more n ih0 ih1 =>
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hS : Chebyshev.S 𝕜 ((n + 2 : ℕ) : ℤ) =
        X * Chebyshev.S 𝕜 ((n + 1 : ℕ) : ℤ) - Chebyshev.S 𝕜 (n : ℤ) := by
      push_cast
      exact Chebyshev.S_add_two 𝕜 n
    have hX : ∀ k : ℕ, X * (C (cCoeff v (n + 1) k) * habiroP v k) =
        C (cCoeff v (n + 1) k) * habiroP v (k + 1) +
          C (lam v k * cCoeff v (n + 1) k) * habiroP v k := by
      intro k
      rw [mul_left_comm, X_mul_habiroP, C_mul, lam]
      ring
    have e1 : X * ∑ k ∈ Finset.range M, C (cCoeff v (n + 1) k) * habiroP v k =
        ∑ k ∈ Finset.range M, C (cCoeff v (n + 1) k) * habiroP v (k + 1) +
          (∑ k ∈ Finset.range M,
              C (lam v (k + 1) * cCoeff v (n + 1) (k + 1)) * habiroP v (k + 1) +
            C (lam v 0 * cCoeff v (n + 1) 0) * habiroP v 0) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => hX k, Finset.sum_add_distrib,
        sum_range_shift (fun k => C (lam v k * cCoeff v (n + 1) k) * habiroP v k) M (by
          rw [cCoeff_eq_zero v (by omega), mul_zero, C_0, zero_mul])]
    have e2 : ∑ k ∈ Finset.range M, C (cCoeff v n k) * habiroP v k =
        ∑ k ∈ Finset.range M, C (cCoeff v n (k + 1)) * habiroP v (k + 1) +
          C (cCoeff v n 0) * habiroP v 0 :=
      sum_range_shift (fun k => C (cCoeff v n k) * habiroP v k) M (by
        rw [cCoeff_eq_zero v (by omega), C_0, zero_mul])
    have e3 : ∑ k ∈ Finset.range (M + 1), C (cCoeff v (n + 2) k) * habiroP v k =
        ∑ k ∈ Finset.range M, C (cCoeff v (n + 1) k) * habiroP v (k + 1) +
          ∑ k ∈ Finset.range M,
            C (lam v (k + 1) * cCoeff v (n + 1) (k + 1)) * habiroP v (k + 1) -
          ∑ k ∈ Finset.range M, C (cCoeff v n (k + 1)) * habiroP v (k + 1) +
          (C (lam v 0 * cCoeff v (n + 1) 0) - C (cCoeff v n 0)) * habiroP v 0 := by
      rw [Finset.sum_range_succ', cCoeff_add_two_zero, C_sub, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cCoeff_add_two_succ v hv n k, C_sub, C_add]
      ring
    rw [hS, ih0 M (by omega), ih1 M (by omega), e1, e2, e3]
    ring

/-- Habiro's formula (6.2): `V_n = ∑_{k ≤ n} [n+k+1 choose 2k+1] P_k`, with `V_n = S_n(V₁)` and
the balanced binomial coefficient `{n+k+1}{n+k}⋯{n-k+1} / {2k+1}!`. -/
theorem chebyshev_S_eq_sum_habiroP (hv : ¬IsOfFinOrder v) (n : ℕ) :
    Chebyshev.S 𝕜 (n : ℤ) = ∑ k ∈ Finset.range (n + 1),
      C ((balancedFallingProd v (2 * k + 1 : ℕ) (2 * k + 1))⁻¹ *
        balancedFallingProd v (n + k + 1 : ℕ) (2 * k + 1)) * habiroP v k :=
  chebyshev_S_eq_sum_aux v hv n (n + 1) (Nat.lt_succ_self n)

/-- Inverting Habiro's formula (6.2): a linear map `Φ` on `𝕜[V₁]` whose values on the `V_n` are
`∑_{k ≤ n} {n+k+1}{n+k}⋯{n-k+1} a_k` takes the value `{2k+1}! a_k` on `P_k`. -/
theorem map_habiroP_of_map_chebyshev_S (hv : ¬IsOfFinOrder v) {M : Type*} [AddCommGroup M]
    [Module 𝕜 M] (Φ : 𝕜[X] →ₗ[𝕜] M) (a : ℕ → M)
    (h : ∀ n : ℕ, Φ (Chebyshev.S 𝕜 (n : ℤ)) = ∑ k ∈ Finset.range (n + 1),
      balancedFallingProd v (n + k + 1 : ℕ) (2 * k + 1) • a k) (k : ℕ) :
    Φ (habiroP v k) = balancedFallingProd v (2 * k + 1 : ℕ) (2 * k + 1) • a k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hD : ∀ j : ℕ, balancedFallingProd v (2 * j + 1 : ℕ) (2 * j + 1) ≠ 0 := fun j =>
      balancedFallingProd_natCast_self_ne_zero v hv _
    have h1 := congrArg Φ (chebyshev_S_eq_sum_habiroP v hv k)
    have h2 : ∀ j ∈ Finset.range k,
        Φ (C ((balancedFallingProd v (2 * j + 1 : ℕ) (2 * j + 1))⁻¹ *
          balancedFallingProd v (k + j + 1 : ℕ) (2 * j + 1)) * habiroP v j) =
        balancedFallingProd v (k + j + 1 : ℕ) (2 * j + 1) • a j := by
      intro j hj
      rw [← smul_eq_C_mul, map_smul, ih j (Finset.mem_range.1 hj), smul_smul, mul_right_comm,
        inv_mul_cancel₀ (hD j), one_mul]
    rw [h k, map_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl h2,
      add_right_inj, ← smul_eq_C_mul, map_smul, show k + k + 1 = 2 * k + 1 by ring,
      inv_mul_cancel₀ (hD k), one_smul] at h1
    exact h1.symm

/-- `{2k+1}! = {2k+1}{2k}⋯{k+1} · {k}!`. -/
private theorem balancedFallingProd_two_mul_add_one (k : ℕ) :
    balancedFallingProd v (2 * k + 1 : ℕ) (2 * k + 1) =
      balancedFallingProd v (2 * k + 1 : ℕ) (k + 1) * balancedFallingProd v (k : ℤ) k := by
  rw [show 2 * k + 1 = k + 1 + k by ring, balancedFallingProd, Finset.prod_range_add,
    balancedFallingProd, balancedFallingProd]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

/-- The normalised form of `map_habiroP_of_map_chebyshev_S`: the linear map `Φ` takes the value
`{2k+1}{2k}⋯{k+1} a_k` on `P_k' = P_k / {k}!`. -/
theorem map_habiroPPrime_of_map_chebyshev_S (hv : ¬IsOfFinOrder v) {M : Type*} [AddCommGroup M]
    [Module 𝕜 M] (Φ : 𝕜[X] →ₗ[𝕜] M) (a : ℕ → M)
    (h : ∀ n : ℕ, Φ (Chebyshev.S 𝕜 (n : ℤ)) = ∑ k ∈ Finset.range (n + 1),
      balancedFallingProd v (n + k + 1 : ℕ) (2 * k + 1) • a k) (k : ℕ) :
    Φ (habiroPPrime v k) = balancedFallingProd v (2 * k + 1 : ℕ) (k + 1) • a k := by
  rw [habiroPPrime, ← smul_eq_C_mul, map_smul, map_habiroP_of_map_chebyshev_S v hv Φ a h,
    balancedFallingProd_two_mul_add_one, smul_smul, mul_left_comm,
    inv_mul_cancel₀ (balancedFallingProd_natCast_self_ne_zero v hv k), mul_one]

end QuantumSl2

end
