import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Gaussian binomial coefficients at a root of unity

For a primitive `m`-th root of unity `v`, two coefficients of the products of the `X + v ^ i` over
`i < L` are non-zero. Up to powers of `v` these coefficients are Gaussian binomial coefficients.
-/

namespace Canon

open Polynomial

variable {K : Type*} [Field K] {v : K} {m : ℕ}

/-- The product `(X + 1) (X + v) ⋯ (X + v ^ (L - 1))`. -/
noncomputable def rootProd (v : K) (L : ℕ) : K[X] :=
  ∏ i ∈ Finset.range L, (X + C (v ^ i))

/-- The linear coefficient does not vanish unless `m` divides the number of factors. -/
theorem coeff_one_rootProd_ne_zero (hv : IsPrimitiveRoot v m) (hm : 2 ≤ m) {L : ℕ}
    (hL : ¬m ∣ L) : (rootProd v L).coeff 1 ≠ 0 := by
  have h0 : v ≠ 0 := hv.ne_zero (by omega)
  have key : ∀ L, (rootProd v L).coeff 1 =
      (rootProd v L).coeff 0 * ∑ i ∈ Finset.range L, v⁻¹ ^ i := by
    intro L
    induction L with
    | zero => simp [rootProd, coeff_one]
    | succ L ih =>
      simp only [rootProd, Finset.prod_range_succ, Finset.sum_range_succ, mul_add, coeff_add,
        coeff_mul_X, coeff_mul_X_zero, coeff_mul_C] at ih ⊢
      have hLL : v ^ L * v⁻¹ ^ L = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
      rw [ih]
      linear_combination -((∏ i ∈ Finset.range L, (X + C (v ^ i))).coeff 0) * hLL
  rw [key]
  refine mul_ne_zero ?_ fun h => ?_
  · rw [rootProd, coeff_zero_prod]
    simp [Finset.prod_ne_zero_iff, h0, -map_pow]
  · have := geom_sum_mul v⁻¹ L
    rw [h, zero_mul, eq_comm, sub_eq_zero, inv_pow, inv_eq_one] at this
    exact hL ((hv.pow_eq_one_iff_dvd L).1 this)

/-- Over a whole period the product is a binomial. -/
theorem rootProd_self (hv : IsPrimitiveRoot v m) (hm : 0 < m) :
    rootProd v m = X ^ m + C (-(-1) ^ m) := by
  have h := congrArg (fun p : K[X] => p.comp (-X))
    (X_pow_sub_C_eq_prod hv hm (one_pow m : (1 : K) ^ m = 1))
  simp only [mul_one, sub_comp, pow_comp, X_comp, C_comp, Polynomial.prod_comp] at h
  have h' : ∏ i ∈ Finset.range m, (-X - C (v ^ i)) = (-1) ^ m * rootProd v m := by
    rw [rootProd, Finset.prod_congr rfl fun i _ =>
      show (-X - C (v ^ i) : K[X]) = -(X + C (v ^ i)) by ring, Finset.prod_neg, Finset.card_range]
  rw [h', neg_pow, map_one] at h
  have hsq : ((-1 : K[X]) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have := congrArg ((-1 : K[X]) ^ m * ·) h
  simp only [mul_sub, ← mul_assoc, hsq, one_mul, mul_one] at this
  rw [← this, map_neg, map_pow, map_neg, map_one, sub_eq_add_neg]

/-- The coefficient of `X ^ m` does not vanish after at least one whole period and one factor less
than another. -/
theorem coeff_self_rootProd_ne_zero [CharZero K] (hv : IsPrimitiveRoot v m) (hm : 0 < m) (a : ℕ) :
    (rootProd v ((a + 1) * m + (m - 1))).coeff m ≠ 0 := by
  have hper : ∀ r L, rootProd v (L * m + r) = rootProd v m ^ L * rootProd v r := by
    intro r L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [show (L + 1) * m + r = m + (L * m + r) by ring, pow_succ', mul_assoc, ← ih, rootProd,
        Finset.prod_range_add]
      simp [rootProd, pow_add, hv.pow_eq_one]
  have hlow : (rootProd v (m - 1)).coeff m = 0 := by
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_prod_le _ _) ?_)
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  have hexp : rootProd v m ^ (a + 1) = expand K m ((X + C (-(-1) ^ m)) ^ (a + 1)) := by
    simp [rootProd_self hv hm]
  rw [hper, hexp, coeff_mul, Finset.sum_eq_single (m, 0)]
  · refine mul_ne_zero ?_ ?_
    · rw [coeff_expand hm, if_pos dvd_rfl, Nat.div_self hm, coeff_X_add_C_pow]
      simp [Nat.cast_add_one_ne_zero]
    · rw [rootProd, coeff_zero_prod]
      simp [Finset.prod_ne_zero_iff, hv.ne_zero hm.ne', -map_pow]
  · rintro ⟨b, c⟩ hbc hne
    rw [Finset.mem_antidiagonal] at hbc
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [show c = m by omega, hlow]
    · rw [coeff_expand hm, if_neg, zero_mul]
      intro hdvd
      have := Nat.le_of_dvd hb hdvd
      exact hne (Prod.ext (by simp at hbc ⊢; omega) (by simp at hbc ⊢; omega))
  · simp

end Canon
