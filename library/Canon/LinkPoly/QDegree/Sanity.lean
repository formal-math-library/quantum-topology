/-
Tests for the highest and lowest powers of `q` of rational functions of the bracket variable.
-/
import Canon.LinkPoly.QDegree
import Canon.Lemmas.LinkPoly.QDegree
import Mathlib

/-!
# Tests for `LinkPoly.toRatFunc`, `LinkPoly.maxQDegree` and `LinkPoly.minQDegree`

Values on monomials, on the value `A² + A⁻²` of the unknot and on the Jones polynomial of the
right-handed trefoil; additivity; the description for Laurent polynomials in `A`, which gives
back the highest and lowest degree in `q = A⁻⁴` of the sources; the mirror symmetry
`A ↦ A⁻¹`; and examples of rational functions that are not Laurent polynomials.
-/

namespace LinkPoly

open scoped LaurentPolynomial

open LaurentPolynomial in
/-- The variable `A` of the Laurent polynomials goes to the variable of the rational functions. -/
theorem toRatFunc_T_one : toRatFunc (T 1) = RatFunc.X := by
  rw [toRatFunc_T, zpow_one]

open LaurentPolynomial in
/-- The inverse of `A` goes to the inverse of the variable. -/
theorem toRatFunc_T_neg_one : toRatFunc (T (-1)) = RatFunc.X⁻¹ := by
  rw [toRatFunc_T, zpow_neg_one]

open LaurentPolynomial in
/-- Integer constants are kept: `3` goes to `3`. -/
theorem toRatFunc_C_three : toRatFunc (C 3) = 3 := by
  rw [toRatFunc_C]
  norm_num

open LaurentPolynomial in
/-- The value `A² + A⁻²` of the unknot with the two-dimensional colour, read as a rational
function of `A`, is the quotient `(A⁴ + 1) / A²`. -/
theorem toRatFunc_unknot_two :
    toRatFunc (T 2 + T (-2)) = ((RatFunc.X : RatFunc ℚ) ^ 4 + 1) / RatFunc.X ^ 2 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [map_add, toRatFunc_T, toRatFunc_T, eq_div_iff (pow_ne_zero 2 hX)]
  simp only [zpow_neg]
  norm_cast
  field_simp

open LaurentPolynomial in
/-- The Jones polynomial `q + q³ - q⁴ = A⁻⁴ + A⁻¹² - A⁻¹⁶` of the right-handed trefoil, read as
a rational function of `A`, is the quotient `(A¹² + A⁴ - 1) / A¹⁶`. -/
theorem toRatFunc_rightTrefoil :
    toRatFunc (T (-4) + T (-12) - T (-16)) =
      ((RatFunc.X : RatFunc ℚ) ^ 12 + RatFunc.X ^ 4 - 1) / RatFunc.X ^ 16 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [map_sub, map_add, toRatFunc_T, toRatFunc_T, toRatFunc_T,
    eq_div_iff (pow_ne_zero 16 hX)]
  simp only [zpow_neg]
  norm_cast
  field_simp

/-- Reading a Laurent polynomial as a rational function loses nothing. -/
theorem toRatFunc_injective : Function.Injective toRatFunc := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra h0
  have hs : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    apply h0
    ext k
    simp [h]
  have hext : StateSum.Extremes f (f.coeff.support.min' hs) (f.coeff.support.max' hs) := by
    refine ⟨Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs),
      Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs), fun k hk => ?_⟩
    exact ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hk),
      Finset.le_max' _ _ (Finsupp.mem_support_iff.2 hk)⟩
  exact (qDegree_toRatFunc hext).1 hf

/-- The power `A⁴ = q⁻¹` has highest power of `q` equal to `-1`. -/
theorem maxQDegree_X_pow_four : maxQDegree ((RatFunc.X : RatFunc ℚ) ^ 4) = -1 := by
  rw [maxQDegree_X_pow]
  norm_num

/-- The power `A⁴ = q⁻¹` has lowest power of `q` equal to `-1`. -/
theorem minQDegree_X_pow_four : minQDegree ((RatFunc.X : RatFunc ℚ) ^ 4) = -1 := by
  rw [minQDegree_X_pow]
  norm_num

/-- The power `A⁻⁴ = q` has highest power of `q` equal to `1`. -/
theorem maxQDegree_inv_X_pow_four : maxQDegree ((RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ = 1 := by
  rw [maxQDegree_inv, maxQDegree_X_pow]
  norm_num

/-- The power `A⁻⁴ = q` has lowest power of `q` equal to `1`. -/
theorem minQDegree_inv_X_pow_four : minQDegree ((RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ = 1 := by
  rw [minQDegree_inv, minQDegree_X_pow]
  norm_num

/-- The two numbers differ on a sum of two powers: `A⁴ + A⁸ = q⁻¹ + q⁻²` has highest power `-1`
and lowest power `-2`. -/
theorem qDegree_X_pow_four_add_X_pow_eight :
    maxQDegree ((RatFunc.X : RatFunc ℚ) ^ 4 + RatFunc.X ^ 8) = -1 ∧
      minQDegree ((RatFunc.X : RatFunc ℚ) ^ 4 + RatFunc.X ^ 8) = -2 := by
  have h : (RatFunc.X : RatFunc ℚ) ^ 4 + RatFunc.X ^ 8 =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 4 + Polynomial.X ^ 8) := by
    simp
  have hne : (Polynomial.X ^ 4 + Polynomial.X ^ 8 : Polynomial ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 4) h0
    simp [Polynomial.coeff_X_pow] at this
  have h1 : (Polynomial.X ^ 4 + Polynomial.X ^ 8 : Polynomial ℚ).natTrailingDegree = 4 := by
    refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero ?_)
      (Polynomial.le_natTrailingDegree hne fun m hm => ?_)
    · simp [Polynomial.coeff_X_pow]
    · have h4 : m ≠ 4 := by omega
      have h8 : m ≠ 8 := by omega
      simp [Polynomial.coeff_X_pow, h4, h8]
  have h2 : (Polynomial.X ^ 4 + Polynomial.X ^ 8 : Polynomial ℚ).natDegree = 8 := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt] <;> simp
  rw [h, maxQDegree_algebraMap, minQDegree_algebraMap, h1, h2]
  norm_num

/-- The highest and lowest power of `q` of a Laurent polynomial in `A`, read as a rational
function: if `a` is its least and `b` its greatest exponent of `A`, they are `-a / 4` and
`-b / 4`.  So on Laurent polynomials these are the maximal and the minimal degree in
`q = A⁻⁴` of the sources. -/
theorem qDegree_toRatFunc_of_extreme_exponents (f : ℤ[T;T⁻¹]) (a b : ℤ) (ha : f.coeff a ≠ 0)
    (hb : f.coeff b ≠ 0) (hab : ∀ k, f.coeff k ≠ 0 → a ≤ k ∧ k ≤ b) :
    maxQDegree (toRatFunc f) = -(a : ℚ) / 4 ∧ minQDegree (toRatFunc f) = -(b : ℚ) / 4 :=
  (qDegree_toRatFunc ⟨ha, hb, hab⟩).2

open LaurentPolynomial in
/-- The value `A² + A⁻² = q^(1/2) + q^(-1/2)` of the unknot with the two-dimensional colour has
highest power of `q` equal to `1/2` and lowest power `-1/2`. -/
theorem qDegree_unknot_two :
    maxQDegree (toRatFunc (T 2 + T (-2))) = 1 / 2 ∧
      minQDegree (toRatFunc (T 2 + T (-2))) = -1 / 2 := by
  have h := qDegree_toRatFunc_of_extreme_exponents (T 2 + T (-2)) (-2) 2 (by simp) (by simp)
    (by
      intro k hk
      simp only [AddMonoidAlgebra.coeff_add, T_apply, Finsupp.coe_add, Pi.add_apply] at hk
      by_contra hcon
      apply hk
      have h1 : (2 : ℤ) ≠ k := by omega
      have h2 : (-2 : ℤ) ≠ k := by omega
      simp [h1, h2])
  constructor
  · rw [h.1]
    norm_num
  · rw [h.2]
    norm_num

open LaurentPolynomial in
/-- The Jones polynomial `q + q³ - q⁴ = A⁻⁴ + A⁻¹² - A⁻¹⁶` of the right-handed trefoil has
highest power of `q` equal to `4` and lowest power `1`. -/
theorem qDegree_rightTrefoil :
    maxQDegree (toRatFunc (T (-4) + T (-12) - T (-16))) = 4 ∧
      minQDegree (toRatFunc (T (-4) + T (-12) - T (-16))) = 1 := by
  have h := qDegree_toRatFunc_of_extreme_exponents (T (-4) + T (-12) - T (-16)) (-16) (-4)
    (by simp) (by simp)
    (by
      intro k hk
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, T_apply, Finsupp.coe_add,
        Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply] at hk
      by_contra hcon
      apply hk
      have h1 : (-4 : ℤ) ≠ k := by omega
      have h2 : (-12 : ℤ) ≠ k := by omega
      have h3 : (-16 : ℤ) ≠ k := by omega
      simp [h1, h2, h3])
  constructor
  · rw [h.1]
    norm_num
  · rw [h.2]
    norm_num

/-- For a Laurent polynomial the lowest power of `q` is at most the highest. -/
theorem minQDegree_toRatFunc_le_maxQDegree (f : ℤ[T;T⁻¹]) :
    minQDegree (toRatFunc f) ≤ maxQDegree (toRatFunc f) := by
  by_cases h0 : f = 0
  · simp [h0, maxQDegree_zero, minQDegree_zero]
  have hs : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    apply h0
    ext k
    simp [h]
  have hext : StateSum.Extremes f (f.coeff.support.min' hs) (f.coeff.support.max' hs) := by
    refine ⟨Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs),
      Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs), fun k hk => ?_⟩
    exact ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hk),
      Finset.le_max' _ _ (Finsupp.mem_support_iff.2 hk)⟩
  have h := qDegree_toRatFunc hext
  rw [h.2.1, h.2.2]
  have hle : (f.coeff.support.min' hs : ℚ) ≤ f.coeff.support.max' hs := by
    exact_mod_cast Finset.min'_le _ _ (Finset.max'_mem _ hs)
  linarith

/-- For a rational function that is not a Laurent polynomial the order can be reversed:
`1 / (1 + A)` has highest power of `q` equal to `0` and lowest power `1/4`. -/
theorem qDegree_inv_one_add_X :
    maxQDegree (1 + (RatFunc.X : RatFunc ℚ))⁻¹ = 0 ∧
      minQDegree (1 + (RatFunc.X : RatFunc ℚ))⁻¹ = 1 / 4 := by
  have h : 1 + (RatFunc.X : RatFunc ℚ) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 + Polynomial.X) := by
    simp
  have hne : (1 + Polynomial.X : Polynomial ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 0) h0
    simp at this
  have h1 : (1 + Polynomial.X : Polynomial ℚ).natTrailingDegree = 0 := by
    refine Nat.le_zero.1 (Polynomial.natTrailingDegree_le_of_ne_zero ?_)
    simp
  have h2 : (1 + Polynomial.X : Polynomial ℚ).natDegree = 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_X_add_C 1
  rw [maxQDegree_inv, minQDegree_inv, h, maxQDegree_algebraMap, minQDegree_algebraMap, h1, h2]
  norm_num

/-- The highest power of `q` is additive on products of non-zero rational functions. -/
theorem maxQDegree_mul_of_ne_zero (x y : RatFunc ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    maxQDegree (x * y) = maxQDegree x + maxQDegree y :=
  maxQDegree_mul hx hy

/-- The lowest power of `q` is additive on products of non-zero rational functions. -/
theorem minQDegree_mul_of_ne_zero (x y : RatFunc ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    minQDegree (x * y) = minQDegree x + minQDegree y :=
  minQDegree_mul hx hy

/-- A quotient `P / Q` of non-zero rational functions has highest power of `q` that of `P` minus
that of `Q`, and likewise for the lowest power. -/
theorem qDegree_div_of_ne_zero (x y : RatFunc ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    maxQDegree (x / y) = maxQDegree x - maxQDegree y ∧
      minQDegree (x / y) = minQDegree x - minQDegree y :=
  ⟨maxQDegree_div hx hy, minQDegree_div hx hy⟩

/-- The zero function has both numbers equal to `0`. -/
theorem qDegree_zero : maxQDegree (0 : RatFunc ℚ) = 0 ∧ minQDegree (0 : RatFunc ℚ) = 0 :=
  ⟨maxQDegree_zero, minQDegree_zero⟩

/-- The mirror image replaces `A` by `A⁻¹`, and exchanges the highest and the lowest power of
`q` up to sign. -/
theorem qDegree_toRatFunc_invert (f : ℤ[T;T⁻¹]) :
    maxQDegree (toRatFunc (LaurentPolynomial.invert f)) = -minQDegree (toRatFunc f) ∧
      minQDegree (toRatFunc (LaurentPolynomial.invert f)) = -maxQDegree (toRatFunc f) := by
  by_cases h0 : f = 0
  · simp [h0, maxQDegree_zero, minQDegree_zero]
  have hs : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    apply h0
    ext k
    simp [h]
  have hext : StateSum.Extremes f (f.coeff.support.min' hs) (f.coeff.support.max' hs) := by
    refine ⟨Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs),
      Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs), fun k hk => ?_⟩
    exact ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hk),
      Finset.le_max' _ _ (Finsupp.mem_support_iff.2 hk)⟩
  have hext' : StateSum.Extremes (LaurentPolynomial.invert f) (-(f.coeff.support.max' hs))
      (-(f.coeff.support.min' hs)) := by
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · rw [LaurentPolynomial.invert_apply, neg_neg]
      exact hext.2.1
    · rw [LaurentPolynomial.invert_apply, neg_neg]
      exact hext.1
    · rw [LaurentPolynomial.invert_apply] at hk
      have := hext.2.2 _ hk
      constructor <;> omega
  have h := qDegree_toRatFunc hext
  have h' := qDegree_toRatFunc hext'
  rw [h'.2.1, h'.2.2, h.2.1, h.2.2]
  push_cast
  constructor <;> ring

end LinkPoly
