/-
Tests for the integral Melvin–Morton expansion.
-/
import Canon.MelvinMorton.IntegralExpansion
import Canon.Burau.Alexander.Sanity
import Canon.ColoredJones.Braid.Sanity
import Canon.Lemmas.MelvinMorton.IntegralExpansion
import Canon.Lemmas.MelvinMorton.CyclotomicExpansion
import Canon.Lemmas.MelvinMorton.RationalExpansion
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Tests for the integral Melvin–Morton expansion

* The expansion at `q = 1`: values on `q`, `q⁻¹`, `q ^ n`; it is injective.
* The series `q ^ N + q ^ (-N) - 2`: first coefficients, closed form.
* The substitution `α² = q ^ N + q ^ (-N) - 2`: values on the variables and on monomials; it is
  a ring homomorphism.
* Expansions of families of Laurent polynomials: the constant family `1` and the family
  `q ^ N + q ^ (-N) - 2`; uniqueness; sums and products; families without an expansion.
* Habiro's form of the coloured Jones polynomials gives the expansion; the families of the
  figure-eight knot and of the trefoil knot, whose expansions begin with the inverse of the
  Alexander polynomial.
* The expansion of a braid word: the unknot, with and without a kink; uniqueness; the expansion
  and the coloured Jones polynomials determine each other; the first coefficients; the variables
  `α²` and `q - 1`; words without an expansion; Habiro's form.
* Knots: a knot has exactly one expansion, and its coefficients are rational functions of `α²`
  whose denominators are powers of the Alexander polynomial (Rozansky); the part free of `q - 1`
  is the inverse of the Alexander polynomial (Melvin–Morton); the two trefoils, which the
  expansion tells apart, and the figure-eight knot.
-/

namespace MelvinMortonSanity

/-! ### The two trefoils for the colour `2` -/

section Trefoil

open ColoredJones LaurentPolynomial

/-- A sum over the states of two strands is a double sum. -/
theorem sum_two_strands {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ x, f x = ∑ i, ∑ j, f ![i, j] := by
  have h := (finTwoArrowEquiv (Fin 2)).symm.sum_comp f
  rw [Fintype.sum_prod_type] at h
  exact h.symm

/-- The sixteen entries of the braiding operator for `N = 2`. -/
theorem rPlus_two_entries (c d a b : Fin 2) :
    rPlus 2 (c, d) (a, b) =
      ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
        ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
  first
    | exact Braid.JonesEval.rPlus_two_apply c d a b
    | fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
        simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
      all_goals
        simp only [sub_mul, ← T_add]
        norm_num

/-- The sixteen entries of the inverse braiding operator for `N = 2`. -/
theorem rMinus_two_entries (c d a b : Fin 2) :
    rMinus 2 (c, d) (a, b) =
      ![![![![T 1, 0], ![0, 0]], ![![0, T 1 - T (-3)], ![T (-1), 0]]],
        ![![![0, T (-1)], ![0, 0]], ![![0, 0], ![0, T 1]]]] c d a b := by
  first
    | exact Braid.JonesEval.rMinus_two_apply c d a b
    | fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
        simp [rMinus, bMinus, fMinus, braceFactorial, brace, QuantumGroup.qBinomial_self]
      all_goals
        simp only [sub_mul, ← T_add]
        norm_num

/-- The right-handed trefoil, the closure of `σ₀³`: for `N = 2` the polynomial is the Jones
polynomial `q + q³ - q⁴`, with `q = T⁴`. -/
theorem normalized_two_trefoil :
    normalized 2 2 [(0, true), (0, true), (0, true)] = T 4 + T 12 - T 16 := by
  first
    | simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
        YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent,
        Matrix.mul_apply, sum_fin_two_arrow]
    | simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
        YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent,
        Matrix.mul_apply, sum_two_strands]
  simp only [rPlus_two_entries, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    add_mul, mul_sub, sub_mul, ← T_add]
  norm_num
  ring

/-- The left-handed trefoil, the closure of `σ₀⁻³`: for `N = 2` the polynomial is
`q⁻¹ + q⁻³ - q⁻⁴`, with `q = T⁴`. -/
theorem normalized_two_trefoil_mirror :
    normalized 2 2 [(0, false), (0, false), (0, false)] = T (-4) + T (-12) - T (-16) := by
  first
    | simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
        YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent,
        Matrix.mul_apply, sum_fin_two_arrow]
    | simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
        YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent,
        Matrix.mul_apply, sum_two_strands]
  simp only [rMinus_two_entries, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num
  ring

/-- The polynomial with `N = 2` tells the right-handed trefoil from the left-handed one. -/
theorem normalized_two_trefoil_ne_mirror :
    normalized 2 2 [(0, true), (0, true), (0, true)] ≠
      normalized 2 2 [(0, false), (0, false), (0, false)] := by
  rw [normalized_two_trefoil, normalized_two_trefoil_mirror]
  intro h
  simpa using congrArg (fun p : LaurentPolynomial ℤ => p.coeff 16) h

end Trefoil

open PowerSeries MelvinMorton

open scoped Manifold

/-! ### The expansion at `q = 1` -/

/-- `q` expands to `1 + (q - 1)`. -/
theorem expandAtOne_q : expandAtOne (LaurentPolynomial.T 1) = 1 + X :=
  expandAtOne_T_one

/-- `q⁻¹` expands to the geometric series `∑ k, (-1) ^ k * (q - 1) ^ k`. -/
theorem expandAtOne_q_inv :
    expandAtOne (LaurentPolynomial.T (-1)) = PowerSeries.mk fun k => (-1 : ℤ) ^ k := by
  have h : expandAtOne (LaurentPolynomial.T (-1)) * (1 + X) = 1 := by
    rw [← expandAtOne_T_one, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have h' : (PowerSeries.mk fun k => (-1 : ℤ) ^ k) * (1 + X) = 1 := onePlusX.inv_val
  calc expandAtOne (LaurentPolynomial.T (-1))
      = expandAtOne (LaurentPolynomial.T (-1)) *
          ((1 + X) * PowerSeries.mk fun k => (-1 : ℤ) ^ k) := by
        rw [mul_comm (1 + X), h', mul_one]
    _ = PowerSeries.mk fun k => (-1 : ℤ) ^ k := by rw [← mul_assoc, h, one_mul]

/-- The coefficient of `(q - 1) ^ k` in `q ^ n` is the binomial coefficient, for every integer
`n`. -/
theorem coeff_expandAtOne_q_zpow (n : ℤ) (k : ℕ) :
    coeff k (expandAtOne (LaurentPolynomial.T n)) = Ring.choose n k :=
  coeff_expandAtOne_T n k

/-- The coefficient of `(q - 1) ^ 3` in `q ^ 5` is `10`. -/
theorem coeff_three_expandAtOne_q_pow_five :
    coeff 3 (expandAtOne (LaurentPolynomial.T 5)) = 10 := by
  have h := coeff_expandAtOne_T ((5 : ℕ) : ℤ) 3
  rw [Ring.choose_natCast] at h
  exact h

/-- The coefficient of `(q - 1) ^ 2` in `q⁻²` is `3`. -/
theorem coeff_two_expandAtOne_q_pow_neg_two :
    coeff 2 (expandAtOne (LaurentPolynomial.T (-2))) = 3 := by
  have h : expandAtOne (LaurentPolynomial.T (-2)) = expandAtOne (LaurentPolynomial.T (-1)) ^ 2 := by
    rw [← map_pow, LaurentPolynomial.T_pow]; norm_num
  rw [h, expandAtOne_q_inv, pow_two, coeff_mul]
  simp [Finset.Nat.antidiagonal_succ]

/-- The constant term of the expansion is the value at `q = 1`. -/
theorem constantCoeff_expandAtOne_eq (p : LaurentPolynomial ℤ) :
    constantCoeff (expandAtOne p) = LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 p :=
  constantCoeff_expandAtOne p

/-- A Laurent polynomial is determined by its expansion at `q = 1`. -/
theorem expandAtOne_inj {p p' : LaurentPolynomial ℤ} (h : expandAtOne p = expandAtOne p') :
    p = p' :=
  expandAtOne_injective h

/-- The expansion of `q ^ 2 - 3 * q + 1` is `-1 - (q - 1) + (q - 1) ^ 2`. -/
theorem expandAtOne_example :
    expandAtOne (LaurentPolynomial.T 2 - 3 * LaurentPolynomial.T 1 + 1) = -1 - X + X ^ 2 := by
  have h : (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 ^ 2 := by
    rw [LaurentPolynomial.T_pow]; norm_num
  rw [h, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, expandAtOne_T_one]
  ring

/-! ### The series `q ^ N + q ^ (-N) - 2` -/

/-- `q + q⁻¹ - 2 = (q - 1) ^ 2 / q`. -/
theorem one_add_X_mul_alphaSq_one : (1 + X) * alphaSq 1 = X ^ 2 := by
  have h := one_add_X_pow_mul_alphaSq 1
  rw [pow_one] at h
  rw [h]
  ring

/-- `q ^ N * (q ^ N + q ^ (-N) - 2) = (q ^ N - 1) ^ 2`. -/
theorem one_add_X_pow_mul_alphaSq_eq (N : ℕ) :
    (1 + X) ^ N * alphaSq N = ((1 + X) ^ N - 1) ^ 2 :=
  one_add_X_pow_mul_alphaSq N

/-- For `N = 0` the series is zero. -/
theorem alphaSq_zero : alphaSq 0 = 0 := by
  have h := one_add_X_pow_mul_alphaSq 0
  simpa using h

/-- `q ^ N + q ^ (-N) - 2` vanishes at `q = 1`. -/
theorem coeff_zero_alphaSq_eq (N : ℕ) : coeff 0 (alphaSq N) = 0 :=
  coeff_zero_alphaSq N

/-- `q ^ N + q ^ (-N) - 2` vanishes to second order at `q = 1`. -/
theorem coeff_one_alphaSq_eq (N : ℕ) : coeff 1 (alphaSq N) = 0 :=
  coeff_one_alphaSq N

/-- `q ^ N + q ^ (-N) - 2 = N ^ 2 * (q - 1) ^ 2 + …`. -/
theorem coeff_two_alphaSq_eq (N : ℕ) : coeff 2 (alphaSq N) = (N : ℤ) ^ 2 :=
  coeff_two_alphaSq N

/-- The series `q ^ N + q ^ (-N) - 2` are different for different `N`. -/
theorem alphaSq_injective : Function.Injective alphaSq := by
  intro M N h
  have h2 := congrArg (coeff 2) h
  rw [coeff_two_alphaSq, coeff_two_alphaSq] at h2
  have h3 : (M : ℤ) = N :=
    (sq_eq_sq₀ (Int.natCast_nonneg M) (Int.natCast_nonneg N)).mp h2
  exact_mod_cast h3

/-! ### The substitution -/

/-- The substitution does not move `q - 1`. -/
theorem specialize_X_eq (N : ℕ) : specialize N X = X :=
  specialize_X N

/-- The substitution puts `q ^ N + q ^ (-N) - 2` for `α²`. -/
theorem specialize_C_X_eq (N : ℕ) : specialize N (PowerSeries.C X) = alphaSq N :=
  specialize_C_X N

/-- The substitution fixes the integers. -/
theorem specialize_C_C (N : ℕ) (c : ℤ) :
    specialize N (PowerSeries.C (PowerSeries.C c)) = PowerSeries.C c := by
  rw [specialize_C, subst_C_int]

/-- The substitution on the monomial `(q - 1) ^ m * (α²) ^ n`. -/
theorem specialize_monomial_eq (N m n : ℕ) :
    specialize N (X ^ m * PowerSeries.C (X ^ n)) = X ^ m * alphaSq N ^ n :=
  specialize_monomial N m n

/-- The substitution is additive. -/
theorem specialize_add (N : ℕ) (F G : PowerSeries (PowerSeries ℤ)) :
    specialize N (F + G) = specialize N F + specialize N G :=
  map_add (specializeHom N) F G

/-- The substitution is multiplicative. -/
theorem specialize_mul (N : ℕ) (F G : PowerSeries (PowerSeries ℤ)) :
    specialize N (F * G) = specialize N F * specialize N G :=
  map_mul (specializeHom N) F G

/-- The substitution sends `1` to `1`. -/
theorem specialize_one (N : ℕ) : specialize N 1 = 1 :=
  map_one (specializeHom N)

/-- At `N = 0`, that is `α² = 0`, the substitution keeps the part of `F` free of `α²`. -/
theorem specialize_zero (F : PowerSeries (PowerSeries ℤ)) :
    specialize 0 F = PowerSeries.map (constantCoeff (R := ℤ)) F := by
  ext k
  have hsub : ∀ f : PowerSeries ℤ,
      f.subst (0 : PowerSeries ℤ) = PowerSeries.C (constantCoeff f) := by
    intro f
    have h := subst_zero_eq_C_constantCoeff (R := ℤ) (S := ℤ) (τ := Unit) (f := f)
    simpa using h
  rw [specialize, coeff_mk, coeff_map, alphaSq_zero, Finset.sum_eq_single (k, 0)]
  · rw [hsub, coeff_C, if_pos rfl]
  · rintro ⟨i, j⟩ h hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h
    have hj : j ≠ 0 := by
      rintro rfl
      apply hne
      have : i = k := by omega
      rw [this]
    rw [hsub, coeff_C, if_neg hj]
  · intro hnot
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k)) hnot

/-- The constant term of the value does not depend on `N`. -/
theorem coeff_zero_specialize_eq (N : ℕ) (F : PowerSeries (PowerSeries ℤ)) :
    coeff 0 (specialize N F) = coeff 0 (coeff 0 F) :=
  coeff_zero_specialize N F

/-- The coefficient of `q - 1` in the value does not depend on `N`. -/
theorem coeff_one_specialize_eq (N : ℕ) (F : PowerSeries (PowerSeries ℤ)) :
    coeff 1 (specialize N F) = coeff 0 (coeff 1 F) :=
  coeff_one_specialize N F

/-- The coefficient of `(q - 1) ^ 2` in the value is a polynomial of degree two in `N`, whose
leading coefficient is the coefficient of `α²` in `F`. -/
theorem coeff_two_specialize (N : ℕ) (F : PowerSeries (PowerSeries ℤ)) :
    coeff 2 (specialize N F) = coeff 0 (coeff 2 F) + coeff 1 (coeff 0 F) * (N : ℤ) ^ 2 := by
  rw [specialize, coeff_mk]
  have h1 := coeff_one_alphaSq N
  have h2 := coeff_two_alphaSq N
  have h0 := coeff_zero_alphaSq N
  simp [Finset.Nat.antidiagonal_succ, coeff_subst_eq_sum_range (constantCoeff_alphaSq N),
    Finset.sum_range_succ, h1, h2, coeff_one, pow_two, coeff_mul, h0]
  ring

/-! ### Expansions of families of Laurent polynomials -/

/-- The unknot: all its coloured Jones polynomials are `1`, and its expansion is `1`. -/
theorem isFamilyExpansion_one : IsFamilyExpansion (fun _ => 1) 1 := by
  intro N _
  rw [specialize_one, map_one]

/-- The family `q ^ N + q ^ (-N) - 2` has the expansion `α²`. -/
theorem isFamilyExpansion_C_X :
    IsFamilyExpansion
      (fun N => LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2)
      (PowerSeries.C X) := by
  intro N _
  rw [specialize_C_X]
  rfl

/-- A family that does not depend on `N` has the constant expansion. -/
theorem isFamilyExpansion_const (p : LaurentPolynomial ℤ) :
    IsFamilyExpansion (fun _ => p) (PowerSeries.map (PowerSeries.C (R := ℤ)) (expandAtOne p)) := by
  intro N _
  rw [specialize_map_C]

/-- The expansion of a family is unique. -/
theorem isFamilyExpansion_unique {J : ℕ → LaurentPolynomial ℤ}
    {F G : PowerSeries (PowerSeries ℤ)} (hF : IsFamilyExpansion J F)
    (hG : IsFamilyExpansion J G) : F = G :=
  hF.unique hG

/-- A series in `q - 1` and `α²` is determined by its values at `α² = q ^ N + q ^ (-N) - 2`,
`N ≥ 1`. -/
theorem eq_of_forall_specialize_eq {F G : PowerSeries (PowerSeries ℤ)}
    (h : ∀ N : ℕ, 1 ≤ N → specialize N F = specialize N G) : F = G := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_specialize_eq_zero
  intro N hN
  rw [← specializeHom_apply, map_sub, specializeHom_apply, specializeHom_apply, h N hN, sub_self]

/-- An expansion determines the family: two families with the same expansion agree for
`N ≥ 1`. -/
theorem isFamilyExpansion_family_unique {J J' : ℕ → LaurentPolynomial ℤ}
    {F : PowerSeries (PowerSeries ℤ)} (hJ : IsFamilyExpansion J F)
    (hJ' : IsFamilyExpansion J' F) (N : ℕ) (hN : 1 ≤ N) : J N = J' N :=
  expandAtOne_injective ((hJ N hN).symm.trans (hJ' N hN))

/-- The member `J 0` of the family plays no part. -/
theorem isFamilyExpansion_congr {J J' : ℕ → LaurentPolynomial ℤ}
    {F : PowerSeries (PowerSeries ℤ)} (h : ∀ N : ℕ, 1 ≤ N → J N = J' N) :
    IsFamilyExpansion J F ↔ IsFamilyExpansion J' F := by
  constructor
  · intro hF N hN
    rw [hF N hN, h N hN]
  · intro hF N hN
    rw [hF N hN, h N hN]

/-- The unknot again: the family may take any value at `N = 0`. -/
theorem isFamilyExpansion_one_of_ne_zero :
    IsFamilyExpansion (fun N => if N = 0 then 0 else 1) 1 := by
  intro N hN
  have : N ≠ 0 := by omega
  simp [specialize_one, this]

/-- Expansions add. -/
theorem isFamilyExpansion_add {J J' : ℕ → LaurentPolynomial ℤ}
    {F G : PowerSeries (PowerSeries ℤ)} (hF : IsFamilyExpansion J F)
    (hG : IsFamilyExpansion J' G) : IsFamilyExpansion (fun N => J N + J' N) (F + G) := by
  intro N hN
  rw [specialize_add, hF N hN, hG N hN, map_add]

/-- Expansions multiply; the coloured Jones polynomials of a connected sum of knots are the
products of those of the summands, so its expansion is the product. -/
theorem isFamilyExpansion_mul {J J' : ℕ → LaurentPolynomial ℤ}
    {F G : PowerSeries (PowerSeries ℤ)} (hF : IsFamilyExpansion J F)
    (hG : IsFamilyExpansion J' G) : IsFamilyExpansion (fun N => J N * J' N) (F * G) := by
  intro N hN
  rw [specialize_mul, hF N hN, hG N hN, map_mul]

/-- The value at `q = 1` of a family with an expansion does not depend on `N`: it is the
constant term of the expansion. -/
theorem isFamilyExpansion_eval_one {J : ℕ → LaurentPolynomial ℤ}
    {F : PowerSeries (PowerSeries ℤ)} (hF : IsFamilyExpansion J F) (N : ℕ) (hN : 1 ≤ N) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (J N) = coeff 0 (coeff 0 F) := by
  rw [← constantCoeff_expandAtOne, ← hF N hN, ← coeff_zero_eq_constantCoeff_apply,
    coeff_zero_specialize]

/-- The family of constants `N` has no expansion: the value at `q = 1` would depend on `N`. -/
theorem not_isFamilyExpansion_natCast :
    ¬ ∃ F, IsFamilyExpansion (fun N => (LaurentPolynomial.C (N : ℤ))) F := by
  rintro ⟨F, hF⟩
  have h1 := isFamilyExpansion_eval_one hF 1 le_rfl
  have h2 := isFamilyExpansion_eval_one hF 2 (by norm_num)
  rw [LaurentPolynomial.eval₂_C] at h1 h2
  have h3 := h1.trans h2.symm
  norm_num at h3

/-- The family `q ^ N` has no expansion: the coefficient of `q - 1` would depend on `N`. An
expansion only sees `q ^ N + q ^ (-N)`. -/
theorem not_isFamilyExpansion_T :
    ¬ ∃ F, IsFamilyExpansion (fun N => LaurentPolynomial.T (N : ℤ)) F := by
  rintro ⟨F, hF⟩
  have h1 := congrArg (coeff 1) (hF 1 le_rfl)
  have h2 := congrArg (coeff 1) (hF 2 (by norm_num))
  rw [coeff_one_specialize, coeff_expandAtOne_T, Ring.choose_one_right] at h1 h2
  have h3 := h1.symm.trans h2
  norm_num at h3

/-- The series `1` is not an expansion of a family with `J 2 ≠ 1`. -/
theorem not_isFamilyExpansion_one_of_ne :
    ¬ IsFamilyExpansion (fun N => if N = 2 then 0 else 1) 1 := by
  intro h
  have h2 := h 2 (by norm_num)
  simp [specialize_one] at h2

/-! ### Habiro's form of the expansion -/

/-- The series `G * ∏ j ∈ {1, …, n}, (α² - (q ^ j + q ^ (-j) - 2))` has only terms
`(q - 1) ^ m * (α²) ^ i` with `m + 2 * i ≥ 2 * n`; a sum over `n` of such series therefore makes
sense: each coefficient gets a contribution from finitely many of them. -/
theorem coeff_coeff_mul_prod_eq_zero (G : PowerSeries (PowerSeries ℤ)) (n m i : ℕ)
    (h : m + 2 * i < 2 * n) :
    coeff i (coeff m (G * ∏ j ∈ Finset.range n,
      (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1))))) = 0 :=
  coeff_coeff_mul_cyclotomicProd_of_weight G n m i h

/-- Habiro's form of the coloured Jones polynomials gives the expansion.  Let `a 0, a 1, …` be
Laurent polynomials in `q` and let `F` be the sum of the series
`aₙ(q) * ∏ j ∈ {1, …, n}, (α² - (q ^ j + q ^ (-j) - 2))`, that is, `F` agrees with the sum of the
first `M` of them in the coefficients of `(q - 1) ^ m * (α²) ^ i` with `m + 2 * i < 2 * M`.
Then `F` is an expansion of the family
`J N = ∑ n < N, aₙ(q) * ∏ j ∈ {1, …, n}, (q ^ N + q ^ (-N) - q ^ j - q ^ (-j))`. -/
theorem isFamilyExpansion_of_partial_sums (a : ℕ → LaurentPolynomial ℤ)
    (F : PowerSeries (PowerSeries ℤ))
    (hF : ∀ M m i, m + 2 * i < 2 * M → coeff i (coeff m F) =
      coeff i (coeff m (∑ n ∈ Finset.range M,
        PowerSeries.map (PowerSeries.C (R := ℤ)) (expandAtOne (a n)) * ∏ j ∈ Finset.range n,
          (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1)))))) :
    IsFamilyExpansion (fun N => ∑ n ∈ Finset.range N, a n * ∏ j ∈ Finset.range n,
      (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
        LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) F :=
  fun N hN => specialize_eq_of_partial_sums a F hF N hN

/-- The sum of the series `aₙ(q) * ∏ j ∈ {1, …, n}, (α² - (q ^ j + q ^ (-j) - 2))` exists for
every sequence `a` of Laurent polynomials, so that every family in Habiro's form has an
expansion. -/
theorem exists_isFamilyExpansion_of_partial_sums (a : ℕ → LaurentPolynomial ℤ) :
    ∃ F : PowerSeries (PowerSeries ℤ),
      (∀ M m i, m + 2 * i < 2 * M → coeff i (coeff m F) =
        coeff i (coeff m (∑ n ∈ Finset.range M,
          PowerSeries.map (PowerSeries.C (R := ℤ)) (expandAtOne (a n)) * ∏ j ∈ Finset.range n,
            (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1)))))) ∧
      IsFamilyExpansion (fun N => ∑ n ∈ Finset.range N, a n * ∏ j ∈ Finset.range n,
        (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
          LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) F :=
  ⟨cyclotomicSeries a, fun _ _ _ h => coeff_coeff_cyclotomicSeries a h,
    fun N hN => specialize_eq_of_partial_sums a _
      (fun _ _ _ h => coeff_coeff_cyclotomicSeries a h) N hN⟩

/-- The part of such an expansion that is free of `q - 1` is the series `∑ n, aₙ(1) * (α²) ^ n`,
where `aₙ(1)` is the value of `aₙ` at `q = 1`. -/
theorem coeff_zero_of_partial_sums (a : ℕ → LaurentPolynomial ℤ)
    (F : PowerSeries (PowerSeries ℤ))
    (hF : ∀ M m i, m + 2 * i < 2 * M → coeff i (coeff m F) =
      coeff i (coeff m (∑ n ∈ Finset.range M,
        PowerSeries.map (PowerSeries.C (R := ℤ)) (expandAtOne (a n)) * ∏ j ∈ Finset.range n,
          (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1)))))) :
    coeff 0 F = PowerSeries.mk fun n => LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (a n) := by
  rw [coeff_zero_eq_of_partial_sums a F hF]
  ext n
  rw [coeff_mk, coeff_mk, constantCoeff_expandAtOne]

/-- Habiro's formula for the figure-eight knot.  The family
`J N = ∑ n < N, ∏ j ∈ {1, …, n}, (q ^ N + q ^ (-N) - q ^ j - q ^ (-j))`, Habiro's form of the
coloured Jones polynomials of the figure-eight knot, has an expansion, and its part free of
`q - 1` is `1 / (1 - α²)`, the inverse of the Alexander polynomial `-t + 3 - t⁻¹ = 1 - α²` of
the knot. -/
theorem exists_isFamilyExpansion_figureEight :
    ∃ F : PowerSeries (PowerSeries ℤ),
      IsFamilyExpansion (fun N => ∑ n ∈ Finset.range N, ∏ j ∈ Finset.range n,
        (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
          LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) F ∧
      coeff 0 F * (1 - X) = 1 := by
  obtain ⟨F, hF, hJ⟩ := exists_isFamilyExpansion_of_partial_sums fun _ => 1
  refine ⟨F, ?_, ?_⟩
  · intro N hN
    rw [hJ N hN]
    simp
  · rw [coeff_zero_of_partial_sums _ F hF]
    simp only [map_one]
    exact mk_one_mul_one_sub_eq_one ℤ

/-- For `N = 2` the formula gives the Jones polynomial `q² - q + 1 - q⁻¹ + q⁻²` of the
figure-eight knot. -/
theorem figureEight_two :
    ∑ n ∈ Finset.range 2, ∏ j ∈ Finset.range n,
      (LaurentPolynomial.T ((2 : ℕ) : ℤ) + LaurentPolynomial.T (-((2 : ℕ) : ℤ)) -
        LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ))) =
      (LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 - LaurentPolynomial.T (-1) +
        LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) := by
  simp [Finset.sum_range_succ]
  ring

/-- Habiro's formula for the trefoil knot.  The family
`J N = ∑ n < N, (-1) ^ n * q ^ (n * (n + 3) / 2) * ∏ j ∈ {1, …, n},
(q ^ N + q ^ (-N) - q ^ j - q ^ (-j))`, Habiro's form of the coloured Jones polynomials of a
trefoil knot, has an expansion, and its part free of `q - 1` is `1 / (1 + α²)`, the inverse of
the Alexander polynomial `t - 1 + t⁻¹ = 1 + α²` of the knot.  In the variable `q` used here, the
variable of the Jones polynomial, the member `J 2 = q + q³ - q⁴` is the Jones polynomial of the
right-handed trefoil (`trefoil_two`, `mapDomain_trefoil_two`). -/
theorem exists_isFamilyExpansion_trefoil :
    ∃ F : PowerSeries (PowerSeries ℤ),
      IsFamilyExpansion (fun N => ∑ n ∈ Finset.range N,
        (-1) ^ n * LaurentPolynomial.T ((n * (n + 3) / 2 : ℕ) : ℤ) * ∏ j ∈ Finset.range n,
          (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
            LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) F ∧
      coeff 0 F * (1 + X) = 1 := by
  obtain ⟨F, hF, hJ⟩ := exists_isFamilyExpansion_of_partial_sums
    fun n => (-1) ^ n * LaurentPolynomial.T ((n * (n + 3) / 2 : ℕ) : ℤ)
  refine ⟨F, hJ, ?_⟩
  rw [coeff_zero_of_partial_sums _ F hF]
  have h : (PowerSeries.mk fun n : ℕ => LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      ((-1) ^ n * LaurentPolynomial.T ((n * (n + 3) / 2 : ℕ) : ℤ))) =
      PowerSeries.mk fun n : ℕ => (-1 : ℤ) ^ n := by
    ext n
    rw [coeff_mk, coeff_mk, map_mul, map_pow, map_neg, map_one, LaurentPolynomial.eval₂_T,
      one_zpow, Units.val_one, mul_one]
  rw [h]
  exact onePlusX.inv_val

/-- For `N = 2` the formula gives the Jones polynomial `q + q³ - q⁴` of the trefoil knot. -/
theorem trefoil_two :
    ∑ n ∈ Finset.range 2, (-1) ^ n * LaurentPolynomial.T ((n * (n + 3) / 2 : ℕ) : ℤ) *
      ∏ j ∈ Finset.range n,
        (LaurentPolynomial.T ((2 : ℕ) : ℤ) + LaurentPolynomial.T (-((2 : ℕ) : ℤ)) -
          LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ))) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T 3 - LaurentPolynomial.T 4 :
        LaurentPolynomial ℤ) := by
  have h1 : (LaurentPolynomial.T 2 * LaurentPolynomial.T 2 : LaurentPolynomial ℤ) =
      LaurentPolynomial.T 4 := by
    rw [← LaurentPolynomial.T_add]; norm_num
  have h2 : (LaurentPolynomial.T (-2) * LaurentPolynomial.T 2 : LaurentPolynomial ℤ) = 1 := by
    rw [← LaurentPolynomial.T_add]; norm_num
  have h3 : (LaurentPolynomial.T 1 * LaurentPolynomial.T 2 : LaurentPolynomial ℤ) =
      LaurentPolynomial.T 3 := by
    rw [← LaurentPolynomial.T_add]; norm_num
  have h4 : (LaurentPolynomial.T (-1) * LaurentPolynomial.T 2 : LaurentPolynomial ℤ) =
      LaurentPolynomial.T 1 := by
    rw [← LaurentPolynomial.T_add]; norm_num
  simp [Finset.sum_range_succ]
  rw [sub_mul, sub_mul, add_mul, h1, h2, h3, h4]
  ring

/-! ### The expansion of a braid word -/

/-- The unknot, the closure of the braid on one strand: its expansion is `1`. -/
theorem isIntegralExpansion_unknot : IsIntegralExpansion 1 [] 1 :=
  ⟨fun _ => 1, fun N hN => by
    rw [mapDomain_four_mul_one, ColoredJones.normalized_unknot N hN], isFamilyExpansion_one⟩

/-- The unknot drawn with a positive kink, the closure of the generator on two strands: its
expansion is `1` as well. -/
theorem isIntegralExpansion_kink : IsIntegralExpansion 2 [(0, true)] 1 :=
  ⟨fun _ => 1, fun N hN => by
    rw [mapDomain_four_mul_one, ColoredJones.normalized_pos_kink N hN], isFamilyExpansion_one⟩

/-- A braid word has at most one expansion. -/
theorem isIntegralExpansion_unique {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {F G : PowerSeries (PowerSeries ℤ)} (hF : IsIntegralExpansion m w F)
    (hG : IsIntegralExpansion m w G) : F = G :=
  hF.unique hG

/-- The series `1` is the only expansion of the unknot. -/
theorem isIntegralExpansion_unknot_iff (F : PowerSeries (PowerSeries ℤ)) :
    IsIntegralExpansion 1 [] F ↔ F = 1 :=
  ⟨fun h => h.unique isIntegralExpansion_unknot, fun h => h ▸ isIntegralExpansion_unknot⟩

/-- The series `0` is not the expansion of the unknot. -/
theorem not_isIntegralExpansion_unknot_zero : ¬ IsIntegralExpansion 1 [] 0 :=
  fun h => zero_ne_one ((isIntegralExpansion_unknot_iff 0).mp h)

/-- The series `α²` is not the expansion of the unknot. -/
theorem not_isIntegralExpansion_unknot_C_X : ¬ IsIntegralExpansion 1 [] (PowerSeries.C X) := by
  intro h
  have h1 := congrArg (fun G : PowerSeries (PowerSeries ℤ) => coeff 1 (coeff 0 G))
    ((isIntegralExpansion_unknot_iff _).mp h)
  simp at h1

/-- When the coloured Jones polynomials of a braid word are given by a family `J` of Laurent
polynomials in `q`, the expansion of the word is the expansion of the family. -/
theorem isIntegralExpansion_iff_isFamilyExpansion {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {J : ℕ → LaurentPolynomial ℤ}
    (hJ : ∀ N : ℕ, 1 ≤ N →
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (J N) = ColoredJones.normalized N m w)
    (F : PowerSeries (PowerSeries ℤ)) : IsIntegralExpansion m w F ↔ IsFamilyExpansion J F := by
  constructor
  · rintro ⟨J', hJ', hF⟩
    exact (isFamilyExpansion_congr fun N hN =>
      mapDomain_four_mul_injective ((hJ' N hN).trans (hJ N hN).symm)).mp hF
  · exact fun hF => ⟨J, hJ, hF⟩

/-- The variable `α²` of the expansion stands for `q ^ N + q ^ (-N) - 2` at the colour of
dimension `N`: when `F` is the expansion of a braid word with coloured Jones polynomials `J N`,
the series `α² * F` gives back the Laurent polynomials `(q ^ N + q ^ (-N) - 2) * J N`. -/
theorem isFamilyExpansion_C_X_mul_of_isIntegralExpansion {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {J : ℕ → LaurentPolynomial ℤ}
    {F : PowerSeries (PowerSeries ℤ)}
    (hJ : ∀ N : ℕ, 1 ≤ N →
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (J N) = ColoredJones.normalized N m w)
    (hF : IsIntegralExpansion m w F) :
    IsFamilyExpansion
      (fun N => (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2) * J N)
      (PowerSeries.C X * F) :=
  isFamilyExpansion_mul isFamilyExpansion_C_X
    ((isIntegralExpansion_iff_isFamilyExpansion hJ F).mp hF)

/-- The outer variable of the expansion stands for `q - 1`: when `F` is the expansion of a braid
word with coloured Jones polynomials `J N`, the series `(q - 1) * F` gives back the Laurent
polynomials `(q - 1) * J N`. -/
theorem isFamilyExpansion_X_mul_of_isIntegralExpansion {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {J : ℕ → LaurentPolynomial ℤ}
    {F : PowerSeries (PowerSeries ℤ)}
    (hJ : ∀ N : ℕ, 1 ≤ N →
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (J N) = ColoredJones.normalized N m w)
    (hF : IsIntegralExpansion m w F) :
    IsFamilyExpansion (fun N => (LaurentPolynomial.T 1 - 1) * J N) (X * F) := by
  have hX : IsFamilyExpansion (fun _ => LaurentPolynomial.T 1 - 1) X := by
    intro N _
    rw [specialize_X, map_sub, map_one, expandAtOne_T_one, add_sub_cancel_left]
  exact isFamilyExpansion_mul hX ((isIntegralExpansion_iff_isFamilyExpansion hJ F).mp hF)

/-- The expansion determines the coloured Jones polynomials: two braid words with the same
expansion have the same coloured Jones polynomials. -/
theorem normalized_eq_of_isIntegralExpansion {m m' : ℕ} {w : List (Fin (m - 1) × Bool)}
    {w' : List (Fin (m' - 1) × Bool)} {F : PowerSeries (PowerSeries ℤ)}
    (h : IsIntegralExpansion m w F) (h' : IsIntegralExpansion m' w' F) (N : ℕ) (hN : 1 ≤ N) :
    ColoredJones.normalized N m w = ColoredJones.normalized N m' w' := by
  obtain ⟨J, hJ, hF⟩ := h
  obtain ⟨J', hJ', hF'⟩ := h'
  rw [← hJ N hN, ← hJ' N hN, isFamilyExpansion_family_unique hF hF' N hN]

/-- Two braid words with the same coloured Jones polynomials have the same expansion. -/
theorem isIntegralExpansion_congr {m m' : ℕ} {w : List (Fin (m - 1) × Bool)}
    {w' : List (Fin (m' - 1) × Bool)}
    (h : ∀ N : ℕ, 1 ≤ N → ColoredJones.normalized N m w = ColoredJones.normalized N m' w')
    (F : PowerSeries (PowerSeries ℤ)) :
    IsIntegralExpansion m w F ↔ IsIntegralExpansion m' w' F := by
  constructor
  · rintro ⟨J, hJ, hF⟩
    exact ⟨J, fun N hN => (hJ N hN).trans (h N hN), hF⟩
  · rintro ⟨J, hJ, hF⟩
    exact ⟨J, fun N hN => (hJ N hN).trans (h N hN).symm, hF⟩

/-- The value at `q = 1` of the coloured Jones polynomials of a braid word with an expansion
`F` is the constant term of `F`. -/
theorem eval_one_normalized_of_isIntegralExpansion {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {F : PowerSeries (PowerSeries ℤ)} (h : IsIntegralExpansion m w F) (N : ℕ) (hN : 1 ≤ N) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (ColoredJones.normalized N m w) =
      coeff 0 (coeff 0 F) := by
  obtain ⟨J, hJ, hF⟩ := h
  rw [← hJ N hN, eval₂_one_mapDomain_four_mul, isFamilyExpansion_eval_one hF N hN]

/-- The expansion of a braid word begins with `1`: for `N = 1`, the trivial representation, the
coloured Jones polynomial is `1`. -/
theorem coeff_zero_coeff_zero_of_isIntegralExpansion {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {F : PowerSeries (PowerSeries ℤ)} (h : IsIntegralExpansion m w F) :
    coeff 0 (coeff 0 F) = 1 := by
  rw [← eval_one_normalized_of_isIntegralExpansion h 1 le_rfl, ColoredJones.normalized_one,
    map_one]

/-- All coloured Jones polynomials of a braid word with an expansion have the value `1` at
`q = 1`. -/
theorem eval_one_normalized_eq_one_of_isIntegralExpansion {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {F : PowerSeries (PowerSeries ℤ)}
    (h : IsIntegralExpansion m w F) (N : ℕ) (hN : 1 ≤ N) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (ColoredJones.normalized N m w) = 1 := by
  rw [eval_one_normalized_of_isIntegralExpansion h N hN,
    coeff_zero_coeff_zero_of_isIntegralExpansion h]

/-- The expansion of a braid word has no term `q - 1`. -/
theorem coeff_zero_coeff_one_of_isIntegralExpansion {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {F : PowerSeries (PowerSeries ℤ)} (h : IsIntegralExpansion m w F) :
    coeff 0 (coeff 1 F) = 0 := by
  obtain ⟨J, hJ, hF⟩ := h
  have h1 : J 1 = 1 := mapDomain_four_mul_injective (by
    rw [hJ 1 le_rfl, ColoredJones.normalized_one, mapDomain_four_mul_one])
  have h2 := congrArg (coeff 1) (hF 1 le_rfl)
  rw [coeff_one_specialize, h1, map_one] at h2
  simpa using h2

/-- Expansions multiply: when the coloured Jones polynomials of a third braid word are the
products of those of two braid words, as they are for a connected sum of two knots, its
expansion is the product of the two expansions. -/
theorem isIntegralExpansion_mul {m m' m'' : ℕ} {w : List (Fin (m - 1) × Bool)}
    {w' : List (Fin (m' - 1) × Bool)} {w'' : List (Fin (m'' - 1) × Bool)}
    {F G : PowerSeries (PowerSeries ℤ)} (hF : IsIntegralExpansion m w F)
    (hG : IsIntegralExpansion m' w' G)
    (h : ∀ N : ℕ, 1 ≤ N → ColoredJones.normalized N m'' w'' =
      ColoredJones.normalized N m w * ColoredJones.normalized N m' w') :
    IsIntegralExpansion m'' w'' (F * G) := by
  obtain ⟨J, hJ, hF⟩ := hF
  obtain ⟨J', hJ', hG⟩ := hG
  refine ⟨fun N => J N * J' N, fun N hN => ?_, isFamilyExpansion_mul hF hG⟩
  rw [h N hN, ← hJ N hN, ← hJ' N hN, mapDomain_four_mul_mul]

/-- The unlink of two components, the closure of the trivial braid on two strands, has no
expansion: its polynomial for `N = 2` is `q^{1/2} + q^{-1/2}`, which is not a Laurent polynomial
in `q`. -/
theorem not_exists_isIntegralExpansion_unlink : ¬ ∃ F, IsIntegralExpansion 2 [] F := by
  rintro ⟨F, J, hJ, -⟩
  have h := coeff_two_mapDomain_four_mul (J 2)
  rw [hJ 2 (by norm_num), ColoredJones.normalized_unlink_two] at h
  simp at h

/-- The unlink of three components, the closure of the trivial braid on three strands, has no
expansion, although its polynomials `[N]²` are Laurent polynomials in `q`: the value at `q = 1`
of the polynomial for `N = 2` is `4`, not `1`. -/
theorem not_exists_isIntegralExpansion_unlink_three : ¬ ∃ F, IsIntegralExpansion 3 [] F := by
  rintro ⟨F, hF⟩
  have h := eval_one_normalized_eq_one_of_isIntegralExpansion hF 2 (by norm_num)
  have h4 : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (ColoredJones.normalized 2 3 []) = 4 := by
    rw [ColoredJones.normalized_eq_brokenTrace 2 three_ne_zero, ColoredJones.brokenTrace,
      ColoredJones.braidMatrix_nil]
    simp only [ColoredJones.wordExponent, List.map_nil, List.sum_nil, mul_zero,
      LaurentPolynomial.T_zero, one_mul, Matrix.one_apply_eq, map_sum,
      apply_ite (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1), map_zero, LaurentPolynomial.eval₂_T,
      one_zpow, Units.val_one]
    rw [Finset.sum_boole]
    decide
  rw [h4] at h
  norm_num at h

/-- There is no expansion on no strands, where no knot is the closure of a braid. -/
theorem not_exists_isIntegralExpansion_zero_strands : ¬ ∃ F, IsIntegralExpansion 0 [] F := by
  rintro ⟨F, hF⟩
  have h := eval_one_normalized_eq_one_of_isIntegralExpansion hF 2 (by norm_num)
  rw [ColoredJones.normalized_no_strand, if_neg (by norm_num)] at h
  simp at h

/-- Habiro's form gives the expansion of a braid word.  Let `a 0, a 1, …` be Laurent polynomials
in `q` such that the coloured Jones polynomials of the word are
`J N = ∑ n < N, aₙ(q) * ∏ j ∈ {1, …, n}, (q ^ N + q ^ (-N) - q ^ j - q ^ (-j))`, and let `F` be
the sum of the series `aₙ(q) * ∏ j ∈ {1, …, n}, (α² - (q ^ j + q ^ (-j) - 2))`.  Then `F` is the
integral Melvin–Morton expansion of the word, and its part free of `q - 1` is the series
`∑ n, aₙ(1) * (α²) ^ n`. -/
theorem isIntegralExpansion_of_partial_sums {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (a : ℕ → LaurentPolynomial ℤ)
    (hw : ∀ N : ℕ, 1 ≤ N → AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k)
      (∑ n ∈ Finset.range N, a n * ∏ j ∈ Finset.range n,
        (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
          LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) =
        ColoredJones.normalized N m w)
    (F : PowerSeries (PowerSeries ℤ))
    (hF : ∀ M m i, m + 2 * i < 2 * M → coeff i (coeff m F) =
      coeff i (coeff m (∑ n ∈ Finset.range M,
        PowerSeries.map (PowerSeries.C (R := ℤ)) (expandAtOne (a n)) * ∏ j ∈ Finset.range n,
          (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1)))))) :
    IsIntegralExpansion m w F ∧
      coeff 0 F = PowerSeries.mk fun n => LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (a n) :=
  ⟨⟨_, hw, isFamilyExpansion_of_partial_sums a F hF⟩, coeff_zero_of_partial_sums a F hF⟩

/-- A braid word whose coloured Jones polynomials are given by Habiro's formula for the
figure-eight knot, `J N = ∑ n < N, ∏ j ∈ {1, …, n}, (q ^ N + q ^ (-N) - q ^ j - q ^ (-j))`, has
an integral Melvin–Morton expansion, and its part free of `q - 1` is `1 / (1 - α²)`, the inverse
of the Alexander polynomial `-t + 3 - t⁻¹` of the figure-eight knot. -/
theorem exists_isIntegralExpansion_of_figureEight {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hw : ∀ N : ℕ, 1 ≤ N → AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k)
      (∑ n ∈ Finset.range N, ∏ j ∈ Finset.range n,
        (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
          LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) =
        ColoredJones.normalized N m w) :
    ∃ F : PowerSeries (PowerSeries ℤ), IsIntegralExpansion m w F ∧ coeff 0 F * (1 - X) = 1 := by
  obtain ⟨F, hF, h1⟩ := exists_isFamilyExpansion_figureEight
  exact ⟨F, ⟨_, hw, hF⟩, h1⟩

/-- A braid word whose coloured Jones polynomials are given by Habiro's formula for the trefoil
knot, `J N = ∑ n < N, (-1) ^ n * q ^ (n * (n + 3) / 2) * ∏ j ∈ {1, …, n},
(q ^ N + q ^ (-N) - q ^ j - q ^ (-j))`, has an integral Melvin–Morton expansion, and its part
free of `q - 1` is `1 / (1 + α²)`, the inverse of the Alexander polynomial `t - 1 + t⁻¹` of the
trefoil knot. -/
theorem exists_isIntegralExpansion_of_trefoil {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hw : ∀ N : ℕ, 1 ≤ N → AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k)
      (∑ n ∈ Finset.range N,
        (-1) ^ n * LaurentPolynomial.T ((n * (n + 3) / 2 : ℕ) : ℤ) * ∏ j ∈ Finset.range n,
          (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
            LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) =
        ColoredJones.normalized N m w) :
    ∃ F : PowerSeries (PowerSeries ℤ), IsIntegralExpansion m w F ∧ coeff 0 F * (1 + X) = 1 := by
  obtain ⟨F, hF, h1⟩ := exists_isFamilyExpansion_trefoil
  exact ⟨F, ⟨_, hw, hF⟩, h1⟩

/-- For `N = 2` the formula for the trefoil knot gives the polynomial of the braid word `σ₀³` on
two strands, whose closure is the right-handed trefoil. -/
theorem mapDomain_trefoil_two :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k)
      (∑ n ∈ Finset.range 2, (-1) ^ n * LaurentPolynomial.T ((n * (n + 3) / 2 : ℕ) : ℤ) *
        ∏ j ∈ Finset.range n,
          (LaurentPolynomial.T ((2 : ℕ) : ℤ) + LaurentPolynomial.T (-((2 : ℕ) : ℤ)) -
            LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) =
      ColoredJones.normalized 2 2 [(0, true), (0, true), (0, true)] := by
  rw [trefoil_two, normalized_two_trefoil, mapDomain_four_mul_eq_mapDomainRingHom,
    map_sub, map_add]
  simp only [← mapDomain_four_mul_eq_mapDomainRingHom, mapDomain_four_mul_T]
  norm_num

/-! ### Knots -/

/-- **Rozansky's rationality theorem.**  A knot `K` in `ℝ³`, the closure of the braid of a word
`w`, has an integral Melvin–Morton expansion `F`; the Alexander polynomial of `K` is a
polynomial `d` in `α² = t + t⁻¹ - 2`; the coefficient of `(q - 1) ^ n` in `F` is
`P n / d ^ (2 * n + 1)` for a polynomial `P n` in `α²` with integer coefficients; and there is
exactly one such sequence of polynomials `P n`. -/
theorem existsUnique_coeff_mul_pow_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃! P : ℕ → Polynomial ℤ,
      ∃ (F : PowerSeries (PowerSeries ℤ)) (d : Polynomial ℤ),
        IsIntegralExpansion m w F ∧
        Polynomial.aeval
            (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
          Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) ∧
        ∀ n : ℕ, PowerSeries.coeff n F * (d : PowerSeries ℤ) ^ (2 * n + 1) =
          (P n : PowerSeries ℤ) :=
  MelvinMorton.existsUnique_coeff_mul_pow_of_isClosure w K h

/-- A knot, the closure of the braid of a word, has exactly one integral Melvin–Morton
expansion. -/
theorem existsUnique_isIntegralExpansion_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃! F : PowerSeries (PowerSeries ℤ), IsIntegralExpansion m w F := by
  obtain ⟨-, ⟨F, -, hF, -⟩, -⟩ := MelvinMorton.existsUnique_coeff_mul_pow_of_isClosure w K h
  exact ⟨F, hF, fun G hG => hG.unique hF⟩

/-- **The Melvin–Morton conjecture for the expansion.**  For a knot `K`, the closure of the
braid of a word `w`, the part free of `q - 1` of the integral Melvin–Morton expansion is the
inverse of the Alexander polynomial of `K`, written as a polynomial `d` in `α² = t + t⁻¹ - 2`:
in Rozansky's theorem the first numerator is `P 0 = 1`. -/
theorem coeff_zero_mul_eq_one_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K)
    {F : PowerSeries (PowerSeries ℤ)} (hF : IsIntegralExpansion m w F) {d : Polynomial ℤ}
    (hd : Polynomial.aeval
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
      Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) :
    coeff 0 F * (d : PowerSeries ℤ) = 1 := by
  obtain ⟨hm, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w K h
  exact MelvinMorton.coeff_zero_mul_eq_one_of_isCycleOn hm w hcyc hF hd

/-- **The trefoil.**  The right-handed trefoil, the closure of `σ₀³` on two strands, has an
integral Melvin–Morton expansion `F`.  Its part free of `q - 1` is `1 / (1 + α²)`, the inverse
of the Alexander polynomial `t - 1 + t⁻¹ = 1 + α²` of the trefoil, and at
`α² = q² + q⁻² - 2` it gives the Jones polynomial `q + q³ - q⁴`. -/
theorem exists_isIntegralExpansion_trefoil :
    ∃ F : PowerSeries (PowerSeries ℤ),
      IsIntegralExpansion 2 [(0, true), (0, true), (0, true)] F ∧
      coeff 0 F * (1 + X) = 1 ∧
      specialize 2 F =
        expandAtOne (LaurentPolynomial.T 1 + LaurentPolynomial.T 3 - LaurentPolynomial.T 4) := by
  -- the word permutes the two strands in a single cycle
  have hcyc : (Braid.strandPerm
      ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))).IsCycleOn Set.univ := by
    have h : Braid.strandPerm ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) =
        Equiv.swap (0 : Fin 2) 1 := by
      decide
    have h2 : (Set.univ : Set (Fin 2)) = {0, 1} := by
      ext x
      fin_cases x <;> simp
    rw [h, h2]
    exact Equiv.Perm.isCycleOn_swap (by decide)
  -- its Alexander polynomial
  have hΔ : Burau.alexander
      (Braid.BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true), (0, true)])) =
      LaurentPolynomial.T (-1) - 1 + LaurentPolynomial.T 1 := by
    have h : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)]) =
        FreeGroup.of 0 ^ 3 := rfl
    rw [h, map_pow]
    exact Burau.alexander_trefoil
  obtain ⟨P, ⟨F, d, hF, hd, -⟩, -⟩ := MelvinMorton.existsUnique_coeff_mul_pow_of_isCycleOn
    (by norm_num : 0 < 2) _ hcyc
  refine ⟨F, hF, ?_, ?_⟩
  · have h1 := MelvinMorton.coeff_zero_mul_eq_one_of_isCycleOn (by norm_num : 0 < 2) _ hcyc hF hd
    have h2 : d = 1 + Polynomial.X := by
      apply LaurentPolynomial.aeval_T_add_T_neg_sub_two_injective
      rw [hd, hΔ, map_add, map_one, Polynomial.aeval_X]
      ring
    rw [h2] at h1
    simpa using h1
  · obtain ⟨J, hJ, hFam⟩ := hF
    rw [hFam 2 (by norm_num)]
    congr 1
    apply mapDomain_four_mul_injective
    rw [hJ 2 (by norm_num), ← mapDomain_trefoil_two, trefoil_two]

/-- The left-handed trefoil, the closure of `σ₀⁻³` on two strands, has an integral
Melvin–Morton expansion too, and at `α² = q² + q⁻² - 2` it gives the Jones polynomial
`q⁻¹ + q⁻³ - q⁻⁴` of the left-handed trefoil: the expansion is read in the variable `q` of the
Jones polynomial, not in `q⁻¹`. -/
theorem exists_isIntegralExpansion_trefoil_mirror :
    ∃ F : PowerSeries (PowerSeries ℤ),
      IsIntegralExpansion 2 [(0, false), (0, false), (0, false)] F ∧
      specialize 2 F = expandAtOne
        (LaurentPolynomial.T (-1) + LaurentPolynomial.T (-3) - LaurentPolynomial.T (-4)) := by
  have hcyc : (Braid.strandPerm
      ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool))).IsCycleOn Set.univ := by
    have h : Braid.strandPerm
        ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) =
        Equiv.swap (0 : Fin 2) 1 := by
      decide
    have h2 : (Set.univ : Set (Fin 2)) = {0, 1} := by
      ext x
      fin_cases x <;> simp
    rw [h, h2]
    exact Equiv.Perm.isCycleOn_swap (by decide)
  obtain ⟨P, ⟨F, d, hF, -, -⟩, -⟩ := MelvinMorton.existsUnique_coeff_mul_pow_of_isCycleOn
    (by norm_num : 0 < 2) _ hcyc
  refine ⟨F, hF, ?_⟩
  obtain ⟨J, hJ, hFam⟩ := hF
  rw [hFam 2 (by norm_num)]
  congr 1
  apply mapDomain_four_mul_injective
  rw [hJ 2 (by norm_num), normalized_two_trefoil_mirror,
    mapDomain_four_mul_eq_mapDomainRingHom, map_sub, map_add]
  simp only [← mapDomain_four_mul_eq_mapDomainRingHom, mapDomain_four_mul_T]
  norm_num

/-- The expansion tells a knot from its mirror image: an expansion of the right-handed trefoil
is not an expansion of the left-handed trefoil. -/
theorem not_isIntegralExpansion_trefoil_mirror {F : PowerSeries (PowerSeries ℤ)}
    (h : IsIntegralExpansion 2 [(0, true), (0, true), (0, true)] F) :
    ¬ IsIntegralExpansion 2 [(0, false), (0, false), (0, false)] F := fun h' =>
  normalized_two_trefoil_ne_mirror (normalized_eq_of_isIntegralExpansion h h' 2 (by norm_num))

/-- **The figure-eight knot.**  The closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands has an
integral Melvin–Morton expansion, and its part free of `q - 1` is `1 / (1 - α²)`, the inverse
of the Alexander polynomial `-t + 3 - t⁻¹ = 1 - α²` of the figure-eight knot. -/
theorem exists_isIntegralExpansion_figureEight :
    ∃ F : PowerSeries (PowerSeries ℤ),
      IsIntegralExpansion 3 [(0, true), (1, false), (0, true), (1, false)] F ∧
      coeff 0 F * (1 - X) = 1 := by
  -- the word permutes the three strands in a single cycle
  have hcyc : (Braid.strandPerm ([(0, true), (1, false), (0, true), (1, false)] :
      List (Fin (3 - 1) × Bool))).IsCycleOn Set.univ := by
    have h : Braid.strandPerm ([(0, true), (1, false), (0, true), (1, false)] :
        List (Fin (3 - 1) × Bool)) = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by
      decide
    have key : ∀ x y : Fin 3, ∃ i : Fin 3,
        ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ^ (i : ℕ)) x = y := by
      decide
    rw [h]
    refine ⟨(Equiv.bijective _).bijOn_univ, fun x _ y _ => ?_⟩
    obtain ⟨i, hi⟩ := key x y
    exact ⟨(i : ℕ), by rw [zpow_natCast]; exact hi⟩
  -- its Alexander polynomial
  have hΔ : Burau.alexander (Braid.BraidGroup.mk 3
      (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)])) =
      -LaurentPolynomial.T (-1) + 3 - LaurentPolynomial.T 1 := by
    have h : (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, false), (0, true), (1, false)]) =
        FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := rfl
    rw [h, map_mul, map_mul, map_mul, map_inv]
    exact Burau.alexander_figureEight
  obtain ⟨P, ⟨F, d, hF, hd, -⟩, -⟩ := MelvinMorton.existsUnique_coeff_mul_pow_of_isCycleOn
    (by norm_num : 0 < 3) _ hcyc
  refine ⟨F, hF, ?_⟩
  have h1 := MelvinMorton.coeff_zero_mul_eq_one_of_isCycleOn (by norm_num : 0 < 3) _ hcyc hF hd
  have h2 : d = 1 - Polynomial.X := by
    apply LaurentPolynomial.aeval_T_add_T_neg_sub_two_injective
    rw [hd, hΔ, map_sub, map_one, Polynomial.aeval_X]
    ring
  rw [h2] at h1
  simpa using h1

end MelvinMortonSanity
