/-
Quotients `(v^a - v^{-a}) / (v^c - v^{-c})` of rational functions and their products over the
positive roots of the types `A₁`, `A₂` and `B₂`.
-/
import Canon.Lemmas.RootSystem.SmallRank
import Canon.QuantumInvariant.WeightForm
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Products of quantum ratios

For integers `a` and `c ≠ 0` the rational function `(v^a - v^{-a}) / (v^c - v^{-c})` of the
variable `v` is the quotient `[a] / [c]` of two quantum integers.  This file holds the products
of such quotients that occur as quantum dimensions in rank one and two, written out as Laurent
polynomials, the degree of a product of rational functions, and the facts on the Cartan data
`typeA 1`, `typeA 2` and `typeB2` that go with them.

* `RatFunc.intDegree_X_zpow_sub_X_zpow_neg`, `RatFunc.intDegree_X_zpow_sub_X_zpow_neg_of_neg`,
  `RatFunc.X_zpow_sub_X_zpow_neg_ne_zero`, `RatFunc.intDegree_quantumRatio`,
  `RatFunc.quantumRatio_ne_zero`: for an integer `a > 0` the rational function `v^a - v^{-a}` has
  degree `a`, for `a < 0` it has degree `-a`, and for `a ≠ 0` it is not zero; the degree of a
  quotient of two of them, which is not zero.
* `RatFunc.quantumRatio_two_one`, `RatFunc.quantumRatio_a2_fundamental`,
  `RatFunc.quantumRatio_a2_adjoint`, `RatFunc.quantumRatio_b2_vector`,
  `RatFunc.quantumRatio_b2_spin`: the Laurent polynomials `v + v⁻¹`, `v² + 1 + v⁻²`,
  `v⁴ + 2 v² + 2 + 2 v⁻² + v⁻⁴`, `v⁶ + v² + 1 + v⁻² + v⁻⁶` and `v⁴ + v² + v⁻² + v⁻⁴` as products
  of quotients.
* `RatFunc.intDegree_prod`: the degree of a finite product of nonzero rational functions;
  `RatFunc.intDegree_X_add_inv`, `RatFunc.intDegree_b2_vector`: the degrees `1` and `6` of
  `v + v⁻¹` and of `v⁶ + v² + 1 + v⁻² + v⁻⁶`.
* `QuantumGroup.CartanDatum.isSimple_typeA1`, `isSimple_typeA2`, `isSimple_typeB2`: the three
  data are simple, with a symmetrizer equal to `1`.
* `QuantumGroup.CartanDatum.roots_typeA1`: the two roots of type `A₁` as a finite set.
-/

namespace RatFunc

/-- For a natural number `n`, the rational function `v^n - v^{-n}` is the quotient of the
polynomials `v^{2n} - 1` and `v^n`. -/
theorem X_zpow_sub_X_zpow_neg (n : ℕ) :
    (X : RatFunc ℚ) ^ (n : ℤ) - X ^ (-(n : ℤ)) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ (2 * n) - 1) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n) := by
  have hX : (X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [zpow_neg, zpow_natCast, map_sub, map_pow, map_pow, map_one, RatFunc.algebraMap_X]
  field_simp
  ring

/-- For an integer `a > 0`, the rational function `v^a - v^{-a}` has degree `a`. -/
theorem intDegree_X_zpow_sub_X_zpow_neg {a : ℤ} (ha : 0 < a) :
    ((X : RatFunc ℚ) ^ a - X ^ (-a)).intDegree = a := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
  have hn : 0 < n := by exact_mod_cast ha
  have h1 : (Polynomial.X ^ (2 * n) - 1 : Polynomial ℚ) ≠ 0 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at this
    omega
  have h2 : (Polynomial.X ^ n : Polynomial ℚ) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  rw [X_zpow_sub_X_zpow_neg, intDegree_div, intDegree_polynomial, intDegree_polynomial,
    ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_pow]
  · push_cast
    ring
  · exact (map_ne_zero_iff _ (algebraMap_injective ℚ)).2 h1
  · exact (map_ne_zero_iff _ (algebraMap_injective ℚ)).2 h2

/-- For an integer `a < 0`, the rational function `v^a - v^{-a}` has degree `-a`. -/
theorem intDegree_X_zpow_sub_X_zpow_neg_of_neg {a : ℤ} (ha : a < 0) :
    ((X : RatFunc ℚ) ^ a - X ^ (-a)).intDegree = -a := by
  have h := intDegree_X_zpow_sub_X_zpow_neg (a := -a) (by omega)
  rwa [neg_neg, ← neg_sub, intDegree_neg] at h

/-- For an integer `a ≠ 0`, the rational function `v^a - v^{-a}` is not zero. -/
theorem X_zpow_sub_X_zpow_neg_ne_zero {a : ℤ} (ha : a ≠ 0) :
    (X : RatFunc ℚ) ^ a - X ^ (-a) ≠ 0 := by
  intro h
  rcases lt_or_gt_of_ne ha with h0 | h0
  · have h1 := intDegree_X_zpow_sub_X_zpow_neg (a := -a) (by omega)
    rw [neg_neg, ← neg_sub, h, neg_zero, intDegree_zero] at h1
    omega
  · have h1 := intDegree_X_zpow_sub_X_zpow_neg h0
    rw [h, intDegree_zero] at h1
    omega

/-- The degree of a quotient `(v^a - v^{-a}) / (v^c - v^{-c})` with `a, c > 0` is `a - c`. -/
theorem intDegree_quantumRatio {a c : ℤ} (ha : 0 < a) (hc : 0 < c) :
    (((X : RatFunc ℚ) ^ a - X ^ (-a)) / (X ^ c - X ^ (-c))).intDegree = a - c := by
  rw [intDegree_div (X_zpow_sub_X_zpow_neg_ne_zero ha.ne') (X_zpow_sub_X_zpow_neg_ne_zero hc.ne'),
    intDegree_X_zpow_sub_X_zpow_neg ha, intDegree_X_zpow_sub_X_zpow_neg hc]

/-- A quotient `(v^a - v^{-a}) / (v^c - v^{-c})` with `a, c ≠ 0` is not zero. -/
theorem quantumRatio_ne_zero {a c : ℤ} (ha : a ≠ 0) (hc : c ≠ 0) :
    ((X : RatFunc ℚ) ^ a - X ^ (-a)) / (X ^ c - X ^ (-c)) ≠ 0 :=
  div_ne_zero (X_zpow_sub_X_zpow_neg_ne_zero ha) (X_zpow_sub_X_zpow_neg_ne_zero hc)

/-- The quantum integer `[2] = (v² - v⁻²) / (v - v⁻¹)` is `v + v⁻¹`. -/
theorem quantumRatio_two_one :
    ((X : RatFunc ℚ) ^ (2 : ℤ) - X ^ (-2 : ℤ)) / (X ^ (1 : ℤ) - X ^ (-1 : ℤ)) = X + X⁻¹ := by
  have hX : (X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [div_eq_iff (X_zpow_sub_X_zpow_neg_ne_zero one_ne_zero)]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The quotient `[3] [2] / ([2] [1])` is `v² + 1 + v⁻²`. -/
theorem quantumRatio_a2_fundamental :
    ((X : RatFunc ℚ) ^ (3 : ℤ) - X ^ (-3 : ℤ)) / (X ^ (2 : ℤ) - X ^ (-2 : ℤ)) *
      ((X ^ (2 : ℤ) - X ^ (-2 : ℤ)) / (X ^ (1 : ℤ) - X ^ (-1 : ℤ))) =
      X ^ 2 + 1 + (X ^ 2)⁻¹ := by
  have hX : (X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have d1 : (X : RatFunc ℚ) ^ (1 : ℤ) - X ^ (-1 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero one_ne_zero
  have d2 : (X : RatFunc ℚ) ^ (2 : ℤ) - X ^ (-2 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero two_ne_zero
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero d2 d1)]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The quotient `[4] [2] [2] / ([2] [1] [1])` is `v⁴ + 2 v² + 2 + 2 v⁻² + v⁻⁴`. -/
theorem quantumRatio_a2_adjoint :
    ((X : RatFunc ℚ) ^ (4 : ℤ) - X ^ (-4 : ℤ)) / (X ^ (2 : ℤ) - X ^ (-2 : ℤ)) *
      ((X ^ (2 : ℤ) - X ^ (-2 : ℤ)) / (X ^ (1 : ℤ) - X ^ (-1 : ℤ)) *
        ((X ^ (2 : ℤ) - X ^ (-2 : ℤ)) / (X ^ (1 : ℤ) - X ^ (-1 : ℤ)))) =
      X ^ 4 + 2 * X ^ 2 + 2 + 2 * (X ^ 2)⁻¹ + (X ^ 4)⁻¹ := by
  have hX : (X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have d1 : (X : RatFunc ℚ) ^ (1 : ℤ) - X ^ (-1 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero one_ne_zero
  have d2 : (X : RatFunc ℚ) ^ (2 : ℤ) - X ^ (-2 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero two_ne_zero
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero d2 (mul_ne_zero d1 d1))]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The quotient `[6] [5] [4] [1] / ([4] [3] [2] [1])` is `v⁶ + v² + 1 + v⁻² + v⁻⁶`. -/
theorem quantumRatio_b2_vector :
    ((X : RatFunc ℚ) ^ (6 : ℤ) - X ^ (-6 : ℤ)) / (X ^ (4 : ℤ) - X ^ (-4 : ℤ)) *
      ((X ^ (5 : ℤ) - X ^ (-5 : ℤ)) / (X ^ (3 : ℤ) - X ^ (-3 : ℤ)) *
        ((X ^ (4 : ℤ) - X ^ (-4 : ℤ)) / (X ^ (2 : ℤ) - X ^ (-2 : ℤ)) *
          ((X ^ (1 : ℤ) - X ^ (-1 : ℤ)) / (X ^ (1 : ℤ) - X ^ (-1 : ℤ))))) =
      X ^ 6 + X ^ 2 + 1 + (X ^ 2)⁻¹ + (X ^ 6)⁻¹ := by
  have hX : (X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have d1 : (X : RatFunc ℚ) ^ (1 : ℤ) - X ^ (-1 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero one_ne_zero
  have d2 : (X : RatFunc ℚ) ^ (2 : ℤ) - X ^ (-2 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero two_ne_zero
  have d3 : (X : RatFunc ℚ) ^ (3 : ℤ) - X ^ (-3 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero three_ne_zero
  have d4 : (X : RatFunc ℚ) ^ (4 : ℤ) - X ^ (-4 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero four_ne_zero
  rw [div_self d1, mul_one, div_mul_div_comm, div_mul_div_comm,
    div_eq_iff (mul_ne_zero d4 (mul_ne_zero d3 d2))]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The quotient `[6] [4] [2] [2] / ([4] [3] [2] [1])` is `v⁴ + v² + v⁻² + v⁻⁴`. -/
theorem quantumRatio_b2_spin :
    ((X : RatFunc ℚ) ^ (6 : ℤ) - X ^ (-6 : ℤ)) / (X ^ (4 : ℤ) - X ^ (-4 : ℤ)) *
      ((X ^ (4 : ℤ) - X ^ (-4 : ℤ)) / (X ^ (3 : ℤ) - X ^ (-3 : ℤ)) *
        ((X ^ (2 : ℤ) - X ^ (-2 : ℤ)) / (X ^ (2 : ℤ) - X ^ (-2 : ℤ)) *
          ((X ^ (2 : ℤ) - X ^ (-2 : ℤ)) / (X ^ (1 : ℤ) - X ^ (-1 : ℤ))))) =
      X ^ 4 + X ^ 2 + (X ^ 2)⁻¹ + (X ^ 4)⁻¹ := by
  have hX : (X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have d1 : (X : RatFunc ℚ) ^ (1 : ℤ) - X ^ (-1 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero one_ne_zero
  have d2 : (X : RatFunc ℚ) ^ (2 : ℤ) - X ^ (-2 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero two_ne_zero
  have d3 : (X : RatFunc ℚ) ^ (3 : ℤ) - X ^ (-3 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero three_ne_zero
  have d4 : (X : RatFunc ℚ) ^ (4 : ℤ) - X ^ (-4 : ℤ) ≠ 0 :=
    X_zpow_sub_X_zpow_neg_ne_zero four_ne_zero
  rw [div_self d2, one_mul, div_mul_div_comm, div_mul_div_comm,
    div_eq_iff (mul_ne_zero d4 (mul_ne_zero d3 d1))]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The degree of a finite product of nonzero rational functions is the sum of the degrees. -/
theorem intDegree_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).intDegree = ∑ i ∈ s, (f i).intDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      intDegree_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- The Laurent polynomial `v + v⁻¹` has degree `1`. -/
theorem intDegree_X_add_inv : ((X : RatFunc ℚ) + X⁻¹).intDegree = 1 := by
  rw [← quantumRatio_two_one, intDegree_quantumRatio two_pos one_pos]
  norm_num

/-- The Laurent polynomial `v⁶ + v² + 1 + v⁻² + v⁻⁶` has degree `6`. -/
theorem intDegree_b2_vector :
    ((X : RatFunc ℚ) ^ 6 + X ^ 2 + 1 + (X ^ 2)⁻¹ + (X ^ 6)⁻¹).intDegree = 6 := by
  have n1 := quantumRatio_ne_zero (a := 6) (c := 4) (by norm_num) (by norm_num)
  have n2 := quantumRatio_ne_zero (a := 5) (c := 3) (by norm_num) (by norm_num)
  have n3 := quantumRatio_ne_zero (a := 4) (c := 2) (by norm_num) (by norm_num)
  have n4 := quantumRatio_ne_zero (a := 1) (c := 1) (by norm_num) (by norm_num)
  rw [← quantumRatio_b2_vector, intDegree_mul n1 (mul_ne_zero n2 (mul_ne_zero n3 n4)),
    intDegree_mul n2 (mul_ne_zero n3 n4), intDegree_mul n3 n4,
    intDegree_quantumRatio (by norm_num) (by norm_num),
    intDegree_quantumRatio (by norm_num) (by norm_num),
    intDegree_quantumRatio (by norm_num) (by norm_num),
    intDegree_quantumRatio (by norm_num) (by norm_num)]
  norm_num

end RatFunc

namespace QuantumGroup

namespace CartanDatum

/-- Type `A₁` is the Cartan datum of a simple Lie algebra. -/
theorem isSimple_typeA1 : (typeA 1).IsSimple :=
  ⟨typeA1_isFiniteType_and_isIndecomposable.1, typeA1_isFiniteType_and_isIndecomposable.2, 0,
    rfl⟩

/-- Type `A₂` is the Cartan datum of a simple Lie algebra. -/
theorem isSimple_typeA2 : (typeA 2).IsSimple :=
  ⟨typeA2_isFiniteType_and_isIndecomposable.1, typeA2_isFiniteType_and_isIndecomposable.2, 0,
    rfl⟩

/-- Type `B₂` is the Cartan datum of a simple Lie algebra, with the short simple root of square
length `2`. -/
theorem isSimple_typeB2 : typeB2.IsSimple :=
  ⟨typeB2_isFiniteType_and_isIndecomposable.1, typeB2_isFiniteType_and_isIndecomposable.2, 0,
    rfl⟩

/-- The two roots of type `A₁`, as a finite set. -/
theorem roots_typeA1 : (typeA 1).roots = ↑({![1], ![-1]} : Finset (Fin 1 → ℤ)) := by
  ext β
  rw [mem_roots_typeA1]
  simp

end CartanDatum

end QuantumGroup
