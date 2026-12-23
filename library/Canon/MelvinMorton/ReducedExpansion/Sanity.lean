/-
Tests of the Melvin–Morton expansion of a knot in powers of the colour and of `q - 1`.
-/
import Canon.MelvinMorton.ReducedExpansion
import Canon.Lemmas.MelvinMorton.ColourExpansion

/-!
# Tests of the Melvin–Morton expansion in powers of the colour and of `q - 1`

The first tests show that the coefficients `MelvinMorton.reducedExpansionCoeff K m n` exist for
every knot of the 3-sphere and are the only numbers with the two properties that define them:
for each `n` finitely many are different from `0`, and they give the coefficient of `(q - 1)ⁿ` in
the reduced coloured Jones polynomial of every colour `N ≥ 1` as `∑_m D_{m,n}(K) N^{2m}`. Then
come the vanishing of `D_{m,n}(K)` for `2 m > n`, the invariance under isotopy, the colour `1`,
the values for the unknot and for the two trefoils, which the expansion tells apart, and the
integrality of the sums `∑_m D_{m,n}(K) N^{2m}`.
-/

namespace MelvinMorton.ReducedExpansionSanity

open Finset PowerSeries
open scoped Manifold

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### The coefficients exist and are unique -/

/-- The condition in the definition holds for every knot of the 3-sphere: exactly one polynomial
with rational coefficients gives, for all colours `N ≥ 1`, the coefficient of `(q - 1)ⁿ` in the
reduced coloured Jones polynomial as its value at `N²`. The default value is not used. -/
theorem existsUnique
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) :
    ∃! P : Polynomial ℚ, ∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N ∧
        ((coeff n (expandAtOne V) : ℤ) : ℚ) = P.eval ((N : ℚ) ^ 2) :=
  existsUnique_polynomial_coeff_expandAtOne_ofLink K n

/-- The numbers `D_{m,n}(K)`, `m = 0, 1, …`, are the coefficients of the polynomial singled out
by the condition. -/
theorem reducedExpansionCoeff_eq_coeff_choose
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m n : ℕ) :
    reducedExpansionCoeff K m n = (existsUnique K n).choose.coeff m := by
  rw [reducedExpansionCoeff, dif_pos (existsUnique K n)]

/-- One polynomial is enough to find the coefficients: if the coefficient of `(q - 1)ⁿ` in the
reduced coloured Jones polynomial of the knot `K` is `Q(N²)` for all colours `N ≥ 1`, then
`D_{m,n}(K)` is the coefficient of the `m`-th power in `Q`. -/
theorem eq_coeff_of_forall
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ)
    (Q : Polynomial ℚ)
    (h : ∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N ∧
        ((coeff n (expandAtOne V) : ℤ) : ℚ) = Q.eval ((N : ℚ) ^ 2)) (m : ℕ) :
    reducedExpansionCoeff K m n = Q.coeff m := by
  rw [reducedExpansionCoeff_eq_coeff_choose, ← (existsUnique K n).choose_spec.2 Q h]

/-- The Melvin–Morton bound: `D_{m,n}(K) = 0` for `2 m > n`, so that the coefficient of
`(q - 1)ⁿ` is a polynomial of degree at most `n / 2` in `N²`. -/
theorem eq_zero_of_lt
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {m n : ℕ}
    (h : n < 2 * m) : reducedExpansionCoeff K m n = 0 := by
  obtain ⟨P, hP, hPN⟩ := exists_polynomial_coeff_expandAtOne_ofLink K n
  rw [eq_coeff_of_forall K n P hPN]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- For each `n` only finitely many of the numbers `D_{m,n}(K)` are different from `0`: the
first of the two conditions on the coefficients of the expansion. -/
theorem finite_setOf_ne_zero
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) :
    {m : ℕ | reducedExpansionCoeff K m n ≠ 0}.Finite := by
  refine (Set.finite_Iic (n / 2)).subset fun m hm => ?_
  by_contra hlt
  exact hm (eq_zero_of_lt K (by rw [Set.mem_Iic] at hlt; omega))

/-- The defining identity. Let `V` be the reduced coloured Jones polynomial of the knot `K` for a
colour `N ≥ 1` as a Laurent polynomial in `q`, so that `V` with `T⁴` in place of `q` is
`ColoredJones.ofLink K N`. Then the coefficient of `(q - 1)ⁿ` in `V` is
`∑_{m ≤ n / 2} D_{m,n}(K) N^{2m}`. -/
theorem coeff_expandAtOne_eq_sum
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n N : ℕ)
    (hN : 1 ≤ N) {V : LaurentPolynomial ℤ}
    (hV : AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N) :
    ((coeff n (expandAtOne V) : ℤ) : ℚ) =
      ∑ m ∈ range (n / 2 + 1), reducedExpansionCoeff K m n * (N : ℚ) ^ (2 * m) := by
  obtain ⟨P, hP, hPN⟩ := exists_polynomial_coeff_expandAtOne_ofLink K n
  obtain ⟨V', hV', hc⟩ := hPN N hN
  have hVV : V = V' := mapDomain_four_mul_injective (hV.trans hV'.symm)
  rw [hVV, hc, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  exact sum_congr rfl fun m _ => by rw [eq_coeff_of_forall K n P hPN, pow_mul]

/-- The reduced coloured Jones polynomial of a knot of the 3-sphere is a Laurent polynomial `V`
in `q` for every colour `N ≥ 1`, and the coefficients of its expansion in powers of `q - 1` are
the sums `∑_m D_{m,n}(K) N^{2m}` over all `m`: the second of the two conditions on the
coefficients of the expansion. -/
theorem exists_coeff_expandAtOne_eq_finsum
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ)
    (hN : 1 ≤ N) :
    ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N ∧
        ∀ n : ℕ, ((coeff n (expandAtOne V) : ℤ) : ℚ) =
          ∑ᶠ m : ℕ, reducedExpansionCoeff K m n * (N : ℚ) ^ (2 * m) := by
  obtain ⟨J, F, hJ, -⟩ := exists_isFamilyExpansion_ofLink K
  refine ⟨J N, hJ N hN, fun n => ?_⟩
  rw [coeff_expandAtOne_eq_sum K n N hN (hJ N hN)]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  rw [Function.mem_support] at hm
  rw [coe_range, Set.mem_Iio]
  by_contra hlt
  exact hm (by rw [eq_zero_of_lt K (by omega), zero_mul])

/-- Such numbers are unique: if for some `n` finitely many numbers `D m` are different from `0`
and the coefficient of `(q - 1)ⁿ` in the reduced coloured Jones polynomial of `K` is
`∑_m D m N^{2m}` for every colour `N ≥ 1`, then `D m = D_{m,n}(K)` for all `m`. -/
theorem eq_of_forall_finsum
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ)
    (D : ℕ → ℚ) (hD : {m : ℕ | D m ≠ 0}.Finite)
    (h : ∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N ∧
        ((coeff n (expandAtOne V) : ℤ) : ℚ) = ∑ᶠ m : ℕ, D m * (N : ℚ) ^ (2 * m)) (m : ℕ) :
    reducedExpansionCoeff K m n = D m := by
  have hQ : ∀ x : ℚ, (∑ i ∈ hD.toFinset, Polynomial.monomial i (D i)).eval x =
      ∑ᶠ i : ℕ, D i * x ^ i := by
    intro x
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    rw [Function.mem_support] at hi
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    exact fun h0 => hi (by rw [h0, zero_mul])
  rw [eq_coeff_of_forall K n (∑ i ∈ hD.toFinset, Polynomial.monomial i (D i)) fun N hN => by
    obtain ⟨V, hV, hc⟩ := h N hN
    refine ⟨V, hV, ?_⟩
    rw [hc, hQ]
    exact finsum_congr fun i => by rw [pow_mul]]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [sum_ite_eq' hD.toFinset m D]
  split_ifs with hm
  · rfl
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hm
    exact hm.symm

/-- The coefficients are invariants of knots: isotopic knots of the 3-sphere have the same
`D_{m,n}`. -/
theorem eq_of_isotopic (h : K.IsotopicB K') (m n : ℕ) :
    reducedExpansionCoeff K m n = reducedExpansionCoeff K' m n := by
  rw [reducedExpansionCoeff_eq_coeff_choose K' m n]
  refine eq_coeff_of_forall K n _ (fun N hN => ?_) m
  rw [ofLink_eq_of_isotopic h N]
  exact (existsUnique K' n).choose_spec.1 N hN

/-! ### The colour `1` and the value at `q = 1` -/

/-- For the colour `1` the reduced coloured Jones polynomial is `1`, so the numbers
`D_{m,n}(K)`, `m ≤ n / 2`, add up to `1` for `n = 0` and to `0` for `n ≥ 1`. -/
theorem sum_eq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) :
    ∑ m ∈ range (n / 2 + 1), reducedExpansionCoeff K m n = if n = 0 then 1 else 0 := by
  have h1 := coeff_expandAtOne_eq_sum K n 1 le_rfl (V := 1)
    (by rw [mapDomain_four_mul_one, ofLink_colour_one])
  rw [map_one, coeff_one] at h1
  simp only [Nat.cast_one, one_pow, mul_one] at h1
  rw [← h1]
  split_ifs <;> simp

/-- Every knot has `D_{0,0} = 1`: at `q = 1` the reduced coloured Jones polynomial of every
colour is `1`. -/
theorem zero_zero
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    reducedExpansionCoeff K 0 0 = 1 := by
  simpa using sum_eq K 0

/-- No knot has a term of the first order in `q - 1`: `D_{0,1} = 0`. -/
theorem zero_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    reducedExpansionCoeff K 0 1 = 0 := by
  simpa using sum_eq K 1

/-! ### The unknot -/

/-- The Melvin–Morton expansion of the unknot is `1`: its reduced coloured Jones polynomials are
all `1`. -/
theorem unknot (m n : ℕ) :
    reducedExpansionCoeff Knot.unknot.toSphere m n = if m = 0 ∧ n = 0 then 1 else 0 := by
  rw [eq_coeff_of_forall Knot.unknot.toSphere n (Polynomial.C (if n = 0 then 1 else 0))
    fun N hN => ⟨1, by rw [mapDomain_four_mul_one, ofLink_unknot N hN],
      by rw [map_one, coeff_one, Polynomial.eval_C]; split_ifs <;> simp⟩,
    Polynomial.coeff_C]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

/-! ### The trefoils -/

/-- The coefficients of the right-handed trefoil up to the order `3` in `q - 1`:
`V_N = 1 - (N² - 1) h² + 3 (N² - 1) h³ + …`. They are found from the Jones polynomial
`q⁻¹ + q⁻³ - q⁻⁴` of the colour `2` and the polynomial `1` of the colour `1`. -/
theorem rightTrefoil :
    (reducedExpansionCoeff Knot.rightTrefoil.toSphere 0 2 = 1 ∧
        reducedExpansionCoeff Knot.rightTrefoil.toSphere 1 2 = -1) ∧
      reducedExpansionCoeff Knot.rightTrefoil.toSphere 0 3 = -3 ∧
        reducedExpansionCoeff Knot.rightTrefoil.toSphere 1 3 = 3 := by
  have h2 := eq_of_forall_rightTrefoil.1 (existsUnique Knot.rightTrefoil.toSphere 2).choose_spec.1
  have h3 := eq_of_forall_rightTrefoil.2 (existsUnique Knot.rightTrefoil.toSphere 3).choose_spec.1
  simp only [reducedExpansionCoeff_eq_coeff_choose, h2, h3, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- The coefficients of the left-handed trefoil up to the order `3` in `q - 1`:
`V_N = 1 - (N² - 1) h² - (N² - 1) h³ + …`, from the Jones polynomial `q + q³ - q⁴` of the colour
`2` and the polynomial `1` of the colour `1`. -/
theorem leftTrefoil :
    (reducedExpansionCoeff Knot.leftTrefoil.toSphere 0 2 = 1 ∧
        reducedExpansionCoeff Knot.leftTrefoil.toSphere 1 2 = -1) ∧
      reducedExpansionCoeff Knot.leftTrefoil.toSphere 0 3 = 1 ∧
        reducedExpansionCoeff Knot.leftTrefoil.toSphere 1 3 = -1 := by
  have h2 := eq_of_forall_leftTrefoil (Or.inl rfl)
    (existsUnique Knot.leftTrefoil.toSphere 2).choose_spec.1
  have h3 := eq_of_forall_leftTrefoil (Or.inr rfl)
    (existsUnique Knot.leftTrefoil.toSphere 3).choose_spec.1
  simp only [reducedExpansionCoeff_eq_coeff_choose, h2, h3, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- The expansion tells the right-handed trefoil from the unknot and from the left-handed
trefoil: the unknot has `D_{1,2} = 0`, both trefoils have `D_{1,2} = -1`, and the two trefoils
differ in `D_{1,3}`. -/
theorem rightTrefoil_ne :
    reducedExpansionCoeff Knot.rightTrefoil.toSphere 1 2 ≠
        reducedExpansionCoeff Knot.unknot.toSphere 1 2 ∧
      reducedExpansionCoeff Knot.rightTrefoil.toSphere 1 3 ≠
        reducedExpansionCoeff Knot.leftTrefoil.toSphere 1 3 := by
  rw [rightTrefoil.1.2, rightTrefoil.2.2, leftTrefoil.2.2, unknot]
  norm_num

/-! ### Integrality -/

/-- The sums `∑_{m ≤ n / 2} D_{m,n}(K) N^{2m}` are integers for every colour `N ≥ 1`, although
the numbers `D_{m,n}(K)` need not be: the expansion of the reduced coloured Jones polynomial in
powers of `q - 1` has integer coefficients. -/
theorem exists_int_sum_eq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n N : ℕ)
    (hN : 1 ≤ N) :
    ∃ z : ℤ, ∑ m ∈ range (n / 2 + 1), reducedExpansionCoeff K m n * (N : ℚ) ^ (2 * m) = z := by
  obtain ⟨J, F, hJ, -⟩ := exists_isFamilyExpansion_ofLink K
  exact ⟨_, (coeff_expandAtOne_eq_sum K n N hN (hJ N hN)).symm⟩

end MelvinMorton.ReducedExpansionSanity
