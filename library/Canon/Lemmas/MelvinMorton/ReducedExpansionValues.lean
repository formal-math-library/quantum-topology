/-
The Melvin–Morton coefficients `D_{m,n}` of the unknot and of the trefoils.
-/
import Canon.MelvinMorton.ReducedExpansion
import Canon.Lemmas.MelvinMorton.ColourExpansion

/-!
# Values of the Melvin–Morton coefficients `D_{m,n}`

The coefficients `MelvinMorton.reducedExpansionCoeff K m n` of a knot `K` of the 3-sphere are read
off any polynomial that gives the coefficient of `(q - 1)ⁿ` in the reduced coloured Jones
polynomials of `K` as its values at the squares of the colours. This file records them for the
unknot and, up to the order `3` in `q - 1`, for the two trefoils.
-/

open scoped Manifold

namespace MelvinMorton

open PowerSeries

/-- If the coefficient of `(q - 1)ⁿ` in the reduced coloured Jones polynomial of the knot `K` is
`Q(N²)` for all colours `N ≥ 1`, then `D_{m,n}(K)` is the coefficient of the `m`-th power in
`Q`. -/
theorem reducedExpansionCoeff_eq_coeff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ)
    (Q : Polynomial ℚ)
    (h : ∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N ∧
        ((coeff n (expandAtOne V) : ℤ) : ℚ) = Q.eval ((N : ℚ) ^ 2)) (m : ℕ) :
    reducedExpansionCoeff K m n = Q.coeff m := by
  have hex := existsUnique_polynomial_coeff_expandAtOne_ofLink K n
  rw [reducedExpansionCoeff, dif_pos hex, ← hex.choose_spec.2 Q h]

/-- The Melvin–Morton bound: `D_{m,n}(K) = 0` for `2 m > n`. -/
theorem reducedExpansionCoeff_eq_zero_of_lt
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {m n : ℕ}
    (h : n < 2 * m) : reducedExpansionCoeff K m n = 0 := by
  obtain ⟨P, hP, hPN⟩ := exists_polynomial_coeff_expandAtOne_ofLink K n
  rw [reducedExpansionCoeff_eq_coeff K n P hPN]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- The unknot has `D_{0,0} = 1`, and all its other coefficients vanish. -/
theorem reducedExpansionCoeff_unknot (m n : ℕ) :
    reducedExpansionCoeff Knot.unknot.toSphere m n = if m = 0 ∧ n = 0 then 1 else 0 := by
  rw [reducedExpansionCoeff_eq_coeff Knot.unknot.toSphere n (Polynomial.C (if n = 0 then 1 else 0))
    fun N hN => ⟨1, by rw [mapDomain_four_mul_one, ofLink_unknot N hN],
      by rw [map_one, coeff_one, Polynomial.eval_C]; split_ifs <;> simp⟩,
    Polynomial.coeff_C]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

/-- The right-handed trefoil has `D_{0,2} = 1`, `D_{1,2} = -1`, `D_{0,3} = -3` and
`D_{1,3} = 3`. -/
theorem reducedExpansionCoeff_rightTrefoil :
    (reducedExpansionCoeff Knot.rightTrefoil.toSphere 0 2 = 1 ∧
        reducedExpansionCoeff Knot.rightTrefoil.toSphere 1 2 = -1) ∧
      reducedExpansionCoeff Knot.rightTrefoil.toSphere 0 3 = -3 ∧
        reducedExpansionCoeff Knot.rightTrefoil.toSphere 1 3 = 3 := by
  have h2 := existsUnique_polynomial_coeff_expandAtOne_ofLink Knot.rightTrefoil.toSphere 2
  have h3 := existsUnique_polynomial_coeff_expandAtOne_ofLink Knot.rightTrefoil.toSphere 3
  have e2 := eq_of_forall_rightTrefoil.1 h2.choose_spec.1
  have e3 := eq_of_forall_rightTrefoil.2 h3.choose_spec.1
  simp only [reducedExpansionCoeff_eq_coeff _ _ _ h2.choose_spec.1,
    reducedExpansionCoeff_eq_coeff _ _ _ h3.choose_spec.1, e2, e3, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- The left-handed trefoil has `D_{0,2} = 1`, `D_{1,2} = -1`, `D_{0,3} = 1` and
`D_{1,3} = -1`. -/
theorem reducedExpansionCoeff_leftTrefoil :
    (reducedExpansionCoeff Knot.leftTrefoil.toSphere 0 2 = 1 ∧
        reducedExpansionCoeff Knot.leftTrefoil.toSphere 1 2 = -1) ∧
      reducedExpansionCoeff Knot.leftTrefoil.toSphere 0 3 = 1 ∧
        reducedExpansionCoeff Knot.leftTrefoil.toSphere 1 3 = -1 := by
  have h2 := existsUnique_polynomial_coeff_expandAtOne_ofLink Knot.leftTrefoil.toSphere 2
  have h3 := existsUnique_polynomial_coeff_expandAtOne_ofLink Knot.leftTrefoil.toSphere 3
  have e2 := eq_of_forall_leftTrefoil (Or.inl rfl) h2.choose_spec.1
  have e3 := eq_of_forall_leftTrefoil (Or.inr rfl) h3.choose_spec.1
  simp only [reducedExpansionCoeff_eq_coeff _ _ _ h2.choose_spec.1,
    reducedExpansionCoeff_eq_coeff _ _ _ h3.choose_spec.1, e2, e3, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

end MelvinMorton
