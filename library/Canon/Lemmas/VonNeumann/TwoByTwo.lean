import Canon.Lemmas.VonNeumann.Centre
import Canon.Lemmas.VonNeumann.Functional

/-!
# Operators on `ℂ²`

Facts on the coordinate vectors `e₀`, `e₁` of `ℂ² = EuclideanSpace ℂ (Fin 2)` and on the algebra
of all operators on `ℂ²`, for the tests of the notions of factor, of its types and of tracial
state.

## Main statements

* `VonNeumannAlgebra.TwoByTwo.coe_allOperators_ne`: the algebra of all operators on `ℂ²` is not
  the algebra of scalars.
* `VonNeumannAlgebra.TwoByTwo.not_exists_isometry`: the projection onto the first coordinate is
  not the range projection of an isometry.
* `VonNeumannAlgebra.TwoByTwo.rankOne_mul_rankOne_ne`: two operators on `ℂ²` that do not commute.
* `VonNeumannAlgebra.TwoByTwo.sum_inner_mul_comm`: the sum of the two diagonal coefficients takes
  the same value on `x * y` and on `y * x`.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra.TwoByTwo

/-- The coordinate vectors of `ℂ²` are unit vectors. -/
theorem norm_single (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.single, PiLp.norm_single, norm_one]

/-- The two coordinate vectors of `ℂ²` are orthogonal. -/
theorem inner_single_zero_one :
    ⟪(EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ)⟫_ℂ = 0 := by
  simp [EuclideanSpace.inner_single_left]

/-- The two coordinate vectors of `ℂ²` are orthogonal. -/
theorem inner_single_one_zero :
    ⟪(EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ)⟫_ℂ = 0 := by
  simp [EuclideanSpace.inner_single_left]

/-- An operator on `ℂ²` that kills both coordinate vectors is zero. -/
theorem eq_zero_of_apply_single
    (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (h : ∀ i : Fin 2, x (EuclideanSpace.single i (1 : ℂ)) = 0) : x = 0 := by
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext fun i => ?_
  simpa using h i

/-- The algebra of all operators on `ℂ²` is not the algebra of scalar operators. -/
theorem coe_allOperators_ne :
    (allOperators (EuclideanSpace ℂ (Fin 2)) :
        Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ≠
      Set.range (algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  coe_ne_range_algebraMap _ (norm_single 0) (norm_single 1) inner_single_zero_one
    (mem_allOperators _)

/-- On `ℂ²` the projection onto the first coordinate is not the range projection of an
isometry. -/
theorem not_exists_isometry :
    ¬ ∃ v : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), star v * v = 1 ∧
      v * star v = InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) :=
  not_exists_mul_star_eq_rankOne (norm_single 0) (norm_single 1) inner_single_zero_one

/-- The rank-one operators `e₁ ↦ e₀` and `e₀ ↦ e₁` on `ℂ²` do not commute. -/
theorem rankOne_mul_rankOne_ne :
    InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) *
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) ≠
    InnerProductSpace.rankOne ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) *
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) :=
  VonNeumannAlgebra.rankOne_mul_rankOne_ne (norm_single 0) (norm_single 1) inner_single_zero_one

/-- The sum of the two diagonal coefficients of an operator on `ℂ²` takes the same value on
`x * y` and on `y * x`. -/
theorem sum_inner_mul_comm (x y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    ∑ i : Fin 2, ⟪(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
        (x * y) (EuclideanSpace.single i (1 : ℂ))⟫_ℂ =
      ∑ i : Fin 2, ⟪(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
        (y * x) (EuclideanSpace.single i (1 : ℂ))⟫_ℂ := by
  have h := sum_inner_commutator (EuclideanSpace.basisFun (Fin 2) ℂ) x y
  simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib,
    EuclideanSpace.basisFun_apply] at h
  exact sub_eq_zero.mp h

end VonNeumannAlgebra.TwoByTwo
