/-
Singular chains of single simplices are independent; the singular chains of a one-point space.
-/
import Canon.Lemmas.SingularHomology.ChainModule

/-!
# Chains of simplices are independent, and the chains of a one-point space

The integral singular chains carried by the singular simplices of a space form a basis of the
chains; in particular they are non-zero and pairwise different. A one-point space has exactly one
singular simplex in each dimension, and the boundary of its simplex of dimension `n` is the
alternating sum of `n + 1` copies of its simplex of dimension `n - 1`.

## Main results

* `AlgebraicTopology.simplexChainBasis`: the basis of the singular chains given by the simplices.
* `AlgebraicTopology.simplexChain_ne_zero`: the chain of a singular simplex is not zero.
* `AlgebraicTopology.d_one_punit`, `AlgebraicTopology.d_two_punit_simplexChain`: the first two
  differentials of the singular chain complex of a one-point space.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace AlgebraicTopology

variable (X : Type u) [TopologicalSpace X] (n : ℕ)

/-- The integral singular `n`-chains of `X` are the finitely supported integer-valued functions
on the continuous maps from the standard `n`-simplex to `X`. -/
noncomputable def simplexChainEquivFinsupp :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n) ≃ₗ[ℤ]
      (C(stdSimplex ℝ (Fin (n + 1)), X) →₀ ℤ) :=
  (singularChainLinearEquivFinsupp ℤ X n).trans
    (Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)))

variable {X n}

/-- The chain of a singular simplex `σ` corresponds to the function with the single value `1`
at `σ`. -/
theorem simplexChainEquivFinsupp_simplexChain (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    simplexChainEquivFinsupp X n (simplexChain σ) = Finsupp.single σ 1 := by
  rw [simplexChain_eq_singularSimplexChain]
  unfold simplexChainEquivFinsupp
  rw [LinearEquiv.trans_apply, singularChainLinearEquivFinsupp_singularSimplexChain,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
    Equiv.apply_symm_apply]

variable (X n) in
/-- The chains of the singular `n`-simplices form a basis of the integral singular `n`-chains. -/
noncomputable def simplexChainBasis :
    Module.Basis C(stdSimplex ℝ (Fin (n + 1)), X) ℤ
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n) :=
  Module.Basis.ofRepr (simplexChainEquivFinsupp X n)

/-- The basis vector of a singular simplex is its chain. -/
theorem simplexChainBasis_apply (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    simplexChainBasis X n σ = simplexChain σ := by
  apply (simplexChainEquivFinsupp X n).injective
  rw [simplexChainEquivFinsupp_simplexChain]
  exact (simplexChainBasis X n).repr_self σ

/-- The chain of a singular simplex is not zero. -/
theorem simplexChain_ne_zero (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) : simplexChain σ ≠ 0 := by
  rw [← simplexChainBasis_apply]
  exact (simplexChainBasis X n).ne_zero σ

/-- Two linear maps on the integral singular `n`-chains which agree on the chain of every
singular simplex are equal. -/
theorem simplexChain_linearMap_ext {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n) →ₗ[ℤ] M}
    (h : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), f (simplexChain σ) = g (simplexChain σ)) :
    f = g :=
  (simplexChainBasis X n).ext fun σ => by
    rw [simplexChainBasis_apply]
    exact h σ

/-- A one-point space has at most one singular simplex in each dimension. -/
theorem simplex_punit_eq (σ τ : C(stdSimplex ℝ (Fin (n + 1)), PUnit.{u + 1})) : σ = τ :=
  ContinuousMap.ext fun _ => rfl

/-- In the singular chain complex of a one-point space the boundary of the `1`-simplex is zero:
its two faces are equal and come with opposite signs. -/
theorem d_one_punit :
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of PUnit.{u + 1})).d 1 0 = 0 := by
  refine ModuleCat.hom_ext (simplexChain_linearMap_ext fun σ => ?_)
  rw [d_simplexChain, Fin.sum_univ_two, simplex_punit_eq (σ.comp (stdFace 1)) (σ.comp (stdFace 0))]
  simp

/-- In the singular chain complex of a one-point space the boundary of the `2`-simplex is the
`1`-simplex: its three faces are equal and come with the signs `+`, `-`, `+`. -/
theorem d_two_punit_simplexChain (σ : C(stdSimplex ℝ (Fin 3), PUnit.{u + 1}))
    (τ : C(stdSimplex ℝ (Fin 2), PUnit.{u + 1})) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of PUnit.{u + 1})).d 2 1).hom
        (simplexChain σ) = simplexChain τ := by
  rw [d_simplexChain, Fin.sum_univ_three, simplex_punit_eq (σ.comp (stdFace 0)) τ,
    simplex_punit_eq (σ.comp (stdFace 1)) τ, simplex_punit_eq (σ.comp (stdFace 2)) τ]
  simp

/-- In the singular chain complex of a one-point space the differential from degree `2` to
degree `1` is not zero. -/
theorem d_two_punit_ne_zero :
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of PUnit.{u + 1})).d 2 1 ≠ 0 := by
  intro h
  have h₁ := d_two_punit_simplexChain.{u} (ContinuousMap.const _ PUnit.unit)
    (ContinuousMap.const _ PUnit.unit)
  rw [h] at h₁
  exact simplexChain_ne_zero _ h₁.symm

end AlgebraicTopology
