/-
Surgered spaces, surface classes and the Thurston norm along homeomorphisms of any universes.
-/
import Canon.Lemmas.SingularHomology.UniverseCongr

/-!
# Homology along homeomorphisms between two universes

* `CategoryTheory.ShortComplex.moduleCatHomologyCongr_homologyπ`: the induced equivalence of
  homology sends the class of a cycle to the class of any cycle whose underlying element is the
  image of that of the first.
* `AlgebraicTopology.singularChainCongr_simplexChain`: the equivalence of chains of a homeomorphism
  composes a simplex with it.
* `AlgebraicTopology.singularHomologyCongr_homologyπ`: the isomorphism of homology of a
  homeomorphism sends the class of a cycle to the class of a cycle whose chain is the image of the
  chain of the first.
-/

universe u u' v a b

open CategoryTheory Simplicial Opposite

noncomputable section

namespace CategoryTheory.ShortComplex

variable {R : Type v} [Ring R] (S : ShortComplex (ModuleCat.{a} R))
  (S' : ShortComplex (ModuleCat.{b} R)) (e₁ : S.X₁ ≃ₗ[R] S'.X₁) (e₂ : S.X₂ ≃ₗ[R] S'.X₂)
  (e₃ : S.X₃ ≃ₗ[R] S'.X₃) (h₁₂ : ∀ x, e₂ (S.f.hom x) = S'.f.hom (e₁ x))
  (h₂₃ : ∀ x, e₃ (S.g.hom x) = S'.g.hom (e₂ x))

/-- The induced equivalence of homology sends the class of a cycle to the class of any cycle
whose underlying element is the image of that of the first. -/
theorem moduleCatHomologyCongr_homologyπ (z : S.cycles) (z' : S'.cycles)
    (h : S'.iCycles.hom z' = e₂ (S.iCycles.hom z)) :
    moduleCatHomologyCongr S S' e₁ e₂ e₃ h₁₂ h₂₃ (S.homologyπ.hom z) = S'.homologyπ.hom z' := by
  have h' : LinearEquiv.ofSubmodules e₂ _ _ (map_ker_g_of_linearEquiv S S' e₂ e₃ h₂₃)
      (S.moduleCatCyclesIso.hom.hom z) = S'.moduleCatCyclesIso.hom.hom z' := by
    refine Subtype.ext ?_
    exact ((congrArg e₂ (S.moduleCatCyclesIso_hom_i_apply z)).trans h.symm).trans
      (S'.moduleCatCyclesIso_hom_i_apply z').symm
  have hS := S.π_moduleCatCyclesIso_hom_apply z
  have hS' := S'.π_moduleCatCyclesIso_hom_apply z'
  apply S'.moduleCatHomologyIso.toLinearEquiv.injective
  unfold moduleCatHomologyCongr
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  refine ((congrArg _ hS).trans ?_).trans hS'.symm
  exact congrArg (S'.moduleCatLeftHomologyData.π).hom h'

end CategoryTheory.ShortComplex

namespace AlgebraicTopology

section Homology

variable {X : Type u} [TopologicalSpace X] {Y : Type u'} [TopologicalSpace Y]

/-- The equivalence of chains of a homeomorphism composes a simplex with it. -/
theorem singularChainCongr_simplexChain (e : X ≃ₜ Y) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    singularChainCongr ℤ e n (simplexChain σ) = simplexChain ((e : C(X, Y)).comp σ) := by
  refine (singularChainCongr_singularSimplexChain ℤ e _).trans ?_
  simp [singularSimplexChain, simplexChain, singularSimplexCongr]
  rfl

/-- The isomorphism of homology of a homeomorphism sends the class of a cycle to the class of a
cycle whose chain is the image of the chain of the first. -/
theorem singularHomologyCongr_homologyπ (e : X ≃ₜ Y) (n : ℕ)
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles n)
    (z' : (((singularChainComplexFunctor (ModuleCat.{u'} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u'} ℤ))).obj (TopCat.of Y)).cycles n)
    (h : ((((singularChainComplexFunctor (ModuleCat.{u'} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u'} ℤ))).obj (TopCat.of Y)).iCycles n).hom z' =
      singularChainCongr ℤ e n (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles n).hom z)) :
    singularHomologyCongr ℤ e n (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ n).hom z) =
      ((((singularChainComplexFunctor (ModuleCat.{u'} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u'} ℤ))).obj (TopCat.of Y)).homologyπ n).hom z' :=
  ShortComplex.moduleCatHomologyCongr_homologyπ _ _ _ _ _ _ _ z z' h

end Homology

end AlgebraicTopology
