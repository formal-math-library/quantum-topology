import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OpenImmersion.Surjective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TransferPullbackStalk
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-!
# Inverse images along the translation and the functions

Inverse images along a commuting square are compared by the composition, and the evaluations of
the functions agree through this comparison; along an isomorphism the classes out of the functions
correspond. So a map of families over a translation moves classes out of the functions.

## Main results

* `LanglandsSatake.bijective_comp_mapExactFunctor_iso`: classes along an isomorphism.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {V V' T T' : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth V'.hom] [Smooth T.hom] [Smooth T'.hom]

variable (τ : T ⟶ T')

omit [CharZero k] [Smooth T.hom] [Smooth T'.hom] in
/-- **Inverse image along an isomorphism is an equivalence.** -/
theorem isEquivalence_modulePullback_of_isIso [IsIso τ.left] :
    (modulePullback τ).IsEquivalence :=
  have := isIso_unit_restrictDModulesAdjunction τ (Scheme.Hom.opensRange_of_isIso _)
  have : (restrictDModules τ).IsEquivalence :=
    (restrictDModulesAdjunction τ).toEquivalence.isEquivalence_functor
  Functor.isEquivalence_of_iso (sheafTensorTransferIso τ).symm

variable [PreservesFiniteLimits (modulePullback τ)] [PreservesFiniteColimits (modulePullback τ)]

omit [Smooth V.hom] [Smooth V'.hom] in
/-- **Classes out of the functions along an isomorphism correspond.** -/
theorem bijective_comp_mapExactFunctor_iso [IsIso τ.left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf T')) (n : ℕ) :
    Function.Bijective fun x : Ext (structureModule T') M n =>
      (Ext.mk₀ (transferPullbackEvalIso τ).inv).comp (x.mapExactFunctor (modulePullback τ))
        (zero_add n) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T')
  have := isEquivalence_modulePullback_of_isIso τ
  let e : Ext ((modulePullback τ).obj (structureModule T')) ((modulePullback τ).obj M) n ≃
      Ext (structureModule T) ((modulePullback τ).obj M) n :=
    { toFun := fun y => (Ext.mk₀ (transferPullbackEvalIso τ).inv).comp y (zero_add n)
      invFun := fun y => (Ext.mk₀ (transferPullbackEvalIso τ).hom).comp y (zero_add n)
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  exact e.bijective.comp
    (Functor.mapExt_bijective_of_preservesInjectiveObjects (modulePullback τ) _ M n)

end SatakePackage.LanglandsSatake

end
