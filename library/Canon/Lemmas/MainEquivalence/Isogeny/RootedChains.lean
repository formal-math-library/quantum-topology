import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.MainEquivalence.Isogeny.DetTransfer

/-!
# Chains of modifications with roots along a map of groups

A homomorphism of groups that keeps relative determinants, such as an isogeny in characteristic
zero, takes a point with a chain of modifications and square roots of its relative determinants to
one for the second group: the bundles are the induced ones, and the roots are kept.

## Main definitions

* `MainEquivalence.rootedFunctor`: the functor of points with chains and roots.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral FactorisationOperation
open scoped TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (dφ : DetTransfer.{u, w} φ) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The square of a line, for the induced point. -/
def InducedBundles.square {A : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A)
    {D : RootSet A.operation} {M : ModuleCat.{u} A.algebra} (sq : A.SquareMap D M) :
    T.chain.SquareMap D M :=
  (dφ.runDet T D).toLinearMap ∘ₗ sq

open InducedBundles

section Rooted

variable {A B C : RootedChainPoint.{u, w} k H₁ X} (T : InducedBundles φ A.chain)
  (S : InducedBundles φ B.chain) (U : InducedBundles φ C.chain)

/-- The induced point with the same roots. -/
@[reducible] def rootedChain : RootedChainPoint.{u, w} k H₂ X where
  chain := T.chain
  root := A.root
  invertible := A.invertible
  square D := square dφ T (A.square D)
  square_bijective D := (dφ.runDet T D).bijective.comp (A.square_bijective D)
  mul h := A.mul h
  mul_bijective h := A.mul_bijective h
  square_mul h x₁ y₁ x₂ y₂ := (dφ.isRunComposite_iff T h).2 (A.square_mul h x₁ y₁ x₂ y₂)
  mul_mul h₁₂ h h₂₃ h' := A.mul_mul h₁₂ h h₂₃ h'
  mul_swap h h' := A.mul_swap h h'

/-- The map of induced points over a map of points with roots. -/
@[reducible] def rootedMap (f : RootedChainPoint.Hom A B) :
    RootedChainPoint.Hom (rootedChain dφ T) (rootedChain dφ S) where
  chain := map T S f.chain
  root h := f.root h
  span_root h := f.span_root h
  root_square h x y := (dφ.isRunPushed_iff T S f.chain h).2 (f.root_square h x y)
  root_mul h₁ h₂ h₃ h h' x y := f.root_mul h₁ h₂ h₃ h h' x y

theorem rootedMap_id : rootedMap dφ T T (RootedChainPoint.Hom.id A) =
    RootedChainPoint.Hom.id (rootedChain dφ T) :=
  RootedChainPoint.Hom.ext' (map_id T) fun _ _ _ => rfl

theorem rootedMap_comp (f : RootedChainPoint.Hom A B) (g : RootedChainPoint.Hom B C) :
    rootedMap dφ T U (f.comp g) = (rootedMap dφ T S f).comp (rootedMap dφ S U g) :=
  RootedChainPoint.Hom.ext' (map_comp T S U f.chain g.chain) fun _ _ _ => rfl

end Rooted

variable (X) in
/-- **Chains of modifications with roots along a map of groups.** -/
def rootedFunctor : RootedChainPoint.{u, w} k H₁ X ⥤ RootedChainPoint.{u, w} k H₂ X where
  obj A := rootedChain dφ (induced φ A.chain)
  map f := rootedMap dφ (induced φ _) (induced φ _) f
  map_id A := rootedMap_id dφ (induced φ A.chain)
  map_comp f g := rootedMap_comp dφ (induced φ _) (induced φ _) (induced φ _) f g

end MainEquivalence
