import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.MainEquivalence.Isogeny.RootedChains

/-!
# Chains with roots over operations with a colour as output, along an isogeny

An isogeny takes chains of modifications on discs with roots of their relative determinants, over
operations with a colour as output, to such chains: the bundles are the induced ones and the roots
are kept.

## Main definitions

* `MainEquivalence.rootedColourFunctor`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, w} φ) {B B' : RootedColourChain.{u, w} k H₁ X}

/-- The induced chain on discs with the same roots. -/
@[reducible] def rootedColour (S : InducedBundles φ B.point.chain) :
    RootedColourChain.{u, w} k H₂ X :=
  ⟨B.operation, rootedChain hφ S, B.operation_eq⟩

/-- The map of induced chains on discs over a map of chains with roots. -/
@[reducible] def rootedColourMap (S : InducedBundles φ B.point.chain)
    (S' : InducedBundles φ B'.point.chain) (h : B ⟶ B') : rootedColour hφ S ⟶ rootedColour hφ S' :=
  ⟨RootedColourChain.Hom.operation (B := B) (C := B') h,
    rootedMap hφ S S' (RootedColourChain.Hom.point h),
    RootedColourChain.Hom.operation_eq (B := B) (C := B') h⟩

variable (X) in
/-- **Chains of modifications with roots on discs along an isogeny**, over operations with a colour
as output. -/
def rootedColourFunctor : RootedColourChain.{u, w} k H₁ X ⥤ RootedColourChain.{u, w} k H₂ X where
  obj B := rootedColour hφ (induced φ B.point.chain)
  map h := rootedColourMap hφ (induced φ _) (induced φ _) h
  map_id B := RootedColourChain.Hom.ext' rfl (rootedMap_id hφ (induced φ B.point.chain))
  map_comp f g := RootedColourChain.Hom.ext' rfl (rootedMap_comp hφ (induced φ _) (induced φ _)
    (induced φ _) (RootedColourChain.Hom.point f) (RootedColourChain.Hom.point g))

end MainEquivalence
