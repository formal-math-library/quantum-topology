import Canon.Lemmas.MainEquivalence.Isogeny.ConstantComplement
import Canon.Lemmas.MainEquivalence.Isogeny.RootedChains
import Canon.Lemmas.MainEquivalence.Kunneth.PairDeterminants
import Canon.Lemmas.MainEquivalence.Kunneth.RootedBundles

/-!
# Maps of chains with roots that keep relative determinants

Maps of bundles over a map of chains with roots are maps of chains with roots if they respect the
isomorphisms of relative determinants.

## Main definitions

* `MainEquivalence.rootedHomOver`: for two families of bundles that belong to those of chains.
* `MainEquivalence.rootedHomInduced`: from such bundles to the induced ones.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry LanglandsStatement

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R R' : CommAlgCat.{u} k}
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {𝓔' : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R')}
  (d : DetExtension.{u, w} 𝓔) (d' : DetExtension.{u, w} 𝓔') {A B : RootedChainPoint.{u, w} k H₁ X}
  {a : R ⟶ A.chain.algebra} {b : R' ⟶ B.chain.algebra} {T : ChainBundles 𝓔 A.chain a}

/-- Maps of bundles that respect the relative determinants are maps of chains with roots. -/
@[reducible] def rootedHomOver {S : ChainBundles 𝓔' B.chain b} (f : RootedChainPoint.Hom A B)
    (F : NodeBundles.HomOver T.nodeBundles S.nodeBundles f.chain)
    (hF : ∀ {D : RootSet A.chain.operation} {D' : RootSet B.chain.operation}
      (h : RootSet.IsComap f.chain.operation D D') {ω : A.chain.RunDet D} {ω' : B.chain.RunDet D'},
      ChainPoint.IsRunPushed f.chain h ω ω' →
        ChainPoint.IsRunPushed F.hom h (d.runDet T D ω) (d'.runDet S D' ω')) :
    RootedChainPoint.Hom (rootedBundles d T) (rootedBundles d' S) where
  chain := F.hom
  root h := f.root h
  span_root h := f.span_root h
  root_square h x y := hF h (f.root_square h x y)
  root_mul h₁ h₂ h₃ h h' x y := f.root_mul h₁ h₂ h₃ h h' x y

/-- Maps to the induced bundles that respect the relative determinants are maps of chains with
roots. -/
@[reducible] def rootedHomInduced {φ : H₂ →ₐc[k] H₁} (t : DetTransfer.{u, w} φ)
    {S : InducedBundles φ B.chain} (f : RootedChainPoint.Hom A B)
    (F : NodeBundles.HomOver T.nodeBundles S.nodeBundles f.chain)
    (hF : ∀ {D : RootSet A.chain.operation} {D' : RootSet B.chain.operation}
      (h : RootSet.IsComap f.chain.operation D D') {ω : A.chain.RunDet D} {ω' : B.chain.RunDet D'},
      ChainPoint.IsRunPushed f.chain h ω ω' →
        ChainPoint.IsRunPushed F.hom h (d.runDet T D ω) (t.runDet S D' ω')) :
    RootedChainPoint.Hom (rootedBundles d T) (rootedChain t S) where
  chain := F.hom
  root h := f.root h
  span_root h := f.span_root h
  root_square h x y := hF h (f.root_square h x y)
  root_mul h₁ h₂ h₃ h h' x y := f.root_mul h₁ h₂ h₃ h h' x y

end MainEquivalence

end
