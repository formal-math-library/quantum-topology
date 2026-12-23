import Canon.LanglandsStatement.DetLine
import Canon.LanglandsStatement.DetRatio
import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.MainEquivalence.Isogeny.AdjointSections
import Canon.Lemmas.MainEquivalence.Isogeny.ChainPoints
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates

/-!
# Relative determinants along a map of groups

A homomorphism of groups may keep the relative determinants of the runs of chains of modifications,
as an isogeny does and the inclusion of a factor in a product: then the adjoint bundle of an induced
bundle is the sum of that of the bundle and of a constant one.

## Main definitions

* `MainEquivalence.DetTransfer`: isomorphisms of the relative determinants of chains with those of
  the induced chains.
* `MainEquivalence.HasConstantComplement`: the Lie algebra of the source has a complement on which
  the source acts trivially.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral FactorisationOperation
open scoped TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]

/-- Isomorphisms of the relative determinants of the runs of chains on smooth projective curves with
those of the induced chains, compatible with maps of chains and with composites of runs.  The inverse
image of the determinant line has to be the determinant line. -/
structure DetTransfer (φ : H₂ →ₐc[k] H₁) where
  /-- The isomorphism for one run. -/
  runDet {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {A : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A) (D : RootSet A.operation) :
    A.RunDet D ≃ₗ[A.algebra] T.chain.RunDet D
  isRunPushed_iff {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A) (S : InducedBundles φ B)
    (f : ChainPoint.Hom A B) {D : RootSet A.operation} {D' : RootSet B.operation}
    (h : RootSet.IsComap f.operation D D') {ω : A.RunDet D} {ω' : B.RunDet D'} :
    ChainPoint.IsRunPushed (InducedBundles.map T S f) h (runDet T D ω) (runDet S D' ω') ↔
      ChainPoint.IsRunPushed f h ω ω'
  isRunComposite_iff {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {A : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A)
    {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) {ω₁ : A.RunDet D₁}
    {ω₂ : A.RunDet D₂} {ω₃ : A.RunDet D₃} :
    T.chain.IsRunComposite h (runDet T D₁ ω₁) (runDet T D₂ ω₂) (runDet T D₃ ω₃) ↔
      A.IsRunComposite h ω₁ ω₂ ω₃
  isDetLine_pullback {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X (hopfGroup k H₂))} (hL : IsDetLine L) :
    IsDetLine (L.pullback (SatakeTheory.Tori.bunHopfMap X φ))

/-- The Lie algebra of the second group is the sum of that of the first and of a complement on which
the first acts trivially. -/
structure HasConstantComplement (φ : H₂ →ₐc[k] H₁) : Prop where
  injective : Function.Injective (lieMap φ)
  exists_isCompl : ∃ C : Submodule k (adjointComodule k H₂),
    IsCompl (LinearMap.range (lieMap φ)) C ∧ ∀ c ∈ C,
      (φ : H₂ →ₐ[k] H₁).toLinearMap.lTensor _ ((adjointComodule k H₂).coact c) = c ⊗ₜ[k] 1

end MainEquivalence

end
