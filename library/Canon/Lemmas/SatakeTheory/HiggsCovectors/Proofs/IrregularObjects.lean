import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals

/-!
# Half-twisted crystals with irregular covectors

## Main definition

* `SatakeTheory.MainEquivalence.irregularCrystals`
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands HopfAlgebra LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  (L : StackLine (bunStack X (hopfGroup k H)))

/-- **Half-twisted crystals with irregular covectors**, for the action of a field. -/
def irregularCrystals : ObjectProperty (HoHalfTwisted L) := fun M =>
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (α : K →ₐ[k] End ((onGerbe L).obj M)),
    ∀ ⦃y : (squareRootGerbe L).obj⦄ (ξ : Covector y), IsCovectorOf α ξ → IsIrregular ξ

end SatakeTheory.MainEquivalence

end
