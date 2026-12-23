import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.OfType
import Canon.Lemmas.MainEquivalence.Parabolic.Groups
import Canon.Lemmas.SatakeTheory.Parabolic.Inner
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.MainEquivalence.TypeTower

/-!
# Crystals without constant terms

The constant term of a half-twisted crystal at a bundle `M` for a Levi subgroup is its integral over
the bundles of the parabolic subgroup of type `M`.

## Main definitions

* `MainEquivalence.HasNoConstantTerm`: this integral is zero on every free atlas.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Parabolic

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **A half-twisted crystal has no constant term** at a bundle for the Levi subgroup of a
cocharacter. -/
def HasNoConstantTerm (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (μ : Λ →+ ℤ)
    (F : StableHomotopy (isStableCategory_halfTwisted L))
    (M : BunPoint X (leviGroup (innerAction φ) μ)) : Prop :=
  ∀ (p : BundlesOfType X (parabolicToLevi (innerAction φ) μ) M ⥤ (squareRootGerbe L).obj)
    (κ : p ⋙ (squareRootGerbeProj L).toFunctor ≅
      StructuredArrow.proj _ _ ⋙ LanglandsTheory.BunPicard.inducedFunctor X
        (parabolicInclusion (innerAction φ) μ))
    (E : BundlesOfType X (parabolicToLevi (innerAction φ) μ) M)
    [Algebra.Smooth k (CoefficientDatum.untwisted _ p κ).type.algebra]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((CoefficientDatum.untwisted _ p κ).point.obj E))],
    IsFreeAtlas (BundlesOfType.toAlgebra X (parabolicToLevi (innerAction φ) μ) M) E →
      E.hom.map.hom.toRingHom.Smooth →
        IsZero (((CoefficientDatum.untwisted _ p κ).coefficient E).obj F)

end MainEquivalence

end
