import Canon.LanglandsStatement.HalfTwistedModule
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.MainEquivalence.RepresentationRestriction

/-!
# Functors of half-twisted crystals that carry colours

Representations of one group act on half-twisted crystals for two groups, by two Satake maps.  A
functor from the ones to the others carries these colours when it comes from maps of families over
the operators.

## Main definitions

* `SatakeTheory.MainEquivalence.CarriesColours`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : Prestack k}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}

/-- **The functor `κ` of half-twisted crystals carries the colours of the Satake map `S₂` to those
of `S₁`**: it is the value, on modules without labels, of maps of families that keep colours. -/
def CarriesColours (S₂ : representationFamily X W ⟶ (automorphicFamily k H₂ X : SSet.{u + 1}))
    (S₁ : representationFamily X W ⟶ (automorphicFamily k H₁ X : SSet.{u + 1}))
    (κ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ halfTwisted L₁) : Prop :=
  ∀ {χ₂ : RatioFamily.{u, u + 1} L₂} (hχ₂ : IsDetRatio χ₂),
    ∃ (χ₁ : RatioFamily.{u, u + 1} L₁) (hχ₁ : IsDetRatio χ₁)
      (Ψ : plainPart (satakeFamily.proj hχ₂ S₂) ⟶ plainPart (satakeFamily.proj hχ₁ S₁))
      (hΨ : Ψ ≫ plainProj (satakeFamily.proj hχ₁ S₁) = plainProj (satakeFamily.proj hχ₂ S₂)),
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₂ S₂)) e →
        IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₁ S₁)) (Ψ.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Ψ hΨ s)) ∧
      AreNaturallyEquivalentOver (representationFamily.proj X W)
        (Ψ ≫ pullback.fst _ _ ≫ pullback.snd _ S₁) (pullback.fst _ _ ≫ pullback.snd _ S₂) ∧
      ∀ (i₂ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ₂ S₂))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)))
        (_ : i₂ ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S₂ =
          globalAutomorphicFamily.fromBunSheaves χ₂ hχ₂ ≫ (fibre _ _).ι)
        (i₁ : (halfTwisted L₁ : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ₁ S₁))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)))
        (_ : i₁ ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S₁ =
          globalAutomorphicFamily.fromBunSheaves χ₁ hχ₁ ≫ (fibre _ _).ι),
        AreNaturallyEquivalent (i₂ ≫ fibreMap Ψ hΨ _) (κ ≫ i₁)

end SatakeTheory.MainEquivalence

end
