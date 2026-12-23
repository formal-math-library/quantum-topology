import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FibreColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.RepresentationPieces
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PullbackColimits

/-!
# Colimits of the sources of a Satake map

The sources of a Satake map are objects of the automorphic family with representations that give
their colours.  Colimits over an operator are those of the objects and of the representations.

## Main results

* `SatakeTheory.Tori.preservesSmallColimits_satakeFamily`: the projections preserve small colimits.
* `SatakeTheory.Tori.preservesSmallColimits_to_satakeFamily`: so do maps whose projections do.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hH in
/-- Restriction of the automorphic family to colours is an isofibration over every operator. -/
theorem isIsofibration_fibreMapOver_keepColours (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    InfinityCat.IsIsofibration (fibreMapOver (nerveMap algebraPart)
      (globalAutomorphicFamily.keepColours χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ)
      s) := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)).1
  exact isIsofibration_fibreMapOver _
    (isIsofibration_fibreMap_keepColours_of_leftFibrations χ hχ (hG L χ hχ) hL s)

include hH in
/-- **The sources over an operator have the colimits of their objects and representations.** -/
theorem preservesSmallColimits_satakeFamily (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap algebraPart)
        (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)
        (satakeFamily_colours_proj hχ hS) s) ∧
      SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap (p := satakeFamily.proj hχ S)
        (q := globalAutomorphicFamily.proj χ hχ) (pullback.fst _ S) rfl s) := by
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := hA.1
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ
    (leftFibrations_chains (X := X) hH).1 hA).1
  have := (isCoCartesianFibration_representationFamily X BG).1
  exact preservesSmallColimits_fibreMap_colours (globalAutomorphicFamily.keepColours_proj χ hχ)
    hS.choose (IsPullback.of_hasPullback _ _) (satakeFamily_colours_proj hχ hS)
    (isIsofibration_fibreMapOver_keepColours hH s)
    (isCocomplete_fibre_globalAutomorphicFamily hH χ hχ s) (isCocomplete_fibre_sheafFamily
      (hasSheafTuples_representations X BG).leftFibrations _)
    (preservesSmallColimits_keepColours hH χ hχ s) (hS.choose_spec.2 _)

include hH hS in
/-- **A map to the sources preserves small colimits** over an operator if its objects and its
representations do. -/
theorem preservesSmallColimits_to_satakeFamily {B V : SSet.{u + 1}} {q : B ⟶ V} [InnerFibration q]
    {i : V ⟶ nerve HeckeActionOperad.{u + 1}} {z : B ⟶ satakeFamily hχ S} {t : V _⦋0⦌}
    (hz : z ≫ satakeFamily.proj hχ S = q ≫ i)
    (hz₁ : (z ≫ pullback.fst _ S) ≫ globalAutomorphicFamily.proj χ hχ = q ≫ i)
    (hz₂ : (z ≫ pullback.snd _ S) ≫ representationFamily.proj X BG =
      q ≫ i ≫ nerveMap algebraPart)
    (h₁ : SSet.PreservesSmallColimits.{u} (fibreMapOver i (z ≫ pullback.fst _ S) hz₁ t))
    (h₂ : SSet.PreservesSmallColimits.{u}
      (fibreMapOver (i ≫ nerveMap algebraPart) (z ≫ pullback.snd _ S) hz₂ t)) :
    SSet.PreservesSmallColimits.{u} (fibreMapOver i z hz t) := by
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := hA.1
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ
    (leftFibrations_chains (X := X) hH).1 hA).1
  have := (isCoCartesianFibration_representationFamily X BG).1
  exact preservesSmallColimits_of_colours (globalAutomorphicFamily.keepColours_proj χ hχ)
    hS.choose (IsPullback.of_hasPullback _ _) hz hz₁ hz₂ (satakeFamily_colours_proj hχ hS)
    (isIsofibration_fibreMapOver_keepColours hH _) (preservesSmallColimits_keepColours hH χ hχ _)
    h₁ h₂

end SatakeTheory.Tori
