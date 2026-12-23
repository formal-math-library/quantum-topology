import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ColourPairs
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.UnitColour

/-!
# Colours of the objects over the sources of a Satake map

An object of the automorphic family over sources of a Satake map has its sources as colours, which
go to the colours of the object itself.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.ModuleFibre.forgetSource_coloursAt`
-/

universe u

open CategoryTheory Simplicial SSet Limits InfinityCat DerivedGeometry LanglandsStatement
  LanglandsTheory ClassicalLanglands AlgebraicGeometry

noncomputable section

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

/-- The colours of an object over the sources go to those in the automorphic family. -/
theorem forgetSource_coloursAt (Y : HeckeActionOperad.{u + 1}) :
    forgetSource hχ S Y ≫ coloursAt (globalAutomorphicFamily.keepColours_proj χ hχ) Y =
      coloursAt (satakeFamily_colours_proj hχ hS) Y ≫ fibreMap S hS.choose _ := by
  rw [← cancel_mono (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm Y.points)).ι]
  have h₁ := forgetSource_ι (hχ := hχ) (S := S) Y
  have h₂ := coloursAt_ι (globalAutomorphicFamily.keepColours_proj χ hχ) Y
  have h₃ := coloursAt_ι (satakeFamily_colours_proj hχ hS) Y
  have h₄ : fibreMap S hS.choose (nerveEquiv.symm Y.points) ≫ (fibre _ _).ι = (fibre _ _).ι ≫ S :=
    Subcomplex.lift_ι _ _
  rw [Category.assoc, h₂, reassoc_of% h₁, Category.assoc, h₄, reassoc_of% h₃, pullback.condition]

end SatakeTheory.ModuleFibre
