import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.UnitColour
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SatakeFibre

/-!
# Transport of half-twisted crystals between tuples without colours

In the family with the sources of a Satake map as colours transport to a tuple without colours is
that of the half-twisted crystals on the bundles with a tuple of points.

## Main results

* `SatakeTheory.ModuleFibre.carries_of_forgetSource`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  CartesianMonoidalCategory InfinityCat LanglandsStatement SSet LanglandsTheory ClassicalLanglands
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hS hG

/-- Between tuples without colours transport in the automorphic family is transport over the sources
of a map of colours. -/
theorem carries_of_forgetSource
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {K : SSet.{u + 1}}
    {Y Z : HeckeActionOperad.{u + 1}}
    (hZ : (FactorisationOperad.toFinPtd.obj (HeckeActionOperad.algebraPart.obj Z)).card = 0)
    {f : Y ⟶ Z} {a : K ⟶ (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm Y) : SSet.{u + 1})}
    {b : K ⟶ (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm Z) : SSet.{u + 1})}
    (h : Carries (globalAutomorphicFamily.proj χ hχ) f (a ≫ forgetSource hχ S Y)
      (b ≫ forgetSource hχ S Z)) : Carries (satakeFamily.proj hχ S) f a b := by
  have hp := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := hp.1
  obtain ⟨b', hb'⟩ := exists_carries hp f a
  have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose hZ
  have h₁ := ((hb'.map rfl (isCoCartesianEdge_fst_satakeFamily hS hG hL hA)).unique hA
    h).comp_right (inv (forgetSource hχ S Z))
  rw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.comp_id] at h₁
  exact hb'.of_target h₁

end SatakeTheory.ModuleFibre

end
