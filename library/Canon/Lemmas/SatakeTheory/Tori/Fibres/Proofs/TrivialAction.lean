import Canon.Lemmas.LanglandsTheory.Hecke.Unit.TrivialSheaf
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SheafSections

/-!
# The colour of the structure sheaf

A sheaf on the prestack spread over the curve gives a colour.  The colour is given by a
representation when the class of the sheaf is that of the representation, pulled back along the
values at the labels.  That of the structure sheaf is given by the trivial representation, and acts
trivially on modules that come from those without labels.

## Main results

* `SatakeTheory.isGivenByRepresentation_fromSpreadSheaves`: colours given by representations.
* `SatakeTheory.isTrivialColour_fromSpreadSheaves`: the colour of the structure sheaf.
* `SatakeTheory.Tori.isAction_structureSheaf`: its action.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet ClassicalLanglands LanglandsTheory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

section Colours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ} {H : Type u} [CommRing H] [HopfAlgebra k H] {η : classifyingPoints k H ⟶ W.obj}

/-- **The colour of a sheaf is given by a representation** when the class of the sheaf is that of
the representation on the power, pulled back along the values at the labels. -/
theorem isGivenByRepresentation_fromSpreadSheaves {V : PowerRepresentation k H (n + 1)}
    {E : (QCoh (prestackPower W (n + 1)) : SSet.{u + 1}) _⦋0⦌}
    (hE : IsRepresentationSheaf (powerClassifyingMap η (n + 1)) V E)
    {M : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M = pullbackClass (spreadValues X W n) (sheafClass E)) :
    IsGivenByRepresentation X η n V ((fromSpreadSheaves X W n).app _ M).1 := by
  refine ⟨rfl, E, hE, ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left (wholeIdentity X W n)
    (CatTransfer.areNaturallyEquivalentOver_comp_left (colourPoints.toDgPoints X W n)
      (areNaturallyEquivalentOver_sectionMap
        (hM.trans (pullbackClass_sheafClass (spreadValues X W n) E))))
  rw [sectionMap_pullback] at h
  refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k))
    ((Category.id_comp _).trans (fromSpreadSheaves_section M)) ?_).mpr h
  rw [markedEvaluation_eq, Category.assoc, Category.assoc]

/-- **The colour of the structure sheaf** is given by the trivial representation. -/
theorem isTrivialColour_fromSpreadSheaves
    {M : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} (hM : sheafClass M = 1) :
    IsTrivialColour X η n ((fromSpreadSheaves X W n).app _ M).1 := by
  let V : PowerRepresentation k H (n + 1) :=
    { carrier := k
      coact _ := (TensorProduct.mk k k H).flip 1
      coassoc _ := LinearMap.ext fun v => by simp [Algebra.TensorProduct.one_def]
      counit _ := LinearMap.ext fun v => by simp
      commute _ := LinearMap.ext fun v => by simp }
  refine ⟨V, Module.finrank_self k, fun _ _ => rfl, isGivenByRepresentation_fromSpreadSheaves
    (LanglandsTheory.isRepresentationSheaf_structureSheaf_of_trivial _ V (Module.finrank_self k)
      fun _ _ => rfl) (hM.trans ?_)⟩
  rw [sheafClass_structureSheaf, map_one]

end Colours

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n : ℕ} {K : SSet.{u + 1}}

include hU hG hL hA in
/-- **The structure sheaf acts trivially** on modules that come from those without labels. -/
theorem Tori.isAction_structureSheaf {m₀ : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) : SSet.{u + 1})}
    {m : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject (n + 1))) : SSet.{u + 1})}
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (ModuleFibre.relabelModule _ Fin.elim0) m₀ m)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1) :
    ModuleFibre.IsAction χ hχ id
      (SSet.const O ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) m m := by
  rw [SSet.const_comp]
  obtain ⟨a, ha⟩ := ModuleFibre.exists_isAction hG hL hA id
    (SSet.const ((fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _).app _ O)) m
  exact ha.of_areNaturallyEquivalent hA
    (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
    (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
    (ha.unit hG hL hA hS hU (isTrivialColour_fromSpreadSheaves hO) rfl hm)

end SatakeTheory

end
