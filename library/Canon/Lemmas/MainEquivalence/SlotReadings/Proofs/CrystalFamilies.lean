import Canon.Lemmas.MainEquivalence.Action.Proofs.BasePairs
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.UniversalPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Crystals on tuples of points beside half-twisted crystals

Crystals on tuples of points of the curve and half-twisted crystals on bundles form a family of
colours beside modules.  The values of the colours are exterior products, naturally in both.

## Main results

* `SatakeTheory.MainEquivalence.exists_crystalPairs`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The colours of crystals, as sheaves on tuples. -/
theorem toColours_comp_tupleCrystal_pullback {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (X : Over (Spec (CommRingCat.of k))) (BG : Prestack k) (n : ℕ) :
    toColours hq (tuplesDeRham X (Labels.{u} n)) ⋙ (tupleCrystal X n hq ⋙
      Functor.Fiber.fiberInclusion) ⋙
        mapHo (sheafFamily.pullback (representationPoints X BG).hom rfl rfl) =
      mapHo (crystalColour X BG n ≫ (fibre _ _).ι) := by
  refine (congrArg (· ⋙ mapHo _) (toColours_comp_tupleCrystal X n hq)).trans
    ((mapHo_comp _ _).symm.trans (congrArg mapHo ?_))
  rw [crystalColour_ι, crystalFibre_ι, ← crystalTuples_ι, Category.assoc]
  rfl

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) {n : ℕ}
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
  (hT : (qcohMonoidal hq ((squareRootGerbe L).prod
    (pointsStack X (Labels.{u} n))).deRham).IsTensorProduct T)
  {E : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} n))}
  (hE : E ≫ (halfTwistedProd L _).ι =
    lift (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)))
      (snd _ _ ≫ halfTwistedFst L (pointsStack X (Labels.{u} n)) ≫ (halfTwistedProd L _).ι) ≫ T)

include hI hL hA hi hT hE in
/-- **Crystals beside half-twisted crystals**, as a family, with their exterior products as values
of the action. -/
theorem exists_crystalPairs :
    ∃ (w : CrystalPairs (indexFunctor (plainProj (satakeFamily.proj hχ S)))
        (p₀ := representationFamily.proj X BG)
        (g₀ := sheafFamily.pullback (representationPoints X BG).hom rfl rfl)
        (mapHo (pullback.fst _ _ ≫ pullback.snd _ S))
        (toColours hq (tuplesDeRham X (Labels.{u} n))) 0 (mapHo (i ≫ (fibre _ _).ι)))
      (ω : w.object ⟶ (hoPair _ _ ⋙ mapHo E) ⋙
        mapHo (labelledCrystals hS hG (n + 1) ≫ (fibre _ _).ι)),
      ∀ Z, (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsStronglyCocartesian
        (actingCrystal n Fin.elim0) (ω.app Z) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hp := (hQ.of_isPullback (IsPullback.of_hasPullback _ (nerveMap PlainOperator.toHecke))).1
  have := quasicategory_qcoh (tuplesDeRham X (Labels.{u} n))
  have := (isStableCategory_halfTwisted L).quasicategory
  obtain ⟨g, hmod, hact, hcol⟩ := exists_basePairs hS hI hG hL hA hi hT hE
  obtain ⟨τ, hτ⟩ := exists_pairModules hp hmod
  have hc := exists_pairColours (isCoCartesianFibration_representationFamily X BG).1
    (c := pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)
    (by rw [Category.assoc, coloursAt_ι, plainFibreIso_hom_ι_assoc]) hcol
  have ha := hact.exists_natTrans_ι hp
  rw [Category.assoc E, mapHo_comp E, show actCrystal.{u} n = actingCrystal n Fin.elim0 from
    relabelModule_comp_baseAction] at ha
  obtain ⟨ω, hω⟩ := ha
  rw [← toColours_comp_tupleCrystal_pullback hq] at hc
  obtain ⟨γ, hγ⟩ := hc
  refine ⟨⟨hoPair _ _ ⋙ mapHo (g ≫ (fibre _ _).ι), fun f => ?_, γ, hγ, τ, hτ⟩,
    Functor.whiskerLeft (hoPair _ _) ω, fun Z => hω _⟩
  rw [mapHo_comp]
  exact ((fibreToFiber _ _).map ((mapHo g).map ((hoPair _ _).map f))).2

end SatakeTheory.MainEquivalence

end
