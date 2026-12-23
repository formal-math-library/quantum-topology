import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledFunctor
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LabelledModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledCrystals

/-!
# Langlands functors on modules with labels

A Langlands functor that extends to a map of the parts without scalars of the families takes
half-twisted crystals on bundles with a tuple of points to sheaves on local systems with a tuple of
points.  On homotopy categories the values of the map are read as these sheaves.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_plainModule`: modules of the parts without scalars.
* `SatakeTheory.MainEquivalence.exists_labelledSheaves`: half-twisted crystals with labels.
* `SatakeTheory.MainEquivalence.exists_iso_langlandsSheaves`: half-twisted crystals without labels.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsTheory SatakeTheory.CoarseFunctor
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {BG : Prestack k}

/-- **Modules of a part without scalars** are read as their sheaves. -/
theorem exists_iso_plainModule {A K : SSet.{u + 1}} [Quasicategory K]
    {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
    {Φ : plainPart Q ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj Q) {n : ℕ}
    {N : K ⟶ modulesOver (plainProj Q) n}
    {M : K ⟶ QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n)))}
    (h : AreNaturallyEquivalent (M ≫ fromTupleSheaves X BG n)
      ((N ≫ (plainFibreIso _ _).hom) ≫ plainFibreMap hΦ (PlainOperator.moduleObject n))) :
    ∃ e : mapHo (N ≫ (fibre _ _).ι) ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
        (mapHo M ⋙ toColours hm _) ⋙ (spectralReading x₀ BG hm).module n,
      ∀ Z, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
        (𝟙 (HeckeActionOperad.moduleObject.{u + 1} n)) (e.hom.app Z) := by
  let N' : K ⟶ (fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} n)) :
      SSet.{u + 1}) := N ≫ (plainFibreIso _ _).hom
  have hN : N' ≫ (plainFibreIso Q (PlainOperator.moduleObject n)).inv ≫ (fibre _ _).ι =
      N ≫ (fibre _ _).ι :=
    (Category.assoc _ _ _).trans (congrArg (N ≫ ·) (Iso.hom_inv_id_assoc _ _))
  have key := exists_iso_module x₀ hm hΦ (N := N') h
  rw [hN] at key
  exact key

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hLc : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
  (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j))

include hLc hA hcolim in
/-- **Half-twisted crystals with labels** are taken to sheaves on local systems with points. -/
theorem exists_labelledSheaves (n : ℕ) :
    ∃ c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1}) ⟶
        (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1}),
      SSet.PreservesSmallColimits.{u} c₁ ∧
      ∃ e : mapHo (labelledCrystals (hχ := hχ) hS hG (n + 1) ≫ (fibre _ _).ι) ⋙
          mapHo (Φ ≫ pullback.fst _ _) ≅
            (mapHo c₁ ⋙ toColours hm _) ⋙ (spectralReading x₀ BG hm).module (n + 1),
        ∀ Z, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
          (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) (e.hom.app Z) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hLc hA
  have := hQ.1
  have hE := isEquivalence_fromTupleSheaves X BG (n + 1)
  have := hE.1
  have := hE.2.1
  have hD := isEquivalence_labelledCrystals (hχ := hχ) hS hG (n + 1)
  have := hD.1
  have := hD.2.1
  have : Quasicategory (fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} (n + 1)).operator) : SSet.{u + 1}) :=
      InfinityCat.quasicategory_fibre _ _
  obtain ⟨-, -, G, hG₁, hG₂⟩ := id hE
  let N := labelledCrystals (hχ := hχ) hS hG (n + 1) ≫ (plainFibreIso _ _).hom
  let F := plainFibreMap hΦ (PlainOperator.moduleObject.{u + 1} (n + 1))
  refine ⟨N ≫ F ≫ G, ?_, exists_iso_plainModule x₀ hm hΦ ?_⟩
  · have hG : InfinityCat.IsEquivalence G := ⟨hE.2.1, hE.1, _, hG₂.symm, hG₁.symm⟩
    exact PresentableObj.preservesSmallColimits_comp
      (PresentableObj.preservesSmallColimits_comp hD.preservesSmallColimits
        (isEquivalence_of_isIso (plainFibreIso _ _).hom).preservesSmallColimits)
      (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_plainFibreMap hQ.1
        (SpectralFibration.isCoCartesianFibration_spectralFamily X BG).1 hΦ _ (hcolim _))
        hG.preservesSmallColimits)
  · exact (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).trans
      (congrArg (N ≫ ·) (Category.assoc _ _ _)))
      (congrArg (N ≫ ·) (Category.comp_id _).symm)).mpr ((hG₂.comp_left _).comp_left _)

include hj hF in
/-- **Half-twisted crystals** are taken to the sheaves of a Langlands functor. -/
theorem exists_iso_langlandsSheaves :
    ∃ e : mapHo (i ≫ (fibre _ _).ι) ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
        ((mapHo c ⋙ toColours hm _) ⋙ pullbackColourMap hm (forgetTuple X BG (ULift.{u} (Fin 0)))) ⋙
          (spectralReading x₀ BG hm).module 0,
      ∀ Z, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
        (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) (e.hom.app Z) := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have := hB.1
  have : Quasicategory (fibre (spectralFamily.proj X BG)
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0).operator) : SSet.{u + 1}) :=
      InfinityCat.quasicategory_fibre _ _
  have := quasicategory_qcoh (squareRootGerbe L).deRham
  have : Quasicategory (halfTwisted L : SSet.{u + 1}) := InfinityCat.quasicategory_fullSubcomplex _
  let f := forgetTuple X BG (ULift.{u} (Fin 0))
  have key := exists_iso_plainModule x₀ hm hΦ (N := i) (M := c ≫ underlyingPullback f) (by
    have h := (hF.comp_right (plainFibreIso _ (PlainOperator.moduleObject 0)).hom).symm
    refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp h
    · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (((cancel_mono (fibre _ _).ι).1
        ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (plainFibreIso_hom_ι _ _)).trans
          hj))).trans (fromSheaves_eq X BG))).trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·)
        (plainFibreIso_hom_comp hΦ _).symm).trans (Category.assoc _ _ _).symm))
  rw [mapHo_comp c] at key
  obtain ⟨e, he⟩ := key
  refine ⟨e ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft (mapHo c) (toColoursPull hm f)) _,
    fun Z => (he Z).comp_right_id ((spectralReading x₀ BG hm).isHomLift_module _)⟩

end SatakeTheory.MainEquivalence

end
