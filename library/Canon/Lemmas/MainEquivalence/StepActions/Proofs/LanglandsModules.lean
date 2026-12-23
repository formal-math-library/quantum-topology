import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledFunctor
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointModules
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LabelledModules
import Canon.Lemmas.MainEquivalence.StepActions.FibreFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CouniversalActions

/-!
# Functors with labels on modules

Half-twisted crystals on the bundles with a tuple of points are the modules with labels of the
family over the sources of a Satake map.  A map of this family to the spectral family, which keeps
colours and what is carried, takes these modules to sheaves on local systems with a tuple of points.
The functor between crystals and sheaves is a functor with labels.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.isFibreEquivalence_labelledModules`: crystals are all modules.
* `SatakeTheory.MainEquivalence.exists_labelledModules_comp_iso`: the functor with labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Modules

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hL hA in
/-- Half-twisted crystals with labels are all modules with these labels. -/
theorem isFibreEquivalence_labelledModules (n : ℕ) :
    IsFibreEquivalence (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (PlainOperator.moduleObject.{u + 1} n) (labelledModules hS hG n) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hq := (hQ.of_isPullback (IsPullback.of_hasPullback _ (nerveMap PlainOperator.toHecke))).1
  have hE := isEquivalence_labelledCrystals (hχ := hχ) hS hG n
  have := hE.1
  have := hE.2.1
  unfold labelledModules
  rw [mapHo_comp]
  exact (isFibreEquivalence_mapHo_ι hq _).comp_equivalence (isEquivalence_hoFunctor_map hE)

end Modules

section Existence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- **Functors with labels on modules**: a map of families that keeps colours takes the modules with
labels to the sheaves that belong to them by a functor with labels. -/
theorem exists_labelledModules_comp_iso (hH : HopfAlgebra.IsReductive k H)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (m : ℕ) :
    ∃ c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
        QCoh (localSystemsWithTuples X BG (Labels.{u} m)), IsLabelledFunctor hS hC c c₁ ∧
      ∃ e : labelledModules hS hC (m + 1) ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
          (StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) c₁ ⋙
            toColours hm _) ⋙ (spectralReading x₀ BG hm).module (m + 1),
        ∀ x, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
          (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (m + 1))) (e.hom.app x) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hC hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have := hB.1
  have hE := isEquivalence_fromTupleSheaves X BG (m + 1)
  have := hE.1
  have := hE.2.1
  obtain ⟨D', c₁', -, -, hc₁', h₂', h'⟩ := exists_labelledFunctor_of_plainMap hH hS hj hi hΦ hcc
    hcolim hcol hF hL hC hC hA hA m
  let P (n : ℕ) : PlainOperator.{u + 1} := PlainOperator.moduleObject n
  let D (n : ℕ) : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} n)) :=
      labelledCrystals hS hC n ≫ (plainFibreIso _ (P n)).hom
  have hD n : D n ≫ forgetSource hχ S _ = crystalsToFibre hC n :=
    (Category.assoc _ _ _).trans (labelledCrystals_plainForget (hχ := hχ) hS hC n)
  let f : HeckeActionOperad.moduleObject.{u + 1} 0 ⟶ HeckeActionOperad.moduleObject (m + 1) :=
    relabelModule _ Fin.elim0
  have h₂ : Carries (satakeFamily.proj hχ S) f (i ≫ (plainFibreIso _ (P 0)).hom)
      (halfTwistedFst L (pointsStack X (Labels.{u} m)) ≫ D (m + 1)) := by
    have ei : (i ≫ (plainFibreIso _ (P 0)).hom) ≫ forgetSource hχ S _ =
        halfTwistedFst L (pointsStack X (ULift.{u} (Fin 0))) ≫ crystalsToFibre hC 0 := by
      refine Eq.trans ?_ (halfTwistedFst_crystalsToFibre hC).symm
      exact (cancel_mono (fibre _ _).ι).1 (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (forgetSource_ι _)).trans ((Category.assoc _ _ _).trans (congrArg (i ≫ ·)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (plainFibreIso_hom_ι _ (P 0))).trans
            (Category.assoc _ _ _))))))).trans hi)
    have eD : (halfTwistedFst L (pointsStack X (Labels.{u} m)) ≫ D (m + 1)) ≫
        forgetSource hχ S _ = halfTwistedFst L _ ≫ crystalsToFibre hC (m + 1) :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hD (m + 1)))
    exact carries_of_forgetSource hS hC hL hA rfl
      ((congrArg₂ (Carries _ f) ei eD).mpr (carries_halfTwistedFst hC hA f))
  obtain ⟨-, -, G, hG, hG'⟩ := id hE
  have hc₁ : AreNaturallyEquivalent
      ((D (m + 1) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (m + 1)) ≫ G) ≫
        fromTupleSheaves X BG (m + 1))
      (D (m + 1) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (m + 1))) :=
    (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).trans
      (congrArg (D (m + 1) ≫ ·) (Category.assoc _ _ _)))
      (congrArg (D (m + 1) ≫ ·) (Category.comp_id _).symm)).mpr ((hG'.comp_left _).comp_left _)
  refine ⟨D (m + 1) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (m + 1)) ≫ G, ⟨?_, ?_,
    fun {_ hq T} hT {K V N N'} h =>
      areNaturallyEquivalent_tensor_of_isAction hS hC hL hA hΦ hcc hcol hc₁ hT (by
        rw [hD]
        exact h)⟩, ?_⟩
  · have h := isEquivalence_labelledCrystals (hχ := hχ) hS hC (m + 1)
    have := h.2.1
    have h := h.comp
      (isEquivalence_of_isIso (plainFibreIso (satakeFamily.proj hχ S) (P (m + 1))).hom)
    have := h.1
    have := h.2.1
    have hG : InfinityCat.IsEquivalence G := ⟨hE.2.1, hE.1, _, hG'.symm, hG.symm⟩
    exact PresentableObj.preservesSmallColimits_comp h.preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp
        (preservesSmallColimits_plainFibreMap hQ.1 hB.1 hΦ _ (hcolim _)) hG.preservesSmallColimits)
  · let d := halfTwistedFst L (pointsStack X (Labels.{u} m))
    let p := plainFibreMap hΦ (P (m + 1))
    have : Quasicategory (fibre (spectralFamily.proj X BG)
      (nerveEquiv.symm (P (m + 1)).operator) : SSet.{u + 1}) := hE.2.1
    have a {c g} (e : AreNaturallyEquivalent (c ≫ fromTupleSheaves X BG (m + 1)) (g ≫ p)) :
        AreNaturallyEquivalent ((d ≫ c) ≫ fromTupleSheaves X BG (m + 1)) ((d ≫ g) ≫ p) :=
      (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) (Category.assoc _ _ _)).mpr
        (e.comp_left d)
    exact hE.cancel_right ((a hc₁).trans (((h₂.unique hQ h₂').comp_right p).trans
      ((a hc₁').symm.trans (h'.halfTwistedFst_comp.comp_right _))))
  · have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))).quasicategory
    have h := exists_iso_module x₀ hm hΦ hc₁
    have e : D (m + 1) ≫ (plainFibreIso (satakeFamily.proj hχ S) (P (m + 1))).inv ≫
        (fibre _ _).ι = labelledCrystals hS hC (m + 1) ≫ (fibre _ _).ι :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _))
    rw [e] at h
    exact h

end Existence

end SatakeTheory.MainEquivalence

end
