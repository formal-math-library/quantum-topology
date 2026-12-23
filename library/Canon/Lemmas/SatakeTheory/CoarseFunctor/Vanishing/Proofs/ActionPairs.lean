import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourIntegral
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.UniversalPairs
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PlainFibreMaps

/-!
# Actions of colours on half-twisted crystals

A colour over the tuples of points and a half-twisted crystal on the stack of bundles are a pair, on
which the colour acts.  When the values of colours have universal arrows to the pullbacks of such
crystals, the pairs have universal arrows over the action to the pullbacks of modules.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_crystalPairs`: the pairs of colours and half-twisted crystals.
* `SatakeTheory.CoarseFunctor.exists_actionPairs`: their universal arrows.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  (Q : NewLabels.{u + 1} 0)
  {b : (QCoh (spreadPrestack X BG (Labels.{u} Q.card)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} Q.card))}
  (hb : IsColourValue hS hG b)

include hL hA hi hb in
/-- **Pairs of colours and half-twisted crystals** `g`, on which the colours act with the values
`b`. -/
theorem exists_crystalPairs :
    ∃ (M : (halfTwistedProd L (pointsStack X (Labels.{u} Q.card)) : SSet.{u + 1}) ⟶ fibre
          (plainProj (satakeFamily.proj hχ S)) (nerveEquiv.symm (labelledModule.obj Q)))
      (g : (QCoh (spreadPrestack X BG (Labels.{u} Q.card)) : SSet.{u + 1}) ⊗
        (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
          (nerveEquiv.symm (PlainOperator.besideModule.obj (NewLabels.colour.obj Q)))),
      InfinityCat.IsEquivalence M ∧
      Carries (plainProj (satakeFamily.proj hχ S)) (LabelledOperator.toRelabel.app
        ((NewLabels.over (PlainOperator.moduleObject 0)).obj Q)) i (halfTwistedFst L _ ≫ M) ∧
      Carries (plainProj (satakeFamily.proj hχ S)) (PlainOperator.toModule
        (PlainOperator.besideModule.obj (NewLabels.colour.obj Q))) g (snd _ _ ≫ i) ∧
      Carries (plainProj (satakeFamily.proj hχ S)) (actOnModule Q) g (b ≫ M) ∧
      AreNaturallyEquivalent (g ≫ (plainFibreIso (satakeFamily.proj hχ S) _).hom ≫
        coloursAt (satakeFamily_colours_proj hχ hS) _)
          (fst _ _ ≫ fromSpreadSheaves X BG Q.card) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hc := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  have (P : HeckeActionOperad.{u + 1}) : Quasicategory (fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm P) : SSet.{u + 1}) := @quasicategory_fibre _ _ _ hQ.1 _
  obtain ⟨D, hD, hi', hT⟩ := exists_labelledCrystals hS hG hL hA hi
  let e := plainFibreIso (satakeFamily.proj hχ S)
  have hie : (halfTwistedFst L _ ≫ D 0) ≫ (e (PlainOperator.moduleObject 0)).inv = i :=
    (Iso.comp_inv_eq _).2 ((cancel_mono (fibre _ _).ι).1 (hi'.symm.trans ((congrArg (i ≫ ·)
      (plainFibreIso_hom_ι _ _).symm).trans (Category.assoc _ _ _).symm)))
  -- the pairs, over the operators of Hecke actions
  obtain ⟨g, hg⟩ := exists_isPair (satakeFamily_colours_proj hχ hS) hQ
    (isCoCartesianFibration_representationFamily X BG).1
    (identifiesFibre_satakeFamily hχ hS hG hL hA (identifiesFibre_forgetColours hG hL hA
      (wholeObj Q.card) 0)) (fst _ _ ≫ fromSpreadSheaves X BG Q.card)
        (snd _ _ ≫ halfTwistedFst L _ ≫ D 0)
  have hgb : Carries (satakeFamily.proj hχ S) (HeckeActionOperad.heckeMap Q.card) g
      (b ≫ D (Q.card + 1)) := by
    have h₁ := hg.1.comp_right (fibreMap S hS.choose _)
    rw [Category.assoc, Category.assoc, ← forgetSource_coloursAt hS, ← Category.assoc] at h₁
    have h₂ := hg.2.map (q := globalAutomorphicFamily.proj χ hχ) rfl hc
    rw [Category.assoc, Category.assoc, (hD 0).2] at h₂
    obtain ⟨N, hN⟩ := exists_carries hQ (HeckeActionOperad.heckeMap Q.card) g
    have h := (IsAction.carries_heckeMap hG hL hA hb ⟨h₁, h₂⟩
      ((carries_halfTwistedFst hG hA _).precomp _)).unique hA (hN.map rfl hc)
    rw [← (hD _).2, ← Category.assoc] at h
    have := hQ.1
    exact hN.of_target (areNaturallyEquivalent_of_comp_isIso
      (isIso_fibreMap_of_card_eq_zero hS.choose rfl) h).symm
  refine ⟨D (Q.card + 1) ≫ (e (labelledModule.obj Q)).inv,
    g ≫ (e (PlainOperator.besideModule.obj (NewLabels.colour.obj Q))).inv,
    (hD _).1.comp (isEquivalence_of_isIso (e (labelledModule.obj Q)).inv), ?_, ?_, ?_, ?_⟩
  · exact (congrArg₂ (Carries _ _) hie (Category.assoc _ _ _)).mp
      (Carries.comp_plainFibreIso_inv hQ (f := LabelledOperator.toRelabel.app
        ((NewLabels.over (PlainOperator.moduleObject 0)).obj Q)) (hT (Q.card + 1) _))
  · exact (congrArg (Carries _ _ _) ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) hie))).mp
      (Carries.comp_plainFibreIso_inv hQ (f := PlainOperator.toModule
        (PlainOperator.besideModule.obj (NewLabels.colour.obj Q))) hg.2)
  · exact (congrArg (Carries _ _ _) (Category.assoc _ _ _)).mp
      (Carries.comp_plainFibreIso_inv hQ (f := actOnModule Q) hgb)
  · exact (congrArg (AreNaturallyEquivalent · _) ((Category.assoc _ _ _).trans (congrArg (g ≫ ·)
      (Iso.inv_hom_id_assoc _ _)))).mpr hg.1

variable {T : (QCoh (spreadPrestack X BG (Labels.{u} Q.card)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L}
  {η : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b ⟶
    StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwisted L) T ⋙
      (Functor.whiskeringRight _ _ _).obj (hoHalfTwistedFst L _)}
  (hη : ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((η.app A).app F))

include hL hA hi hb hη in
/-- **Values of colours as actions on modules without labels.**  A colour and a half-twisted crystal
have a pair, naturally in both, whose action is universal among the arrows to the pullbacks of
half-twisted crystals to the labels of the colour. -/
theorem exists_actionPairs {B : ((truncation 2).obj (representationFamily X BG)).HomotopyCategory ⥤
      ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    (E : SheafEvaluation (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S))) B (mapHo (i ≫ (fibre _ _).ι))) :
    ∃ (W : ((truncation 2).obj (QCoh (spreadPrestack X BG
            (Labels.{u} Q.card)))).HomotopyCategory ×
          ((truncation 2).obj (halfTwisted L : SSet.{u + 1})).HomotopyCategory ⥤
          ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory)
      (t : W ⟶ CategoryTheory.Prod.snd _ _ ⋙ mapHo (i ≫ (fibre _ _).ι))
      (γ : W ⋙ mapHo (pullback.fst _ _ ≫ pullback.snd _ S) ≅
        CategoryTheory.Prod.fst _ _ ⋙ mapHo (fromSpreadSheaves X BG Q.card ≫ (fibre _ _).ι))
      (ω : W ⟶ Functor.uncurry.obj (StableHomotopy.map₂ (isStableCategory_qcoh _)
        (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T) ⋙
          CategoryTheory.Prod.sectL _ Q ⋙ E.pull),
      (∀ Z, (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsStronglyCocartesian
        (PlainOperator.toModule (PlainOperator.besideModule.obj (NewLabels.colour.obj Q)))
          (t.app Z)) ∧
      (∀ Z, (indexFunctor (representationFamily.proj X BG)).IsHomLift
        (𝟙 (NewLabels.colour.obj Q)) (γ.hom.app Z)) ∧
      (∀ Z, (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
        (actOnModule Q) (ω.app Z)) ∧
      ∀ Z F (ψ : W.obj Z ⟶ E.pull.obj (F, Q)),
        (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift (actOnModule Q) ψ →
        ∃! f : (Functor.uncurry.obj (StableHomotopy.map₂ (isStableCategory_qcoh _)
            (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T)).obj Z ⟶ F,
          ω.app Z ≫ E.pull.map ((f, 𝟙 Q) : (_, Q) ⟶ (F, Q)) = ψ := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hq := (hQ.of_isPullback (IsPullback.of_hasPullback _ (nerveMap PlainOperator.toHecke))).1
  have := (isStableCategory_halfTwisted L).quasicategory
  have := (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} Q.card))).quasicategory
  obtain ⟨M, g, hM, hr, ht, hf, hγ⟩ := exists_crystalPairs hL hA hi Q hb
  obtain ⟨t, ht⟩ := exists_pairModules hq ht
  obtain ⟨γ, hγ⟩ := exists_pairColours (isCoCartesianFibration_representationFamily X BG).1
    (c := pullback.fst (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke) ≫
      pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coloursAt_ι _ _)).trans
      (plainFibreIso_hom_ι_assoc _ _ _))) hγ
  have hE {F F' : ((truncation 2).obj (halfTwisted L : SSet.{u + 1})).HomotopyCategory}
      (h : F ⟶ F') : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
        (𝟙 (labelledModule.obj Q)) ((CategoryTheory.Prod.sectL _ Q ⋙ E.pull).map h) := by
    rw [← labelledModule.map_id]
    exact E.isHomLift_pull ((h, 𝟙 Q) : (F, Q) ⟶ (F', Q))
  obtain ⟨η', hη'⟩ := exists_uncurry η
  obtain ⟨ω, hω, hu⟩ := exists_universalPairs hq hM hr hf η'
    (fun Z => (hη' Z).symm ▸ hη Z.1 Z.2) hE
    (Functor.whiskerLeft (CategoryTheory.Prod.sectL _ Q) E.toPull)
    fun F => E.isStronglyCocartesian_toPull (F, Q)
  exact ⟨_, t, γ, ω, ht, hγ, hω, hu⟩

end SatakeTheory.CoarseFunctor

end
