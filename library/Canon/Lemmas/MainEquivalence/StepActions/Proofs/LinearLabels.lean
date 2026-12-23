import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledFunctor
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LinearFamilies
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.SheafSteps
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.StepReadings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.DualActions

/-!
# Functors with labels are linear

A functor with labels takes half-twisted crystals on bundles with a point to sheaves on local
systems with a point.  It takes the action of a colour to the tensor product with its restriction,
compatibly with products of colours.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isLinearOver_labels`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SegalAction
  LanglandsSpectral.RankOne SatakeTheory.MainEquivalence SatakeTheory.LabelledOperator
open CategoryTheory.Functor.Fiber (fiberInclusion)
open LanglandsTheory.ModuleLabels (fromTupleSheaves)
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Sheaves as tuples of values are sections. -/
theorem toColours_comp_pointReadings {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k)) (Y : Prestack k) :
    toColours hm Y ⋙ pointReadings hm Y ⋙ fiberInclusion =
      mapHo (constantFamily.ofSections (dgPoints.algebra Y) (moduleFamilyProj k)) :=
  (mapHo_comp _ _).symm.trans (congrArg mapHo ((exists_constantTuples hm.1
    (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _))

/-- A functor to modules without steps is that of a map, if both give the same modules. -/
theorem eq_mapHo_of_comp_eq {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {W : Prestack k} {A F : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
    (hQ : IsCoCartesianFibration Q) {colours : A ⟶ representationFamily X W}
    {hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫
      representationFamily.proj X W = plainProj Q ≫ nerveMap PlainOperator.colours}
    {Θ : ((truncation 2).obj F).HomotopyCategory ⥤ (mapHo (stepPartColours hcol') ⋙ indexFunctor
      (pullback.snd (representationFamily.proj X W) (nerveMap (StepShape.operators ⋙
        PlainOperator.colours)))).Fiber ⟨0⟩} {i : F ⟶ stepPart (plainProj Q)}
    (hi : i ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm ⟨0⟩))
    (hΘ : Θ ⋙ fiberInclusion ⋙ mapHo (pullback.fst _ _ ≫ pullback.fst _ _) =
      mapHo (i ≫ pullback.fst _ _ ≫ pullback.fst _ _)) : Θ ⋙ fiberInclusion = mapHo i := by
  have sq := isPullback_stepPartColours hcol'
  have hM := IsCoCartesianFibration.of_isPullback sq hQ
  have := hQ.1
  have := hM.1
  have := quasicategory_of_innerFibration Q
  have := quasicategory_of_innerFibration (stepPartColours hcol' ≫ pullback.snd _ _)
  refine (isPullbackFunctor_mapHo sq).functor_ext (fun a b e₁ e₂ => ?_) ?_
    (hΘ.trans (mapHo_comp _ _))
  · obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    have key {Y : SSet.{u + 1}} (f : stepPart (plainProj Q) ⟶ Y) (h : f.app _ a = f.app _ b) :
        SSet.yonedaEquiv.symm a ≫ f = SSet.yonedaEquiv.symm b ≫ f :=
      (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm h).trans
        (SSet.yonedaEquiv_symm_comp _ _).symm)
    exact congrArg HomotopyCategory.mk (SSet.yonedaEquiv.symm.injective (sq.hom_ext
      (key _ (congrArg (fun x : ((truncation 2).obj A).HomotopyCategory => x.as.as) e₂))
      (key _ (nerveEquiv.injective e₁))))
  · have h : i ≫ stepPartColours hcol' ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm ⟨0⟩) :=
      (congrArg (i ≫ ·) (stepPartColours_comp hcol')).trans hi
    refine Eq.trans ?_ ((mapHo_comp_indexFunctor _ _).trans
      ((congrArg indexFunctor h).trans (indexFunctor_const _))).symm
    refine (congrArg ((Θ ⋙ fiberInclusion) ⋙ ·) (mapHo_comp_indexFunctor _ _).symm).trans ?_
    exact congrArg (Θ ⋙ ·) Functor.Fiber.fiberInclusion_comp_eq_const

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hH hG in
/-- The action of a sheaf on a module over the sources of a Satake map. -/
theorem areNaturallyEquivalent_carriedAction {m : ℕ}
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {g : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1))) :
      SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S)
        (nerveEquiv.symm (ModuleFibre.withModule (wholeObj m) (m + 1)))}
    {a : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1))) :
      SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1)))}
    (hg : IsPair (satakeFamily_colours_proj hχ hS) (forgetColours (wholeObj m) (m + 1))
      (SSet.const O ≫ fromSpreadSheaves X BG m) (𝟙 _) g)
    (ha : Carries (satakeFamily.proj hχ S) (colourAction m id) g a) {K : SSet.{u + 1}}
    {D : K ⟶ fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1)))} {b : K ⟶ K}
    (hb : IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (D ≫ forgetSource hχ S _) (b ≫ D ≫ forgetSource hχ S _)) :
    AreNaturallyEquivalent (D ≫ a) (b ≫ D) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hfst := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  have hg' : IsColoured χ hχ (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (D ≫ forgetSource hχ S _) ((D ≫ g) ≫ forgetSource hχ S _) := by
    refine ⟨?_, ?_⟩
    · have e := (hg.1.comp_left D).comp_right (fibreMap S hS.choose _)
      rw [Category.assoc, Category.assoc, ← forgetSource_coloursAt hS] at e
      exact (congrArg₂ AreNaturallyEquivalent (by simp only [Category.assoc]) rfl).mp e
    · exact (congrArg (Carries _ _ _) (congrArg (· ≫ _) (Category.comp_id D))).mp
        ((hg.2.precomp D).map rfl hfst)
  exact (ha.precomp D).unique (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
    (carries_of_forgetSource hS hG hL hA rfl
      ((congrArg (Carries _ _ _) (Category.assoc _ _ _).symm).mp (hb.carries hG hL hA hg')))

include hH hG in
/-- **Functors with labels are linear**: with one label, they take the action of a sheaf to the
tensor product with its restriction, compatibly with tensor products, if they are the values of a
map of families that keeps colours. -/
theorem exists_isLinearOver_labels [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S)) {K : SSet.{u + 1}} (hK : IsStableCategory K)
    {D : K ⟶ fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject 1))}
    (hD : InfinityCat.IsEquivalence D)
    {c₁ : K ⟶ QCoh (localSystemsWithTuples X BG (Labels.{u} 0))}
    (hc₁ : AreNaturallyEquivalent (c₁ ≫ fromTupleSheaves X BG 1)
      (D ≫ plainFibreMap hΦ (PlainOperator.moduleObject 1)))
    {O : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} 0)) →
      (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : ∀ V, (toColours hm _).obj (hoObj (O V)) = V)
    {a : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} 0)) → (K ⟶ K)}
    (ha : ∀ V, IsAction χ hχ id
      (SSet.const (O V) ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _)
        (D ≫ forgetSource hχ S _) (a V ≫ D ≫ forgetSource hχ S _))
    (ha' : (StableHomotopy.map hK hK (a (𝟙_ _))).IsEquivalence) :
    ∃ w : ∀ V, StableHomotopy.map hK hK (a V) ⋙
        StableHomotopy.map hK (isStableCategory_qcoh _) c₁ ⋙ toColours hm _ ≅
      (StableHomotopy.map hK (isStableCategory_qcoh _) c₁ ⋙ toColours hm _) ⋙
        tensorLeft ((pullbackColourMap hm (restrictToTuple X BG (Labels.{u} 0))).obj V),
      IsLinearOver (pullbackColourMap hm (restrictToTuple X BG (Labels.{u} 0)))
        (StableHomotopy.map hK _ c₁ ⋙ toColours hm _) w := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hR := isCoCartesianFibration_representationFamily X BG
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have hcol' := plainPart_colours (satakeFamily_colours_proj hχ hS)
  have hten := isTensored_stepPartColours hq hR hcol' (isCoCartesianEdge_plainPart_colours hQ
    (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
      (fun f ha hl => exists_value_satakeFamily hχ hS hG hL hA f ha hl hcol')
  have := hD.1
  have := hD.2.1
  have : (mapHo D).IsEquivalence := isEquivalence_hoFunctor_map hD
  obtain ⟨Θ, _, hΘ, hΘ'⟩ := exists_stepAct_iso hQ (hcol := satakeFamily_colours_proj hχ hS) hten
  -- the module alone, without steps
  obtain ⟨i, hi, hi'⟩ : ∃ i : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject 1)) :
      SSet.{u + 1}) ⟶ stepPart (plainProj (satakeFamily.proj hχ S)),
      i ≫ pullback.fst _ _ ≫ pullback.fst _ _ = (fibre _ _).ι ∧
        i ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm ⟨0⟩) := by
    have sq := isPullback_stepPartColours hcol'
    have e : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject 1))).ι ≫
        satakeFamily.proj hχ S = SSet.const (nerveEquiv.symm ⟨0⟩) ≫
          nerveMap (StepShape.operators ⋙ PlainOperator.toHecke) := by
      refine (fibre_ι_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      exact congrArg SSet.const (ComposableArrows.ext₀ StepShape.toHecke_obj_zero.symm)
    exact ⟨sq.lift _ _ e, sq.lift_fst _ _ e, (congrArg (sq.lift _ _ e ≫ ·)
      (stepPartColours_comp hcol').symm).trans (sq.lift_snd _ _ e)⟩
  have hΘi : Θ ⋙ fiberInclusion = mapHo i :=
    eq_mapHo_of_comp_eq hQ hi' (hΘ.trans (congrArg mapHo hi.symm))
  have hC := isSymmetricMonoidal_constantFamily (leftFibrations_dgPointsAlgebra
    (localSystemsWithTuples X BG (Labels.{u} 0))) (isCoCartesianFamily_moduleFamilyProj k).1
      (hasPartitionExtensions_moduleFamilyProj k)
  have := hC.1.1
  have : Quasicategory (constantFamily (systemAlgebras X BG 1) (moduleFamilyProj k)) :=
    quasicategory_of_innerFibration (constantFamily.proj (systemAlgebras X BG 1) _)
  have := hK.quasicategory
  obtain ⟨ι⟩ := (areNaturallyEquivalent_stepModules x₀ hΦ hc₁ hi hi').nonempty_iso_hoFunctor
  let J := mapHo D ⋙ Θ
  have : J.IsEquivalence := Functor.isEquivalence_trans (mapHo D) Θ
  have e₁ : J ⋙ fiberInclusion ⋙ mapHo (stepModules x₀ hΦ) =
      mapHo (D ≫ i ≫ stepModules x₀ hΦ) := by
    refine (congrArg (fun F => mapHo D ⋙ F ⋙ mapHo (stepModules x₀ hΦ)) hΘi).trans ?_
    exact (congrArg (mapHo D ⋙ ·) (mapHo_comp _ _).symm).trans (mapHo_comp _ _).symm
  have e₂ : (StableHomotopy.map hK (isStableCategory_qcoh _) c₁ ⋙ toColours hm _) ⋙
      pointReadings hm _ ⋙ fiberInclusion =
        mapHo (c₁ ≫ constantFamily.ofSections (systemAlgebras X BG 1) (moduleFamilyProj k)) :=
    (congrArg (StableHomotopy.map hK (isStableCategory_qcoh _) c₁ ⋙ ·)
      (toColours_comp_pointReadings hm _)).trans (mapHo_comp _ _).symm
  refine exists_isLinearOver_stepModules x₀ hΦ hten hQ hcc hcol (J := J)
    (eqToIso e₁ ≪≫ ι ≪≫ eqToIso e₂.symm) (a := fun V => StableHomotopy.map hK hK (a V))
    (fun V x hx => ?_) ha'
  have hx' : ((representationReading X BG hm).colour 0).obj V =
      (mapHo (fromSpreadSheaves X BG 0 ≫ (fibre _ _).ι)).obj (hoObj (O V)) :=
    (congrArg ((representationReading X BG hm).colour 0).obj (hO V).symm).trans
      (Functor.congr_obj (toColours_comp_sheafColour X BG hm 0) (hoObj (O V)))
  obtain ⟨g, b, hg, hb, -⟩ := exists_action_satakeFamily hH hS hG (O V)
  obtain ⟨j⟩ := hΘ' (hx.trans hx') hg hb
  obtain ⟨l⟩ := (areNaturallyEquivalent_carriedAction hH hS hG hg hb (ha V)).nonempty_iso_hoFunctor
  let l' : mapHo (a V) ⋙ mapHo D ≅ mapHo D ⋙ mapHo b :=
    eqToIso (mapHo_comp (a V) D).symm ≪≫ l.symm ≪≫ eqToIso (mapHo_comp D b)
  exact ⟨Functor.isoWhiskerRight l' Θ ≪≫ Functor.isoWhiskerLeft (mapHo D) j⟩

end SatakeTheory.CoarseFunctor

end
