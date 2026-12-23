import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CrystalWords

/-!
# The action of a word on a half-twisted crystal

The value of a word on a half-twisted crystal is that of a sheaf which acts on a module with one
label, the crystal at the point of the word.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_labelledModules`: modules are half-twisted crystals.
* `SatakeTheory.MainEquivalence.CrystalWords.exists_valueIso`: values of words as modules.
* `SatakeTheory.MainEquivalence.CrystalWords.nonempty_moduleAction`: actions of their colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  DerivedGeometry.Prestack SatakeTheory.CoarseFunctor _root_.MainEquivalence
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.flat_hopfGroup
  Tori.locallyOfFinitePresentation_hopfGroup

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}

/-- The colours of isomorphic sheaves are isomorphic. -/
theorem exists_colourIso (Q : NewLabels.{u + 1} 0)
    (O : (QCoh (spreadPrestack X BG (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌)
    {D : sheafColours (spreadPrestack X BG (Labels.{u} Q.card))}
    (i : (toSheafColours _).obj (hoObj O) ≅ D) :
    ∃ e : ((representationColours X BG).colour Q).obj D ≅
        (mapHo (fromSpreadSheaves X BG Q.card ≫ (fibre _ _).ι)).obj (hoObj O),
      (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (wholeObj Q.card)) e.hom := by
  have e₀ : ((representationColours X BG).colour Q).obj ((toSheafColours _).obj (hoObj O)) =
      (mapHo (fromSpreadSheaves X BG Q.card ≫ (fibre _ _).ι)).obj (hoObj O) :=
    Functor.congr_obj (toColours_comp_sheafColour X BG (isCoCartesianFamily_moduleFamilyProj k) _)
      (hoObj O)
  rw [← e₀]
  exact ⟨((representationColours X BG).colour Q).mapIso i.symm,
    (representationColours X BG).isHomLift_map (Q := Q) i.inv⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- Half-twisted crystals as modules with labels are the modules that are read as crystals. -/
theorem labelledModules_comp_fromPlain (n : ℕ) :
    labelledModules hS hG n ⋙ fromPlain χ hχ S =
      (satakeRead (hχ := hχ) hH (isCoCartesianFamily_moduleFamilyProj k) hS).module n := by
  have h : (labelledCrystals hS hG n ≫ (fibre _ _).ι) ≫ pullback.fst _ _ =
      (labelledCrystals hS hG n ≫ (plainFibreIso _ (PlainOperator.moduleObject n)).hom) ≫
        (fibre (satakeFamily.proj hχ S) _).ι := by
    rw [Category.assoc, Category.assoc, plainFibreIso_hom_ι]
  exact (mapHo_comp _ _).symm.trans ((congrArg mapHo h).trans (mapHo_comp _ _))

include hH hS in
/-- The family over the sources of a Satake map. -/
theorem isCoCartesianFibration_satakeProj : IsCoCartesianFibration (satakeFamily.proj hχ S) := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  exact isCoCartesianFibration_satakeFamily hχ hS (hG L χ hχ) hL
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)

include hH hS in
/-- Its part without scalars. -/
theorem isCoCartesianFibration_plainProj :
    IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
  .of_isPullback (IsPullback.of_hasPullback _ (nerveMap PlainOperator.toHecke))
    (isCoCartesianFibration_satakeProj hH hS)

include hH hS in
/-- Arrows without scalars, among all. -/
theorem keepsLifts_fromPlain : KeepsLifts (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (indexFunctor (satakeFamily.proj hχ S)) PlainOperator.toHecke (fromPlain χ hχ S) := by
  have hQ := isCoCartesianFibration_satakeProj (hχ := hχ) hH hS
  have hq := isCoCartesianFibration_plainProj (hχ := hχ) hH hS
  have := hQ.1
  have := hq.1
  have := quasicategory_of_innerFibration (satakeFamily.proj hχ S)
  have := quasicategory_of_innerFibration (plainProj (satakeFamily.proj hχ S))
  exact keepsLifts_mapHo hq pullback.condition fun he => hQ.isCoCartesianEdge_app_of_isPullback
    (IsPullback.of_hasPullback _ (nerveMap PlainOperator.toHecke)) he

include hH in
/-- **Objects over a module** are half-twisted crystals. -/
theorem exists_iso_labelledModules {n : ℕ}
    {N : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    (hN : (indexFunctor (plainProj (satakeFamily.proj hχ S))).obj N =
      PlainOperator.moduleObject.{u + 1} n) :
    ∃ (M : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n))))
      (i : N ≅ (labelledModules hS hG n).obj M),
      (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
        (𝟙 (PlainOperator.moduleObject.{u + 1} n)) i.hom := by
  have := (isCoCartesianFibration_plainProj (hχ := hχ) hH hS).1
  have := quasicategory_of_innerFibration (plainProj (satakeFamily.proj hχ S))
  let s : nerve PlainOperator.{u + 1} _⦋0⦌ := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n)
  have h₁ : (mapHo (labelledCrystals hS hG n)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_labelledCrystals (hχ := hχ) hS hG n)
  have h₂ := isEquivalence_fibreToFiber (plainProj (satakeFamily.proj hχ S)) s
  have h := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂
  let i := Functor.objObjPreimageIso (mapHo (labelledCrystals hS hG n) ⋙ fibreToFiber _ s) ⟨N, hN⟩
  exact ⟨_, Functor.Fiber.fiberInclusion.mapIso i.symm, i.inv.2⟩

variable {hH hS hG} {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  {V : 𝒱ᵒᵖ ⥤ sheafColours BG} [V.Monoidal] {U : 𝒱} {W : HoHalfTwisted L ⥤ HoHalfTwisted L}
  (A : CrystalWords hS hG x V U W (satakeRead hH (isCoCartesianFamily_moduleFamilyProj k) hS))
  (a : LabelWord x 𝒱) (T : HoHalfTwisted L)

/-- **The value of a word** is the half-twisted crystal, as a module with labels. -/
theorem CrystalWords.exists_valueIso :
    ∃ i : (LabelWord.atWord _ a ⋙ A.words.value).obj T ≅
        (labelledModules hS hG (a.length + 1)).obj ((A.modules.obj a).obj T),
      (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
        (𝟙 (PlainOperator.moduleObject.{u + 1} (a.length + 1))) i.hom := by
  have hN : (indexFunctor (plainProj (satakeFamily.proj hχ S))).obj
      ((LabelWord.atWord _ a ⋙ A.words.value).obj T) =
        PlainOperator.moduleObject.{u + 1} (a.length + 1) :=
    @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _
      (A.words.colourValues.isHomLift_value (𝟙 ((LabelWord.atWord _ a).obj T)))
  obtain ⟨M, i, hi⟩ := exists_iso_labelledModules hH hS hG hN
  let R := satakeRead (hχ := hχ) hH (isCoCartesianFamily_moduleFamilyProj k) hS
  let F := fromPlain χ hχ S
  have e (Y : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin (a.length + 1))))) :
      F.obj ((labelledModules hS hG (a.length + 1)).obj Y) = (R.module (a.length + 1)).obj Y :=
    Functor.congr_obj (labelledModules_comp_fromPlain hH hS hG _) Y
  let j : (R.module (a.length + 1)).obj M ≅
      (R.module (a.length + 1)).obj ((A.modules.obj a).obj T) :=
    eqToIso (e M).symm ≪≫ F.mapIso i.symm ≪≫ ((A.iso a).app T).symm
  have hj : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) j.hom := by
    have h₁ : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
        (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) (F.map i.inv) :=
      (keepsLifts_fromPlain hH hS).isHomLift (IsHomLift.lift_id_inv _
        (PlainOperator.moduleObject.{u + 1} (a.length + 1)) i)
    have h₂ : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
        (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) ((A.iso a).app T).hom :=
      A.isHomLift_iso a T
    have h₃ := IsHomLift.lift_id_inv (indexFunctor (satakeFamily.proj hχ S))
      (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1)) ((A.iso a).app T)
    have h := h₁.comp_of_eq h₃ (Category.comp_id _)
    exact inferInstanceAs ((indexFunctor (satakeFamily.proj hχ S)).IsHomLift _
      (eqToHom (e M).symm ≫ F.map i.inv ≫ ((A.iso a).app T).inv))
  have hj' : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) j.inv :=
    IsHomLift.lift_id_inv _ _ j
  obtain ⟨f, hf, -⟩ := R.existsUnique hj
  obtain ⟨g, hg, -⟩ := R.existsUnique hj'
  have : (R.module (a.length + 1)).Faithful := BundleRead.faithful_module R _
  let r : M ≅ (A.modules.obj a).obj T := ⟨f, g, (R.module _).map_injective (by simp [hf, hg]),
    (R.module _).map_injective (by simp [hf, hg])⟩
  have hr := isHomLift_labelledModules hS hG r.hom
  exact ⟨i ≪≫ (labelledModules hS hG _).mapIso r, hi.comp_of_eq hr (Category.comp_id _)⟩

/-- **The sheaf of a word acts** on the half-twisted crystal at the point of the word. -/
theorem CrystalWords.nonempty_moduleAction
    {O : (QCoh (spreadPrestack X BG (Labels.{u} a.length)) : SSet.{u + 1}) _⦋0⦌}
    (i : (toSheafColours _).obj (hoObj O) ≅ a.colour V) :
    Nonempty (ModuleAction (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)) id
      (fun _ : Fin 1 => (0 : Fin (a.length + 1)))
      ((mapHo (fromSpreadSheaves X BG a.length ≫ (fibre _ _).ι)).obj (hoObj O))
      ((labelledModules hS hG 1).obj (A.embedding.functor.obj T))
      ((labelledModules hS hG (a.length + 1)).obj ((A.modules.obj a).obj T))) := by
  obtain ⟨e, he⟩ := exists_colourIso ((NewLabels.forgetMarks 0).obj (a.labelSet 0)) O i
  obtain ⟨j, hj⟩ := A.exists_valueIso a T
  let v := A.words.colourValues
  let p := (LabelWord.atWord _ a).obj T
  have h₁ := v.isHomLift_colour p
  have h₂ := v.isStronglyCocartesian_act p
  exact ⟨{
    pair := v.pair.obj p
    colour := v.colour.app p ≪≫ e
    isHomLift_colour := h₁.comp_of_eq he (Category.comp_id _)
    module := v.toModule.app p
    isStronglyCocartesian_module := v.isStronglyCocartesian_toModule p
    value := v.act.app p ≫ j.hom
    isStronglyCocartesian_value := by
      have h₃ := Functor.IsStronglyCocartesian.of_iso
        (indexFunctor (plainProj (satakeFamily.proj hχ S)))
        (𝟙 (PlainOperator.moduleObject.{u + 1} (a.length + 1))) j
      have h : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsStronglyCocartesian
          ((NewLabels.actMarked 1).app (a.labelSet 1) ≫ 𝟙 _) (v.act.app p ≫ j.hom) :=
        @Functor.IsStronglyCocartesian.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₂ h₃
      rwa [Category.comp_id] at h }⟩

end SatakeTheory.MainEquivalence

end
