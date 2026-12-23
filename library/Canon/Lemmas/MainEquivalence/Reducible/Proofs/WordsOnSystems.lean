import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CrystalWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsUnderFunctors
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.AutomorphicPairs
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.UniversalCrystals
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.VacuumModules

/-!
# Values of words on bundles and on local systems

A Langlands functor with labels takes the values of words on half-twisted crystals to sheaves on
local systems with points of the curve.  Let `e` be its left adjoint.  The maps from an exterior
product of the half-twisted crystal `e B` to the values of a word are the actions of a crystal.  So
they give maps on local systems, and these are determined by what they do after the unit of `B`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.BundleRead.WordModules.readsValues`: modules that are values of words.
* `SatakeTheory.MainEquivalence.CrystalWords.exists_fullMap`: the maps on local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open MainEquivalence (LabelWord)
open MainEquivalence.LabelWord (atWord)

noncomputable section

/-- The units of two adjunctions between the same functors, one of them a composite. -/
theorem CategoryTheory.Adjunction.exists_unit_comp_map {A B C : Type*} [Category* A] [Category* B]
    [Category* C] {F : A ⥤ B} {T : B ⥤ A} (a : F ⊣ T) {e : B ⥤ C} {R : C ⥤ B} (b : e ⊣ R)
    (b' : F ⋙ e ⊣ R ⋙ T) (X : A) : ∃ α : e.obj (F.obj X) ≅ e.obj (F.obj X),
      b'.unit.app X ≫ T.map (R.map α.hom) = a.unit.app X ≫ T.map (b.unit.app (F.obj X)) :=
  ⟨(b'.leftAdjointUniq (a.comp b)).app X, (b'.unit_leftAdjointUniq_hom_app (a.comp b) X).trans
    (by simp)⟩

namespace MainEquivalence.LabelWord

open SatakeTheory SatakeTheory.MainEquivalence Opposite

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {B : Prestack k} {𝒳 𝒴 𝒞 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B)} {V : 𝒱ᵒᵖ ⥤ sheafColours B} [V.Monoidal] {U : 𝒱} {M : 𝒞 ⥤ 𝒴} {W : 𝒞 ⥤ 𝒞}
  (A : ActingWords P' c K x V U M W)

namespace ActingWords

include A

theorem isHomLift_value (a : LabelWord x 𝒱) {Y Y' : 𝒞} (f : Y ⟶ Y') : P'.IsHomLift
    (𝟙 (PlainOperator.moduleObject.{u + 1} (a.length + 1))) ((atWord 𝒞 a ⋙ A.value).map f) :=
  (congrArg (P'.IsHomLift · _) ((labelSets 1 ⋙ NewLabels.over (PlainOperator.moduleObject 1) ⋙
    LabelledOperator.relabel).map_id (op a))).mp
      (A.colourValues.isHomLift_value ((atWord 𝒞 a).map f))

theorem isHomLift_map {a b : LabelWord x 𝒱} (i : a.Hom b) (Y : 𝒞) :
    P'.IsHomLift (changeModule.{u} i.labelMap)
      ((Functor.whiskerRight (BundleRead.atWordMap 𝒞 i) A.value).app Y) :=
  (congrArg (P'.IsHomLift · _) (BundleRead.labelSets_over_toPath i)).mp
    (A.colourValues.isHomLift_value ((BundleRead.atWordMap 𝒞 i).app Y))

theorem isHomLift_step (a : LabelWord x 𝒱) (Y : 𝒞) : P'.IsHomLift
    (𝟙 (PlainOperator.moduleObject.{u + 1} (a.length + 1))) ((A.step a).inv.app Y) :=
  have : P'.IsHomLift (𝟙 (PlainOperator.moduleObject.{u + 1} (a.length + 1)))
    ((A.step a).app Y).hom := (A.isWordStep a).isHomLift Y
  IsHomLift.lift_id_inv P' _ ((A.step a).app Y)

end ActingWords

end MainEquivalence.LabelWord

namespace SatakeTheory.MainEquivalence

section Words

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : Prestack.point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] {V : 𝒱}
  {S : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (S.space n)} {T : BundleRead S P Z I} {𝒞 : Type*} [Category* 𝒞]
  {W : 𝒞 ⥤ 𝒞} {𝒴₀ : Type*} [Category* 𝒴₀] {F : 𝒴₀ ⥤ 𝒴}
  {N : (Paths (LabelWord x 𝒱))ᵒᵖ × 𝒞 ⥤ 𝒴₀}
  (t : ∀ a : LabelWord x 𝒱, W ⋙ atWord 𝒞 a ⋙ N ≅ atWord 𝒞 ((LabelWord.mul V).obj a) ⋙ N)
  {D : T.WordModules x V W} {e : ∀ a, D.obj a ⋙ T.module (a.length + 1) ≅ atWord 𝒞 a ⋙ N ⋙ F}
  (he : ∀ (a : LabelWord x 𝒱) (Y : 𝒞),
    P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) ((e a).hom.app Y))
  (hD : ∀ {a b : LabelWord x 𝒱} (f : a.Hom b), D.map f ≫ (e a).hom =
    (e b).hom ≫ Functor.whiskerRight (BundleRead.atWordMap 𝒞 f) (N ⋙ F))
  (hD' : ∀ (a : LabelWord x 𝒱) (Y : 𝒞),
    (T.module (a.length + 1)).map ((D.step a).app Y) ≫ (e a).hom.app (W.obj Y) =
      (e ((LabelWord.mul V).obj a)).hom.app Y ≫ F.map ((t a).inv.app Y))

/-- Modules that are the values of words. -/
def BundleRead.WordModules.readsValues : D.ReadsValues F (N := fun a => atWord 𝒞 a ⋙ N)
    (fun f => Functor.whiskerRight (BundleRead.atWordMap 𝒞 f) N) fun a => (t a).inv where
  iso a := (e a).symm
  isHomLift_iso a B :=
    have : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1)))
      ((e a).app B).hom := he a B
    IsHomLift.lift_id_inv P _ ((e a).app B)
  iso_map {a b} f B :=
    (Iso.inv_comp_eq ((e b).app B)).2 (((Iso.eq_comp_inv ((e a).app B)).2
      (NatTrans.congr_app (hD f) B)).trans (Category.assoc _ _ _))
  iso_step a B :=
    (Iso.inv_comp_eq ((e ((LabelWord.mul V).obj a)).app B)).2
      (((Iso.eq_comp_inv ((e a).app (W.obj B))).2 (hD' a B)).trans (Category.assoc _ _ _))

end Words

section Transfer

attribute [local instance] quasicategory_dgAlgebra Tori.flat_hopfGroup
  Tori.locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  {L : StackLine (bunStack X (hopfGroup k H))} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hH : HopfAlgebra.IsReductive k H) (hL : IsDetLine L)
  (hLS : (localSystems X BG).IsPerfectArtinStack)
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  (hI : IsIdentityOnTuples S)
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
  (hC : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (indexFunctor (spectralFamily.proj X BG))
    (mapHo (spectralFamily.keepColours X BG)) (mapHo (Φ ≫ pullback.fst _ _)))
  {i₀ : mapHo (i ≫ (fibre _ _).ι) ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
    ((mapHo c ⋙ toColours (isCoCartesianFamily_moduleFamilyProj k) (localSystems X BG)) ⋙
      pullbackColourMap _ (forgetTuple X BG (ULift.{u} (Fin 0)))) ⋙
        (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0}
  (hi₀ : ∀ M, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) (i₀.hom.app M))
  -- words
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {x : point k ⟶ schemeDeRham X}
  [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint] {𝒱 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] {V : 𝒱ᵒᵖ ⥤ sheafColours BG} [V.Monoidal] {U : 𝒱}
  {W : HoHalfTwisted L ⥤ HoHalfTwisted L}
  (A : CrystalWords hS hG x V U W (satakeRead hH (isCoCartesianFamily_moduleFamilyProj k) hS))
  -- their values on local systems
  {D : (spectralReading x₀ BG
    (isCoCartesianFamily_moduleFamilyProj k)).bundleRead.WordModules x U W}
  (ε : D.ReadsValues (mapHo (Φ ≫ pullback.fst _ _)) (N := fun a => atWord _ a ⋙ A.words.value)
    (fun f => Functor.whiskerRight (BundleRead.atWordMap _ f) A.words.value)
      fun a => (A.words.step a).inv)
  {B : sheafColours (localSystems X BG)}
  (adj₁ : ofSheafColours _ ⋙ e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c ⋙ toSheafColours _)
  (y : ∀ a : LabelWord x 𝒱, CrystalPair (hm := isCoCartesianFamily_moduleFamilyProj k)
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl)
    (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (fullCrystal a) 0
    ((mapHo (i ≫ (fibre _ _).ι)).obj (e.obj ((ofSheafColours _).obj B))))

include hL hLS hI hc adj hi hcolim in
/-- **Maps to the values of words on bundles are maps to their values on local systems.** -/
theorem CrystalWords.exists_fullMap :
    ∃ Θ : (A.modules.fullMaps (splitProd X (squareRootGerbe L))
          ((halfTwistedSheaf L).obj (e.obj ((ofSheafColours _).obj B)))).Map
        (D.fullMaps (splitSystems X BG) ((toSheafColours _).obj ((StableHomotopy.map
          (isStableCategory_halfTwisted L) (isStableCategory_qcoh (localSystems X BG)) c).obj
            (e.obj ((ofSheafColours _).obj B))))),
      ∀ a Y, (Function.Bijective fun r =>
          (colourPullback ((splitSystems X BG).base (a.length + 1))).map (adj₁.unit.app B) ▷ _ ≫
            Θ.app (a := a) (T := Y) r) ∧
        ∀ {Z : sheafColours ((systemSpaces X BG).space (a.length + 1))} (ν : (D.obj a).obj Y ⟶ Z),
          (Function.Bijective fun h : {h : (y a).object ⟶ (atWord _ a ⋙ A.words.value).obj Y //
              (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
                (actingCrystal a.length (Fin.elim0 : Fin 0 → Fin (a.length + 1))) h} =>
            (hC.crystals _).value (spectralCrystals x₀ BG) (y a) (i := i₀.app _) (hi₀ _) h.2
              (j := (ε.iso a).app Y) (ε.isHomLift_iso a Y) ≫ ν) →
          Function.Bijective fun r => Θ.app (a := a) (T := Y) r ≫ ν := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let E := e.obj ((ofSheafColours _).obj B)
  obtain ⟨hR, hG'⟩ := leftFibrations_chains (X := X) hH
  have hI₀ := isColouring_satakeFamily hχ hS (hG' L χ hχ) hR
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
  have hv : (indexFunctor (plainProj (satakeFamily.proj hχ S))).obj
      ((mapHo (i ≫ (fibre _ _).ι)).obj E) = PlainOperator.moduleObject 0 :=
    Functor.congr_obj ((congrArg (· ⋙ indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo_comp i _)).trans (congrArg (mapHo i ⋙ ·) (indexFunctor_fibre _ _))) E
  have e₁ : (mapHo (pullback.fst _ _)).obj ((mapHo (i ≫ (fibre _ _).ι)).obj E) =
      ((satakeRead (hχ := hχ) hH hm hS).module 0).obj ((hoHalfTwistedFst L _).obj E) :=
    Functor.congr_obj (mapHo_fst_eq_module hH hS hm hi) E
  have he₁ : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) (eqToIso e₁).hom :=
    IsHomLift.eqToHom_domain_lift_id e₁ (@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _
      ((keepsLifts_plainPart (isCoCartesianFibration_satake hH hS)).isHomLift (IsHomLift.id hv)))
  have := quasicategory_qcoh (localSystems X BG)
  have := InfinityCat.Operators.isEquivalence_underlyingToColours
    (LanglandsSpectral.sheafTensor (localSystems X BG))
  have : (toSheafColours (localSystems X BG)).IsEquivalence := this
  let q := (toSheafColours (localSystems X BG)).asEquivalence.symm
  obtain ⟨α, hα⟩ := Adjunction.exists_unit_comp_map (F := ofSheafColours (localSystems X BG))
    q.toAdjunction adj adj₁ B
  let ε₀ := BundleRead.WordModules.readsValues A.words.step A.isHomLift_iso A.map_iso A.step_iso
  let s := splitProd X (squareRootGerbe L)
  let s' := splitSystems X BG
  let C := StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c
  let f : (colourPullback (s.base 0)).obj ((halfTwistedSheaf L).obj E) ⟶
      (crystalsAtStart L 0).obj ((hoHalfTwistedFst L _).obj E) := (crystalsAtStartFst L 0 E).inv
  have : IsIso f := (crystalsAtStartFst L 0 E).isIso_inv
  let f' : (colourPullback (s'.base 0)).obj ((toSheafColours _).obj (C.obj E)) ⟶
      (colourPullback (s'.base 0)).obj ((toSheafColours _).obj (C.obj E)) :=
    (colourPullback (s'.base 0)).map ((toSheafColours _).map (C.map α.hom))
  obtain ⟨Θ, hΘ⟩ := exists_transferredWords A.words.isHomLift_value A.words.isHomLift_map
    A.words.isHomLift_step (satakeCrystals hH hS hm) (satakeCrystalFunctor hH hS hI) ε₀
      (spectralCrystals x₀ BG) (hC.crystals _) ε y he₁ s f (i' := i₀.app E) (hi₀ E) s' f' hI₀
          fun m => existsUnique_plainMap (isCoCartesianFibration_satake hH hS)
  have h₀ (a : LabelWord x 𝒱) (Y : HoHalfTwisted L) :=
    (satakeCrystalFunctor hH hS hI).bijective_wordValue (satakeCrystals hH hS hm) ε₀ y he₁ s f hI₀
      (fun m => existsUnique_plainMap (isCoCartesianFibration_satake hH hS)) (a := a) (B := Y)
        (@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ (A.words.isHomLift_value a (𝟙 Y)))
  refine ⟨Θ, fun a Y => ⟨(Function.Bijective.of_comp_iff _ (h₀ a Y)).1 ?_,
    fun ν h => (Function.Bijective.of_comp_iff _ (h₀ a Y)).1 ?_⟩⟩
  · have h := bijective_crystalValue x₀ hH hL hLS hS hI hc adj hi hΦ hcolim hC hi₀
      ((ofSheafColours _).obj B) ((colourPullback (s'.base 0)).mapIso (q.unitIso.app B)) (y a)
        (j₁ := (ε.iso a).app Y) (ε.isHomLift_iso a Y)
    refine (congrArg Function.Bijective (funext fun r => ?_)).mp (s'.bijective_ofBeside_comp _ h)
    refine Eq.symm ((congrArg (_ ≫ ·) (hΘ r.2)).trans
      ((s'.whiskerRight_comp_ofBeside f' _ _).trans ?_))
    refine congrArg (s'.ofBeside · _) ?_
    exact ((colourPullback (s'.base 0)).map_comp _ _).symm.trans
      ((congrArg (colourPullback (s'.base 0)).map hα).trans
        ((colourPullback (s'.base 0)).map_comp _ _))
  · have : IsIso f' := ((colourPullback (s'.base 0)).mapIso
      ((toSheafColours _).mapIso (C.mapIso α))).isIso_hom
    refine (congrArg Function.Bijective (funext fun r => ?_)).mp
      ((s'.bijective_ofBeside f').comp h)
    exact ((congrArg (· ≫ ν) (hΘ r.2)).trans (s'.ofBeside_comp f' _ ν)).symm

end Transfer

end SatakeTheory.MainEquivalence

end
