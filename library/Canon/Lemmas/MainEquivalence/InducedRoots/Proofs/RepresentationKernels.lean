import Canon.Lemmas.MainEquivalence.Families.Proofs.NaturalColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledLetters
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointModules
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ColourKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RepresentationsAlone
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActionKernels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.RepresentationSheaves

/-!
# The sheaves of representations are their kernels

Representations of the dual group act on modules, by their kernels.  Without a module they are read
at the chains of an action as the inverse images of these kernels.

## Main results

* `SatakeTheory.MainEquivalence.exists_readColours_kernel`: the sheaves for the action at any labels.
* `SatakeTheory.MainEquivalence.exists_letters_kernel`: the sheaves for the Hecke map.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad
  SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.ModuleFibre (exists_isColoured_crystals)
open MainEquivalence (IsActionKernel toWholeAction)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **The colours of the values of colours alone** are the values of the colours. -/
theorem _root_.SatakeTheory.ColoursAlone.exists_lift_iso {𝒜 𝒳 𝒴 𝒱 𝒲 : Type*} [Category* 𝒜]
    [Category* 𝒳] [Category* 𝒴] [Category* 𝒱] [Category* 𝒲] {P : 𝒳 ⥤ FactorisationOperad.{u}}
    {P' : 𝒴 ⥤ PlainOperator.{u}} {p : 𝒴 ⥤ 𝒳} {P'' : 𝒲 ⥤ FactorisationOperad.{u}}
    (z : ColoursAlone P P' p) {V : 𝒴 ⥤ 𝒱} {K : 𝒱 ⥤ 𝒲} {S : 𝒳 ⥤ 𝒲} (w : V ⋙ K = p ⋙ S)
    (hS : S ⋙ P'' = P) {X : PlainOperator.{u}} {c : 𝒜 ⥤ 𝒳} (h) :
    ∃ ε : (BaseChange.lift PlainOperator.colours P ((Functor.const 𝒜).obj X) c h ⋙ z.alone ⋙ V) ⋙
        K ≅ c ⋙ S,
      ∀ A, P''.IsHomLift (𝟙 X.points) (ε.hom.app A) := by
  subst hS
  let T := BaseChange.lift PlainOperator.colours _ ((Functor.const 𝒜).obj X) c h
  refine ⟨Functor.isoWhiskerLeft (T ⋙ z.alone) (eqToIso w) ≪≫
    Functor.isoWhiskerLeft T (Functor.isoWhiskerRight z.colour S), fun A => ?_⟩
  have : (S ⋙ P'').IsHomLift (𝟙 X.points) (z.colour.hom.app (T.obj A)) :=
    z.isHomLift_colour (T.obj A)
  have := isHomLift_map_of_comp S P'' (𝟙 X.points) (z.colour.hom.app (T.obj A))
  change P''.IsHomLift (𝟙 X.points)
    ((eqToHom w).app (z.alone.obj (T.obj A)) ≫ S.map (z.colour.hom.app (T.obj A)))
  rw [eqToHom_app]
  infer_instance

/-- The values of colours alone, at one position, lie over its identity. -/
private theorem isHomLift_alone {𝒜 𝒳 𝒴 𝒱 : Type*} [Category* 𝒜] [Category* 𝒳] [Category* 𝒴]
    [Category* 𝒱] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}}
    {p : 𝒴 ⥤ 𝒳} (z : ColoursAlone P P' p) {V : 𝒴 ⥤ 𝒱} {I : 𝒱 ⥤ HeckeActionOperad.{u + 1}}
    (hV : KeepsLifts P' I PlainOperator.toHecke V) {X : PlainOperator.{u + 1}} {c : 𝒜 ⥤ 𝒳}
    (hc : ∀ {A B : 𝒜} (f : A ⟶ B), P.IsHomLift (𝟙 X.points) (c.map f))
    {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {i : Fin X.operator.positions}
    (v : ρ ⟶ Operation.identity X.operator i) (h) {A B : 𝒜} (f : A ⟶ B) :
    I.IsHomLift ((RootTuple.operator ρ).map (𝟙 (RootTuple.single v)))
      ((BaseChange.lift PlainOperator.colours P ((Functor.const 𝒜).obj X) c h ⋙ z.alone ⋙ V).map
        f) :=
  hV.isHomLift_of_comp (z.isHomLift_toHecke
    (BaseChange.Hom.isHomLift ((singleColours c hc v).map f)))

/-- Isomorphic sheaves have isomorphic values. -/
private theorem exists_sheafValues_iso {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {𝒜 ℬ 𝒞 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒟] {T : 𝒜 ⥤ 𝒞}
    {K : 𝒞 ⥤ ℬ} {F : 𝒜 ⥤ ℬ} (j : T ⋙ K ≅ F) (W : ℬ ⥤ 𝒟) (U : 𝒟 ⥤ sheafColours Y) :
    ∃ ν : F ⋙ W ⋙ U ⋙ sheafValues Y ≅ T ⋙ K ⋙ W ⋙ U ⋙ sheafValues Y,
      ∀ A, (valuePositions Y).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (ν.hom.app A) :=
  ⟨Functor.isoWhiskerRight j.symm (W ⋙ U ⋙ sheafValues Y), fun A =>
    ((valueColours Y).map ((W ⋙ U).map (j.inv.app A))).2⟩

/-- Arrows of the fibre over an object lie over its identity. -/
theorem isHomLift_mapHo_fibre {D : Type u} [Category.{0} D] {A K : SSet.{u}} {q : A ⟶ nerve D}
    {Y : D} (g : K ⟶ (fibre q (nerveEquiv.symm Y) : SSet.{u}))
    {a b : ((truncation 2).obj K).HomotopyCategory} (f : a ⟶ b) :
    (indexFunctor q).IsHomLift (𝟙 Y) ((mapHo (g ≫ (fibre _ _).ι)).map f) := by
  have e : mapHo (g ≫ (fibre q (nerveEquiv.symm Y)).ι) ⋙ indexFunctor q = (Functor.const _).obj Y :=
    (congrArg (· ⋙ indexFunctor q) (mapHo_comp _ _)).trans
      (congrArg (mapHo g ⋙ ·) (indexFunctor_fibre q _))
  exact isHomLift_of_comp_eq e f

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)
  [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  (z : RepresentationsAlone hχ S) {n : ℕ}

include hL hA in
/-- Representations alone have the colours of any object with the sections of their kernels. -/
private theorem exists_keepColours_iso {s : ℕ}
    {c : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} n)) ⥤
      ((truncation 2).obj (representationFamily X BG)).HomotopyCategory}
    (i : toColours hm _ ⋙ c ≅ mapHo (fromSpreadSheaves X BG n ≫ (fibre _ _).ι))
    (hi : ∀ M, (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (i.hom.app M))
    {C : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
      sectionsInto (LocalHecke.halfTwistedObjects k H X)
        (ComposableArrows.mk₀ (heckeObject n).points)}
    (hC : AreNaturallyEquivalent (C ≫ toFullFibre _ _)
      (fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _))
    {g : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
      (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (besideLabels.{u} n s)) :
        SSet.{u + 1})}
    (hg : AreNaturallyEquivalent (g ≫ coloursAt (globalAutomorphicFamily.keepColours_proj χ hχ)
      (besideLabels.{u} n s)) (C ≫ toFullFibre _ _)) (h) :
    ∃ ε : (BaseChange.lift PlainOperator.colours _
        ((Functor.const _).obj ⟨(heckeObject n).points, s⟩) (toColours hm _ ⋙ c) h ⋙ z.alone ⋙
          satakeValues hχ S) ⋙ mapHo (globalAutomorphicFamily.keepColours χ hχ) ≅
        mapHo (g ≫ (fibre _ _).ι) ⋙ mapHo (globalAutomorphicFamily.keepColours χ hχ),
      ∀ A, (indexFunctor (automorphicFamily.proj k H X)).IsHomLift
        (𝟙 (heckeObject.{u + 1} n).points) (ε.hom.app A) := by
  have hR := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have : Quasicategory (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) :=
    (isStableCategory_qcoh _).quasicategory
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hq := quasicategory_fibre (automorphicFamily.proj k H X)
    (nerveEquiv.symm (heckeObject.{u + 1} n).points)
  have w : satakeValues hχ S ⋙ mapHo (globalAutomorphicFamily.keepColours χ hχ) =
      mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) ⋙
        mapHo S :=
    (mapHo_comp _ _).symm.trans ((congrArg mapHo ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      pullback.condition).trans (Category.assoc _ _ _).symm))).trans (mapHo_comp _ _))
  have hS' : mapHo S ⋙ indexFunctor (automorphicFamily.proj k H X) =
      indexFunctor (representationFamily.proj X BG) :=
    (mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor hS.choose)
  have hi' (M) : (indexFunctor (automorphicFamily.proj k H X)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) ((mapHo S).map (i.hom.app M)) :=
    have : (mapHo S ⋙ indexFunctor (automorphicFamily.proj k H X)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (i.hom.app M) := hS' ▸ hi M
    isHomLift_map_of_comp (mapHo S) _ _ _
  refine exists_iso_trans_over (z.exists_lift_iso w hS' h) ?_
  refine exists_iso_trans_over ⟨Functor.isoWhiskerRight i (mapHo S), hi'⟩ ?_
  exact exists_iso_trans_over (exists_familyColours hR (Subcomplex.lift_ι _ _)
    (@AreNaturallyEquivalent.symm _ _ hq _ _ hC))
      (exists_iso_symm_over (exists_familyColours hR (coloursAt_ι _ _) hg))

/-- **The sheaves of the colours of representations are their kernels.** -/
theorem exists_readColours_kernel {s : ℕ} (e : Fin (n + 1) → Fin s)
    {c : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} n)) ⥤
      ((truncation 2).obj (representationFamily X BG)).HomotopyCategory}
    (hc : ∀ {A B} (f : A ⟶ B), (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (c.map f))
    (i : toColours hm _ ⋙ c ≅ mapHo (fromSpreadSheaves X BG n ≫ (fibre _ _).ι))
    (hi : ∀ M, (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (i.hom.app M))
    {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
    (h𝒦 : IsActionKernel hS.choose hG e 𝒦) :
    ∃ ν : (z.readings (satakeReadings hS hG hL hA hlift hfac hF)).readColours
        (X₀ := ⟨(heckeObject n).points, s⟩) c hc (toColourPart e) ≅
        𝒦 ⋙ toSheafColours _ ⋙ colourPullback (deRhamMap (imagedAction hG hF e)) ⋙ sheafValues _,
      ∀ A, (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (ν.hom.app A) := by
  refine h𝒦.elim fun C hC => hC.2.elim fun j => ?_
  refine (isStableCategory_halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))).exists_zero.elim
    fun x _ => ?_
  refine (exists_isColoured_crystals hG hA hL C (SSet.const x)).elim fun a h => h.elim
    fun g h => ?_
  have : (toColours hm (spreadPrestack X BG (Labels.{u} n))).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  refine exists_iso_of_precomp (toColours hm _) (ColourReadings.isHomLift_readColours _ hc _)
    (fun f => ((valueColours _).map ((𝒦 ⋙ toSheafColours _ ⋙ colourPullback
      (deRhamMap (imagedAction hG hF e))).map f)).2) ?_
  have hg : ∀ {A B} (f : A ⟶ B), (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
      ((RootTuple.operator _).map (𝟙 (RootTuple.single (toColourPart e))))
        ((mapHo (g ≫ (fibre _ _).ι)).map f) := fun f =>
    ((RootTuple.operator _).map_id (RootTuple.single (toColourPart.{u} e))).symm ▸
      isHomLift_mapHo_fibre g f
  have hc' : ∀ {A B} (f : A ⟶ B), (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points)
        ((toColours hm (spreadPrestack X BG (Labels.{u} n)) ⋙ c).map f) := fun f => hc _
  refine (exists_keepColours_iso hS hL hA hm z i hi hC.1 h.2.2.2.1 fun f =>
    (PlainOperator.colours.map_id _).symm ▸ hc' f).elim fun ε hε => ?_
  refine (exists_read_iso_of_keepColours (hlift := hlift) (hfac := hfac) hF hL hA
    (Y := RootTuple.single (toColourPart e))
    (fun s => ⟨(0 : Fin 1), (PartTuple.position_mem_ofSet s).symm⟩) (fun f => ?_) hg ε hε).elim
      fun η hη => ?_
  · exact isHomLift_alone (X := ⟨(heckeObject n).points, s⟩) (c := toColours hm _ ⋙ c) z
      (keepsLifts_satakeValues hχ hS hG hL hA) hc' (toColourPart e) _ f
  refine exists_iso_trans_over ⟨η, fun A =>
    isHomLift_one (part_single_eq (toColourPart e)) (part_single_eq _) (η.app A) (hη A)⟩ ?_
  refine exists_iso_trans_over (exists_read_iso_chainSheaves hG hA hF e h.1 h.2.2.1 hg) ?_
  exact exists_sheafValues_iso j (toSheafColours (labelsActionFibre L e).deRham)
    (colourPullback (deRhamMap (imagedAction (hlift := hlift) (hfac := hfac) hG hF e)))

/-- **The letters of representations are the kernels of their actions.** -/
theorem exists_letters_kernel
    (hR : (z.readings (satakeReadings hS hG hL hA hlift hfac hF)).IsRead)
    {c : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} n)) ⥤
      ((truncation 2).obj (representationFamily X BG)).HomotopyCategory}
    (hc : ∀ {A B} (f : A ⟶ B), (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (c.map f))
    (i : toColours hm _ ⋙ c ≅ mapHo (fromSpreadSheaves X BG n ≫ (fibre _ _).ι))
    (hi : ∀ M, (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (i.hom.app M))
    {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L (id : Fin (n + 1) → _)).deRham)}
    (h𝒦 : IsActionKernel hS.choose hG id 𝒦) :
    ∃ ν : (z.readings (satakeReadings hS hG hL hA hlift hfac hF)).readColours
        (X₀ := ⟨(heckeObject n).points, 0⟩) c hc
          (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl) ≅
        (𝒦 ⋙ toSheafColours _ ⋙ colourPullback (deRhamMap (imagedAction hG hF id)) ⋙
          sheafValues _) ⋙ pullImaged (ModuleOperation.toOperation.map (toWholeAction n)),
      ∀ A, (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (ν.hom.app A) :=
  hR.exists_letters_iso hc (exists_readColours_kernel hS hG hL hA hF hm z id hc i hi h𝒦)

end SatakeTheory.MainEquivalence

end
