import Canon.Lemmas.MainEquivalence.StepActions.Proofs.StepColours
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.StepPositions
import Canon.Lemmas.MainEquivalence.StepActions.ReadActions
import Canon.Lemmas.SatakeTheory.Unique.Representations.OutputSpaces

/-!
# Modules with one label are linear over sheaves

Let a map of families take modules with colours to sheaves on spectral spaces, and keep the colours.
Its values on modules with one label are sheaves on local systems with a point.  The functor that
takes a module to this sheaf is linear: it takes the action of a colour to the tensor product with
the restriction of the colour, compatibly with products of colours.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_isLinearOver_stepModules`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat InfinityCat.Operators LanglandsStatement SSet LanglandsSpectral MonoidalCategory
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor SegalAction
open CategoryTheory.Functor.Fiber (fiberInclusion)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {A : SSet.{u + 1}}
  {Q : A ⟶ nerve HeckeActionOperad.{u + 1}} {Φ : plainPart Q ⟶ plainPart (spectralFamily.proj X W)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X W) = plainProj Q)

/-- The positions of the readings of modules with steps. -/
theorem stepModules_comp_index : mapHo (stepModules x₀ hΦ) ⋙
      indexFunctor (constantFamily.proj (systemAlgebras X W 1) (moduleFamilyProj k)) =
    indexFunctor (pullback.snd (plainProj Q) (nerveMap StepShape.operators)) ⋙ StepShape.slots ⋙
      slotPositions := by
  refine (mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor ?_).trans
    (indexFunctor_comp_nerveMap (StepShape.slots ⋙ slotPositions) _))
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (stepSlots hΦ ≫ ·) (rfl :
    slotReading x₀ W 1 ≫ constantFamily.proj _ _ = pullback.fst _ _ ≫ nerveMap slotPositions)) ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap slotPositions)
    (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))

variable [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {colours : A ⟶ representationFamily X W}
  {hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫
    representationFamily.proj X W = plainProj Q ≫ nerveMap PlainOperator.colours}

/-- **Modules with one label are linear over sheaves**, with their readings on local systems with a
point, if the map of families keeps colours and what is carried. -/
theorem exists_isLinearOver_stepModules
    (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
      (nerveMap (StepShape.operators ⋙ PlainOperator.colours)))) (mapHo (stepPartColours hcol'))
        ⟨0⟩ AtFirstPlace) (hQ : IsCoCartesianFibration Q)
    (hcc : ∀ e, IsCoCartesianEdge (plainProj Q) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X W)) (Φ.app _ e))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X W)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X W) (pullback.fst _ _ ≫ colours))
    {𝒦 : Type*} [Category* 𝒦] {J : 𝒦 ⥤ (mapHo (stepPartColours hcol') ⋙ indexFunctor
      (pullback.snd (representationFamily.proj X W)
        (nerveMap (StepShape.operators ⋙ PlainOperator.colours)))).Fiber ⟨0⟩} [J.IsEquivalence]
    {S : 𝒦 ⥤ ColoursQCoh hm (localSystemsWithTuples X W (Labels.{u} 0))}
    (i : J ⋙ fiberInclusion ⋙ mapHo (stepModules x₀ hΦ) ≅ S ⋙ pointReadings hm _ ⋙ fiberInclusion)
    {a : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0)) → 𝒦 ⥤ 𝒦}
    (ha : ∀ V x, (mapHo (pullback.fst _ _)).obj (fiberInclusion.obj x) =
      ((representationReading X W hm).colour 0).obj V →
        Nonempty (a V ⋙ J ≅ J ⋙ act hten ((stepWord _ 1).obj x))) (ha' : (a (𝟙_ _)).IsEquivalence) :
    ∃ w : ∀ V, a V ⋙ S ≅
        S ⋙ tensorLeft ((pullbackColourMap hm (restrictToTuple X W (Labels.{u} 0))).obj V),
      IsLinearOver (pullbackColourMap hm (restrictToTuple X W (Labels.{u} 0))) S w := by
  have hr := isCoCartesianFibration_representationFamily X W
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have hc := IsPullback.of_hasPullback (representationFamily.proj X W)
    (nerveMap (StepShape.operators ⋙ PlainOperator.colours))
  have := (hr.of_isPullback hc).1
  have := quasicategory_of_innerFibration (pullback.snd (representationFamily.proj X W)
    (nerveMap (StepShape.operators ⋙ PlainOperator.colours)))
  have h := isPullbackFunctor_mapHo hc
  obtain ⟨N, ν, ι, hν⟩ := exists_forgetStepModule (hm := hm) (hcol' := hcol') hΦ hcol h x₀ hQ
  obtain ⟨M, j, hj, -, hf', hfμ, hM⟩ := exists_sheafWords (representationReading X W hm) h
    (hasTuples_representationFamily X W)
  let f (V) := SheafOp.ofHom (representationReading X W hm) (j V)
  let g := restrictToTuple X W (Labels.{u} 0)
  let G := pointReadings hm (localSystemsWithTuples X W (Labels.{u} 0))
  have hJ (V) : Nonempty (a V ⋙ J ≅ J ⋙ act hten (M.word.obj V)) := by
    obtain ⟨x, e, hx⟩ := hM V
    rw [e]
    exact ha V x hx
  have : (act hten (M.word.obj (𝟙_ _))).IsEquivalence := by
    obtain ⟨j⟩ := hJ (𝟙_ _)
    have : (J ⋙ act hten (M.word.obj (𝟙_ _))).IsEquivalence :=
      Functor.isEquivalence_of_iso j
    exact Functor.isEquivalence_of_comp_left J _
  let v : fiberInclusion ⋙ mapHo (stepModules x₀ hΦ) ≅
      (J.inv ⋙ S) ⋙ G ⋙ fiberInclusion :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight J.asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft J.inv i ≪≫ (Functor.associator _ _ _).symm
  let Q' := pullPointTuples hm g
  have hS : IsCoCartesianFibration (pullback.snd (plainProj Q) (nerveMap StepShape.operators)) :=
    .of_isPullback (.of_hasPullback _ _) (.of_isPullback (.of_hasPullback _ _) hQ)
  have hi : mapHo (stepPartColours hcol') ⋙ indexFunctor (pullback.snd _ _) =
      indexFunctor (pullback.snd (plainProj Q) (nerveMap StepShape.operators)) :=
    (mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor (stepPartColours_comp hcol'))
  let e := pullPoints hm g
  let q := indexFunctor (pullback.snd (representationFamily.proj X W)
    (nerveMap (StepShape.operators ⋙ PlainOperator.colours)))
  let r := mapHo (stepPartColours hcol')
  let R := mapHo (stepModules x₀ hΦ)
  let C := stepReading (representationReading X W hm) h ⋙ Q'.functor
  let value (m : (r ⋙ q).Fiber ⟨0⟩) : OpTo G (R.obj (fiberInclusion.obj m))
    ((J.inv ⋙ S).obj m) := v.hom.app m
  let op (V) : OpTo G (C.obj (M.word.obj V).obj) ((pullbackColourMap hm g).obj V) :=
    (f V).push Q' e
  have hvalue (m) : IsIso (value m) := (v.app m).isIso_hom
  have hop (V) : IsIso (op V) := by
    have := hj V
    have : IsIso (f V) := inferInstanceAs (IsIso (((representationReading X W hm).read 0).map
      (j V) ≫ eqToHom ((representationReading X W hm).read_point V)))
    have h₁ : IsIso (Q'.functor.map (f V)) := inferInstance
    have h₂ : IsIso (e.app V).1 :=
      (fiberInclusion.mapIso ((asIso (pullPoints hm g)).app V)).isIso_hom
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂
  have hRP : R ⋙ homotopyIndex (valueTuples hm _).proj = (r ⋙ q) ⋙ StepShape.slots ⋙
      slotPositions := (stepModules_comp_index x₀ hΦ).trans (congrArg (· ⋙ _) hi.symm)
  have h₀ (V m) : (homotopyIndex (valueTuples hm _).proj).obj (R.obj
      (hten.pair (M.word.obj V) m)) = (StepShape.slots ⋙ slotPositions).obj (q.obj
        (M.word.obj V).obj) :=
    (Functor.congr_obj hRP _).trans (congrArg (StepShape.slots ⋙ slotPositions).obj
      (hten.obj_pair _ m))
  have hm' (V m) : (moduleOp M hten value V m).positions =
      eqToHom (h₀ V m) ≫ selectSlots (M.word.obj V).t :=
    positions_comp_eq (value m) (isHomLift_map_of_eq hRP (f := (M.word.obj V).t)
      (φ := hten.proj (M.word.obj V) m) inferInstance) (h₀ V m)
  have hv' (V m) : (valueOp M hten value V m).positions =
      eqToHom (h₀ V m) ≫ selectSlots (M.word.obj V).s :=
    positions_comp_eq (value _) (isHomLift_map_of_eq hRP (f := (M.word.obj V).s)
      (φ := hten.toValue (M.word.obj V) m) inferInstance) (h₀ V m)
  have hw' (V m) : (wordOp M hten (ν ≫ ι.hom) op V m).positions =
      eqToHom (h₀ V m) ≫ keepSteps _ := by
    let x := hten.pair (M.word.obj V) m
    let f₁ : OpTo G (N.obj x) ((pullbackColourMap hm g).obj V) :=
      (op V).comp (ι.hom.app x ≫ C.map (hten.wordIso _ m).hom)
    have hf₁ : IsIso f₁ := by
      have h₁ : IsIso (ι.hom.app x) := inferInstance
      have h₂ : IsIso (C.map (hten.wordIso (M.word.obj V) m).hom) := inferInstance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂) (hop V)
    have ed : (indexFunctor (pullback.snd (plainProj Q) (nerveMap StepShape.operators))).obj x =
        q.obj (M.word.obj V).obj := (Functor.congr_obj hi.symm x).trans (hten.obj_pair _ m)
    have hx : (homotopyIndex (valueTuples hm _).proj).IsHomLift ((CommonSlots.colourPositions
        (Fin 1)).forgetOthers.app (StepShape.slots.obj (q.obj (M.word.obj V).obj))) (ν.app x) :=
      ed ▸ (hν x).toIsHomLift
    refine (congrArg OpTo.positions ?_).trans (positions_comp_eq f₁ hx (h₀ V m))
    exact (congrArg (· ≫ op V) (Category.assoc (ν.app x) (ι.hom.app x) _)).trans
      (Category.assoc _ _ _)
  obtain ⟨w, hw, -⟩ := exists_isLinearOver_of_reading M hten (ν ≫ ι.hom)
    (T := pullbackColourMap hm g) value op
    (fun {_ _} f' {_ _} φ hφ => isUniversalArrow_mapHo hS (C := valueTuples hm _)
      (fun _ => isCoCartesianEdge_stepModules x₀ hΦ hQ hcc)
        ((congrArg (fun F => F.IsStronglyCocartesian f' φ) hi).mp hφ))
    (fun x => (isUniversalArrow_of_isStronglyCocartesian (hν x)).comp
      (isUniversalArrow_of_isIso (ι.app x).hom))
    (fun m => isUniversalArrow_of_isIso (value m)) (fun s => (v.hom.naturality s).symm)
    (fun V => isUniversalArrow_of_isIso (op V))
    (fun s => (OpTo.push_map Q' e _ s).symm.trans ((congrArg (OpTo.push Q' e) (hf' s)).trans
      (OpTo.push_comp Q' e _ _)))
    (fun V V' => by
      obtain ⟨H, he⟩ := hfμ V V'
      refine ⟨OpTo.push_comp Q' e _ (f V) ▸ OpTo.push_comp Q' e _ (f V') ▸
        OpTo.disjoint_push Q' e H, ?_⟩
      refine (OpTo.push_comp Q' e _ _).symm.trans ((congrArg (OpTo.push Q' e) he).trans
        ((OpTo.push_tensor Q' e H).trans ?_))
      exact congrArg (OpTo.map · _)
        (OpTo.tensor_congr (OpTo.push_comp Q' e _ _) (OpTo.push_comp Q' e _ _) _))
    (fun V m => by
      rw [hw', hm']
      exact (disjoint_stepPositions (M.word.obj V).mem).comp _)
    (fun V m => by
      rw [hw', hm', hv', ← comp_union]
      refine congrArg (eqToHom _ ≫ ·) (union_stepPositions ?_ _)
      obtain ⟨x, hx, -⟩ := hM V
      rw [hx]
      exact s_stepWord x)
  obtain ⟨w', hw'⟩ := hw.exists_comp (I := J) hJ
  exact hw'.exists_of_iso ((Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight J.asEquivalence.unitIso S ≪≫ Functor.associator _ _ _)

end SatakeTheory.MainEquivalence

end
