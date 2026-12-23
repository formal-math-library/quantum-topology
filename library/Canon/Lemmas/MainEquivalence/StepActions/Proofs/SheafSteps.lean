import Canon.Lemmas.MainEquivalence.StepActions.StepModules
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SheafActions

/-!
# Sheaves as steps on a module with one label

A sheaf on the prestack of one point, as the only step beside a module with one label, acts on the
module as its transport along the action of one colour does.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_stepPartColours`: modules with steps are modules.
* `SatakeTheory.MainEquivalence.exists_stepAct_iso`: transports compute the actions of sheaves.
-/

universe u w

open CategoryTheory Simplicial Limits CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral SegalAction
  SatakeTheory.LabelledOperator
open AlgebraicGeometry (Spec)
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)
open InfinityCat.SegalFibration (mapHo mapHo_comp fibreHoAt)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace StepShape

/-- One step beside a module is one colour. -/
theorem toHecke_obj_one : (operators.{u + 1} ⋙ PlainOperator.toHecke).obj ⟨1⟩ =
    ModuleFibre.withModule (wholeObj.{u} 0) 1 :=
  congrArg (fun c => ModuleFibre.withModule ⟨FinPtd.of 1, c⟩ 1)
    (funext fun i => by fin_cases i; rfl)

/-- No steps beside a module are the module alone. -/
theorem toHecke_obj_zero :
    (operators.{w} ⋙ PlainOperator.toHecke).obj ⟨0⟩ = moduleObject 1 :=
  congrArg (fun c => ModuleFibre.withModule ⟨FinPtd.of 0, c⟩ 1) (funext fun i => i.elim0)

/-- Operations of at most one colour on a module, for equal colours. -/
theorem heq_of_act {J : FinPtd.{w}} {c c' : Fin J.card → FactorisationColour.{w}} (hc : c = c')
    {s t : ℕ} {d : Fin 0 → FactorisationColour.{w}}
    {f : ModuleFibre.withModule ⟨J, c⟩ s ⟶ ModuleFibre.withModule ⟨FinPtd.of 0, d⟩ t}
    {g : ModuleFibre.withModule ⟨J, c'⟩ s ⟶ moduleObject t}
    (ha : HEq (HeckeActionOperad.Hom.act f) (HeckeActionOperad.Hom.act g))
    (hl : HeckeActionOperad.Hom.label f = HeckeActionOperad.Hom.label g)
    (h : ∀ a a' : Fin J.card, a = a') : HEq f g := by
  obtain rfl : d = Fin.elim0 := funext fun i => i.elim0
  exact SatakeTheory.heq_of_act hc ha hl h

/-- After the only step, the step acts. -/
theorem toHecke_map_place_one : HEq ((operators ⋙ PlainOperator.toHecke).map
    (place 1 : (⟨1⟩ : StepShape.{w}) ⟶ ⟨0⟩)) (ModuleFibre.colourAction.{w} 0 id) := by
  refine heq_of_act (J := FinPtd.of 1) (funext fun i => by fin_cases i; rfl)
    (Function.hfunext rfl fun i i' hi => ?_) rfl fun a a' => Subsingleton.elim (α := Fin 1) a a'
  obtain rfl := eq_of_heq hi
  fin_cases i
  exact heq_of_eq (congrArg some (funext fun i => Subsingleton.elim (α := Fin 1) _ _))

/-- Before the only step, the step is forgotten. -/
theorem toHecke_map_place_zero : HEq ((operators ⋙ PlainOperator.toHecke).map
    (place 0 : (⟨1⟩ : StepShape.{u + 1}) ⟶ ⟨0⟩))
      (ModuleFibre.forgetColours (wholeObj.{u} 0) 1) := by
  refine heq_of_act (J := FinPtd.of 1) (funext fun i => by fin_cases i; rfl)
    (Function.hfunext rfl fun i i' hi => ?_) rfl fun a a' => Subsingleton.elim (α := Fin 1) a a'
  obtain rfl := eq_of_heq hi
  fin_cases i
  exact heq_of_eq rfl

end StepShape

/-- Modules with steps, with their colours, are modules. -/
theorem isPullback_stepPartColours {A R : SSet.{w}} {Q : A ⟶ nerve HeckeActionOperad.{w}}
    {r : R ⟶ nerve FactorisationOperad.{w}} {colours : A ⟶ R}
    (hcol : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫ r =
      plainProj Q ≫ nerveMap PlainOperator.colours) :
    IsPullback (pullback.fst (plainProj Q) (nerveMap StepShape.operators) ≫ pullback.fst _ _)
      (stepPartColours hcol ≫ pullback.snd _ _) Q
        (nerveMap (StepShape.operators ⋙ PlainOperator.toHecke)) :=
  (stepPartColours_comp hcol).symm ▸
    (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

/-- Objects of the homotopy category over an object of the base are vertices of the fibre. -/
theorem exists_fibreToFiber_eq {D : Type w} [Category.{0} D] {A : SSet.{w}} {p : A ⟶ nerve D}
    {d : D} (x : (indexFunctor p).Fiber d) :
    ∃ v : (fibre p (nerveEquiv.symm d) : SSet.{w}) _⦋0⦌,
      (fibreToFiber p (nerveEquiv.symm d)).obj (HomotopyCategory.mk v) = x := by
  have h : p.app _ x.1.as.as = nerveEquiv.symm d := nerveEquiv.injective x.2
  exact ⟨⟨x.1.as.as, h ▸ Subcomplex.mem_ofSimplex_obj _⟩, rfl⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  (hQ : IsCoCartesianFibration Q) {colours : A ⟶ representationFamily X W}
  {hcol : colours ≫ representationFamily.proj X W = Q ≫ nerveMap algebraPart}
  {hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫
    representationFamily.proj X W = plainProj Q ≫ nerveMap PlainOperator.colours}
  (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
    (nerveMap (StepShape.operators ⋙ PlainOperator.colours)))) (mapHo (stepPartColours hcol'))
      ⟨0⟩ AtFirstPlace)

include hQ in
/-- **Transports compute the actions of sheaves** as steps, through one equivalence. -/
theorem exists_stepAct_iso :
    ∃ Θ : ((truncation 2).obj (fibre Q (nerveEquiv.symm (moduleObject 1)) :
        SSet.{u + 1})).HomotopyCategory ⥤ (mapHo (stepPartColours hcol') ⋙ indexFunctor
          (pullback.snd (representationFamily.proj X W) (nerveMap (StepShape.operators ⋙
            PlainOperator.colours)))).Fiber ⟨0⟩,
      Θ.IsEquivalence ∧ Θ ⋙ Functor.Fiber.fiberInclusion ⋙
        mapHo (pullback.fst _ _ ≫ pullback.fst _ _) = mapHo (fibre Q _).ι ∧
      ∀ {O : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
        {x : (indexFunctor (pullback.snd (representationFamily.proj X W)
          (nerveMap (StepShape.operators ⋙ PlainOperator.colours)))).Fiber ⟨1⟩}
        {g : (fibre Q (nerveEquiv.symm (moduleObject 1)) : SSet.{u + 1}) ⟶
          fibre Q (nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} 0) 1))}
        {b : (fibre Q (nerveEquiv.symm (moduleObject 1)) : SSet.{u + 1}) ⟶
          fibre Q (nerveEquiv.symm (moduleObject 1))},
        (mapHo (pullback.fst _ _)).obj (Functor.Fiber.fiberInclusion.obj x) =
          (mapHo (fromSpreadSheaves X W 0 ≫ (fibre _ _).ι)).obj (hoObj O) →
        IsPair hcol (ModuleFibre.forgetColours (wholeObj 0) 1)
          (SSet.const O ≫ fromSpreadSheaves X W 0) (𝟙 _) g →
        Carries Q (ModuleFibre.colourAction 0 id) g b →
          Nonempty (mapHo b ⋙ Θ ≅ Θ ⋙ act hten ((stepWord _ 1).obj x)) := by
  have hR := isCoCartesianFibration_representationFamily X W
  -- the family of colours over steps
  let p := pullback.snd (representationFamily.proj X W)
    (nerveMap (StepShape.operators ⋙ PlainOperator.colours))
  have sM := isPullback_stepPartColours hcol'
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sM
    (s := nerveEquiv.symm (⟨1⟩ : StepShape.{u + 1}))
    (v := nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} 0) 1))
    (ComposableArrows.ext₀ StepShape.toHecke_obj_one)
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sM
    (s := nerveEquiv.symm (⟨0⟩ : StepShape.{u + 1})) (v := nerveEquiv.symm (moduleObject 1))
    (ComposableArrows.ext₀ StepShape.toHecke_obj_zero)
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (representationFamily.proj X W) (nerveMap (StepShape.operators ⋙ PlainOperator.colours)))
    (s := nerveEquiv.symm (⟨1⟩ : StepShape.{u + 1})) (v := nerveEquiv.symm (wholeObj.{u} 0))
    (ComposableArrows.ext₀ (congrArg (·.points) StepShape.toHecke_obj_one))
  have hrp : IsCoCartesianFibration (stepPartColours hcol' ≫ p) := .of_isPullback sM hQ
  have hp : IsCoCartesianFibration p := .of_isPullback (.of_hasPullback _ _) hR
  have := hQ.1
  have := quasicategory_fibre Q (nerveEquiv.symm (moduleObject.{u + 1} 1))
  have := hrp.1
  have := quasicategory_of_innerFibration (stepPartColours hcol' ≫ p)
  have : (mapHo e'.inv).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_of_isIso e'.inv)
  have := InfinityCat.SegalFibration.isEquivalence_fibreHoAt p (stepPartColours hcol') hrp.1
    (nerveEquiv.symm (⟨0⟩ : StepShape.{u + 1}))
  have hJ : e'.inv ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = (fibre _ _).ι := by
    rw [← he', e'.inv_hom_id_assoc]
  refine ⟨mapHo e'.inv ⋙ fibreHoAt p (stepPartColours hcol') _,
    Functor.isEquivalence_trans (mapHo e'.inv) (fibreHoAt p (stepPartColours hcol') _),
    ?_, fun {O x g b} hx hg hb => ?_⟩
  · have h := congrArg mapHo hJ
    rw [mapHo_comp, mapHo_comp] at h
    exact h
  obtain ⟨v, rfl⟩ := exists_fibreToFiber_eq x
  have hge : (g ≫ e.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      g ≫ (fibre _ _).ι := by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]
  have h₁ : Carries (stepPartColours hcol' ≫ p) (place 1 : (⟨1⟩ : StepShape.{u + 1}) ⟶ ⟨0⟩)
      (g ≫ e.inv) (b ≫ e'.inv) :=
    .of_isPullback_of_heq sM hQ StepShape.toHecke_obj_one StepShape.toHecke_obj_zero
      StepShape.toHecke_map_place_one hge (congrArg (b ≫ ·) hJ) hb
  have h₂ : Carries (stepPartColours hcol' ≫ p) (place 0 : (⟨1⟩ : StepShape.{u + 1}) ⟶ ⟨0⟩)
      (g ≫ e.inv) e'.inv :=
    .of_isPullback_of_heq sM hQ StepShape.toHecke_obj_one StepShape.toHecke_obj_zero
      StepShape.toHecke_map_place_zero hge (hJ.trans (Category.id_comp _).symm) hg.2
  have hx' : (SSet.const v : (fibre Q (nerveEquiv.symm (moduleObject 1)) : SSet.{u + 1}) ⟶ _) ≫
      c.hom = SSet.const O ≫ fromSpreadSheaves X W 0 := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    rw [Category.assoc, hc, Category.assoc, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (congrArg (·.as.as) hx)
  have hy : ((g ≫ e.inv) ≫ InfinityCat.fibreMap (stepPartColours hcol') rfl _) ≫ c.hom =
      g ≫ coloursAt hcol _ := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    have hγ : stepPartColours hcol' ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ pullback.fst _ _ ≫ colours := pullback.lift_fst _ _ _
    have h := congrArg (· ≫ colours) hge
    simp only [Category.assoc] at h ⊢
    rw [hc, coloursAt_ι, ← h, ← hγ]
    exact congrArg (g ≫ e.inv ≫ ·) (Straightening.fibreMap_ι_assoc _ rfl _ _)
  have hi : AreNaturallyEquivalent
      ((g ≫ e.inv) ≫ InfinityCat.fibreMap (stepPartColours hcol') rfl _) (SSet.const v) := by
    have h := hg.1.comp_right c.inv
    rw [← hy, ← hx'] at h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  obtain ⟨j⟩ := nonempty_act_iso hp.1 hrp.1 hten (ht := (rfl : AtFirstPlace (place 0))) hi h₂ h₁
  rw [mapHo_comp] at j
  exact ⟨j⟩

end SatakeTheory.MainEquivalence

end
