import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.PairSlots
import Canon.Lemmas.MainEquivalence.StepActions.ColouredSteps
import Canon.Lemmas.MainEquivalence.StepActions.GivenActions
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.SheafSteps

/-!
# Given actions of colours are actions of steps

Let the objects of a category over the operators without scalars be pairs of colours and a module.
A colour at one label acts as a step on the modules with this label.  If the values of the colour on
the modules are given, then they are those of the step.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.MainEquivalence.withoutSteps`: modules with one label, without steps.
* `SatakeTheory.MainEquivalence.exists_moduleAction_iso`: given values are those of a step.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement SegalAction SatakeTheory.LabelledOperator
open CategoryTheory.Functor (BaseChange IsHomLift IsStronglyCocartesian)
open CategoryTheory.Functor.Fiber (fiberInclusion)
open LanglandsTheory.RanTuples (wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace StepShape

theorem operators_obj_one : operators.obj ⟨1⟩ = (⟨wholeObj.{u} 0, 1⟩ : PlainOperator.{u + 1}) :=
  congrArg (fun c => (⟨⟨FinPtd.of 1, c⟩, 1⟩ : PlainOperator)) (funext fun i => by fin_cases i; rfl)

/-- After the only step, the step acts. -/
theorem operators_map_last {d : StepShape.{u + 1}} (hd : d = ⟨1⟩) :
    HEq (operators.map (place (Fin.last d.length) : d ⟶ ⟨0⟩))
      (actAt.{u} (id : Fin 1 → Fin 1) (id : Fin 1 → Fin 1)) := by
  subst hd
  exact toHecke_map_place_one.trans (heq_of_eq ((eq_pairAction rfl
    (funext fun i => Subsingleton.elim (α := Fin 1) _ _)).trans actAt_eq.symm))

/-- Before the only step, the step is forgotten. -/
theorem operators_map_zero {d : StepShape.{u + 1}} (hd : d = ⟨1⟩) :
    HEq (operators.map (place 0 : d ⟶ ⟨0⟩)) (PlainOperator.toModule ⟨wholeObj.{u} 0, 1⟩) := by
  subst hd
  exact toHecke_map_place_zero

end StepShape

section Lifts

variable {𝒮 𝒴 : Type*} [Category* 𝒮] [Category* 𝒴] {P : 𝒴 ⥤ 𝒮} {X X' Y Y' : 𝒮} {f : X ⟶ Y}
  {f' : X' ⟶ Y'} {a b : 𝒴} {φ : a ⟶ b}

theorem isStronglyCocartesian_of_heq (h : P.IsStronglyCocartesian f' φ) (hX : X = X') (hY : Y = Y')
    (hf : HEq f f') : P.IsStronglyCocartesian f φ := by
  subst hX hY hf
  exact h

theorem isHomLift_id_of_eq (h : P.IsHomLift (𝟙 X') φ) (hX : X = X') : P.IsHomLift (𝟙 X) φ := by
  subst hX
  exact h

end Lifts

variable {𝒳 𝒴 𝒞 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  (hc : IsColouring P P' c)

variable {D : 𝒞 ⥤ 𝒴}
  (hD : ∀ {k k' : 𝒞} (f : k ⟶ k'), P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) (D.map f))

include hD in
theorem obj_eq_moduleObject (k : 𝒞) : P'.obj (D.obj k) = PlainOperator.moduleObject 1 :=
  IsHomLift.domain_eq P' (𝟙 (PlainOperator.moduleObject 1)) (D.map (𝟙 k))

/-- Modules with one label, without steps. -/
def withoutSteps : 𝒞 ⥤ (stepColouring hc ⋙ stepBase P).Fiber ⟨0⟩ where
  obj k := ⟨⟨⟨0⟩, D.obj k, (obj_eq_moduleObject hD k).trans StepShape.operators_obj_zero.symm⟩, rfl⟩
  map {k k'} f :=
    let φ : (⟨⟨0⟩, D.obj k, (obj_eq_moduleObject hD k).trans StepShape.operators_obj_zero.symm⟩ :
        BaseChange StepShape.operators P') ⟶
          ⟨⟨0⟩, D.obj k', (obj_eq_moduleObject hD k').trans StepShape.operators_obj_zero.symm⟩ :=
      ⟨𝟙 _, D.map f, (StepShape.operators.map_id _).symm ▸
        isHomLift_id_of_eq (hD f) StepShape.operators_obj_zero⟩
    ⟨φ, IsHomLift.map (stepColouring hc ⋙ stepBase P) φ⟩
  map_id k := Functor.Fiber.hom_ext (BaseChange.Hom.ext rfl (D.map_id k))
  map_comp f g := Functor.Fiber.hom_ext
    (BaseChange.Hom.ext (Category.comp_id _).symm (D.map_comp f g))

variable {hc} in
/-- Maps of modules without steps. -/
theorem isHomLift_total_fiber {m m' : (stepColouring hc ⋙ stepBase P).Fiber ⟨0⟩} (f : m ⟶ m') :
    P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) f.1.total := by
  obtain ⟨⟨d, v, hv⟩, h⟩ := m
  obtain rfl : d = ⟨0⟩ := h
  obtain ⟨⟨d, v', hv'⟩, h⟩ := m'
  obtain rfl : d = ⟨0⟩ := h
  have hb : f.1.base = 𝟙 _ := RelEmbedding.ext fun _ => Subsingleton.elim (α := Fin 1) _ _
  exact isHomLift_id_of_eq ((congrArg (P'.IsHomLift · f.1.total) ((congrArg
    StepShape.operators.map hb).trans (StepShape.operators.map_id ⟨0⟩))).mp f.1.isHomLift)
      StepShape.operators_obj_zero.symm

section Full

variable (hD' : ∀ {k k' : 𝒞} {φ : D.obj k ⟶ D.obj k'},
  P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) φ → ∃! f, D.map f = φ)

include hD'

theorem faithful_withoutSteps : (withoutSteps hc hD).Faithful :=
  ⟨fun {k k'} _ g h => (hD' (hD g)).unique (congrArg (fun φ : (withoutSteps hc hD).obj k ⟶
    (withoutSteps hc hD).obj k' => φ.1.total) h) rfl⟩

theorem full_withoutSteps : (withoutSteps hc hD).Full :=
  ⟨fun {k k'} φ => by
    obtain ⟨f, hf, -⟩ := hD' (isHomLift_total_fiber φ)
    exact ⟨f, Functor.Fiber.hom_ext (BaseChange.Hom.ext
      (RelEmbedding.ext fun _ => Subsingleton.elim (α := Fin 1) _ _) hf)⟩⟩

end Full

theorem isEquivalence_withoutSteps (hD : IsFibreEquivalence P' (PlainOperator.moduleObject 1) D) :
    (withoutSteps hc hD.isHomLift_map).IsEquivalence where
  faithful := faithful_withoutSteps hc hD.isHomLift_map hD.existsUnique
  full := full_withoutSteps hc hD.isHomLift_map hD.existsUnique
  essSurj := ⟨fun m => by
    obtain ⟨⟨d, v, hv⟩, h⟩ := m
    obtain rfl : d = ⟨0⟩ := h
    obtain ⟨a, e, he⟩ := hD.exists_iso (hv.trans StepShape.operators_obj_zero)
    have hid := StepShape.operators.map_id ⟨0⟩
    have he' : P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) e.inv :=
      IsHomLift.lift_id_inv P' _ e
    let φ : ((withoutSteps hc hD.isHomLift_map).obj a).1 ⟶
        (⟨⟨0⟩, v, hv⟩ : BaseChange StepShape.operators P') :=
      ⟨𝟙 _, e.hom, hid.symm ▸ isHomLift_id_of_eq he StepShape.operators_obj_zero⟩
    let ψ : (⟨⟨0⟩, v, hv⟩ : BaseChange StepShape.operators P') ⟶
        ((withoutSteps hc hD.isHomLift_map).obj a).1 :=
      ⟨𝟙 _, e.inv, hid.symm ▸ isHomLift_id_of_eq he' StepShape.operators_obj_zero⟩
    exact ⟨a, ⟨⟨⟨φ, IsHomLift.map (stepColouring hc ⋙ stepBase P) φ⟩,
      ⟨ψ, IsHomLift.map (stepColouring hc ⋙ stepBase P) ψ⟩,
      Functor.Fiber.hom_ext (BaseChange.Hom.ext (Category.comp_id _) e.hom_inv_id),
      Functor.Fiber.hom_ext (BaseChange.Hom.ext (Category.comp_id _) e.inv_hom_id)⟩⟩⟩⟩

variable {A : 𝒞 ⥤ 𝒞} {V : 𝒳} {W : Word (stepBase P) ⟨0⟩ AtFirstPlace}
  (hW : (stepBase P).obj W.obj = ⟨1⟩) (hs : W.s = place (Fin.last _)) {ν : W.obj.total ≅ V}
  (hν : P.IsHomLift (𝟙 (wholeObj.{u} 0)) ν.hom)
  (E : ∀ k, ModuleAction P P' c (id : Fin 1 → Fin 1) (id : Fin 1 → Fin 1) V (D.obj k)
    (D.obj (A.obj k)))

include hW in
theorem obj_pair_eq (k : 𝒞) : P'.obj (E k).pair = StepShape.operators.obj W.obj.base :=
  have := (E k).isStronglyCocartesian_module.toIsHomLift
  (IsHomLift.domain_eq P' (PlainOperator.toModule ⟨wholeObj.{u} 0, 1⟩) (E k).module).trans
    (StepShape.operators_obj_one.symm.trans (congrArg StepShape.operators.obj hW.symm))

include hs hν in
/-- **Given values of a colour** on modules are those of a step. -/
theorem exists_moduleAction_iso (hE : ∀ {k k' : 𝒞} (f : k ⟶ k'),
      (E k).IsMap (E k') (𝟙 V) (D.map f) (D.map (A.map f))) :
    ∃ (β : A ⋙ withoutSteps hc hD ≅
        withoutSteps hc hD ⋙ act (isTensored_stepColouring hc) W)
      (e : ∀ k, (⟨W.obj.base, (E k).pair, obj_pair_eq hW E k⟩ :
        BaseChange StepShape.operators P') ≅
          (isTensored_stepColouring hc).pair W ((withoutSteps hc hD).obj k)), ∀ k,
      c.map (e k).hom.total ≫ ((isTensored_stepColouring hc).wordIso W _).hom.total ≫ ν.hom =
        (E k).colour.hom ∧
      (e k).hom.total ≫ ((isTensored_stepColouring hc).proj W _).total = (E k).module ∧
      (e k).hom.total ≫ ((isTensored_stepColouring hc).toValue W _).total =
        (E k).value ≫ (fiberInclusion.map (β.hom.app k)).total := by
  let hten := isTensored_stepColouring hc
  have hp := obj_pair_eq hW E
  let p (k) : BaseChange StepShape.operators P' := ⟨W.obj.base, (E k).pair, hp k⟩
  have hX : StepShape.operators.obj W.obj.base = ⟨wholeObj.{u} 0, 1⟩ :=
    (congrArg StepShape.operators.obj hW).trans StepShape.operators_obj_one
  have hX' : PlainOperator.colours.obj (StepShape.operators.obj W.obj.base) = wholeObj.{u} 0 :=
    congrArg PlainOperator.colours.obj hX
  have hm (k) : P'.IsStronglyCocartesian (StepShape.operators.map W.t) (E k).module :=
    isStronglyCocartesian_of_heq (E k).isStronglyCocartesian_module hX
      StepShape.operators_obj_zero ((heq_of_eq (congrArg StepShape.operators.map W.mem)).trans
        (StepShape.operators_map_zero hW))
  have hv (k) : P'.IsStronglyCocartesian (StepShape.operators.map W.s) (E k).value :=
    isStronglyCocartesian_of_heq (E k).isStronglyCocartesian_value hX
      StepShape.operators_obj_zero ((heq_of_eq (congrArg StepShape.operators.map hs)).trans
        (StepShape.operators_map_last hW))
  have hγ (k) : P.IsHomLift (𝟙 (wholeObj.{u} 0)) ((E k).colour ≪≫ ν.symm).hom :=
    (E k).isHomLift_colour.comp_of_eq (IsHomLift.lift_id_inv P _ ν) (Category.comp_id _)
  let π (k) : p k ⟶ fiberInclusion.obj ((withoutSteps hc hD).obj k) :=
    ⟨W.t, (E k).module, (hm k).toIsHomLift⟩
  let ω (k) : p k ⟶ fiberInclusion.obj ((withoutSteps hc hD).obj (A.obj k)) :=
    ⟨W.s, (E k).value, (hv k).toIsHomLift⟩
  have hid := (StepShape.operators ⋙ PlainOperator.colours).map_id W.obj.base
  let γ (k) : (stepColouring hc).obj (p k) ≅ W.obj :=
    ⟨⟨𝟙 _, (E k).colour.hom ≫ ν.inv, hid.symm ▸ isHomLift_id_of_eq (hγ k) hX'⟩,
      ⟨𝟙 _, ν.hom ≫ (E k).colour.inv, hid.symm ▸ isHomLift_id_of_eq
        (have := hγ k; IsHomLift.lift_id_inv P _ ((E k).colour ≪≫ ν.symm)) hX'⟩,
      BaseChange.Hom.ext (Category.comp_id _) (by
        change ((E k).colour.hom ≫ ν.inv) ≫ ν.hom ≫ (E k).colour.inv = 𝟙 _
        simp),
      BaseChange.Hom.ext (Category.comp_id _) (by
        change (ν.hom ≫ (E k).colour.inv) ≫ (E k).colour.hom ≫ ν.inv = 𝟙 _
        simp)⟩
  obtain ⟨β, e, h⟩ := exists_act_iso hten (J := withoutSteps hc hD) (A := A) (p := p) (π := π)
    (γ := γ) (ω := ω)
    (fun k => (isPullbackFunctor_toTotal _ P').isStronglyCocartesian _ _
      (IsHomLift.map (BaseChange.toBase _ P') (π k)) (hm k))
    (fun k => IsHomLift.map (stepBase P) (γ k).hom)
    (fun k => (isPullbackFunctor_toTotal _ P').isStronglyCocartesian _ _
      (IsHomLift.map (BaseChange.toBase _ P') (ω k)) (hv k))
    (fun {k k'} f => by
      obtain ⟨u, hu, h₁, h₂, h₃⟩ := hE f
      refine ⟨⟨𝟙 _, u, (StepShape.operators.map_id _).symm ▸ isHomLift_id_of_eq hu hX⟩,
        BaseChange.Hom.ext (Category.comp_id _) ?_, BaseChange.Hom.ext
          ((Category.id_comp _).trans (Category.comp_id _).symm) h₂, BaseChange.Hom.ext
            ((Category.comp_id _).trans (Category.id_comp _).symm) h₃⟩
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ν.inv) (h₁.trans (Category.comp_id _))))
  refine ⟨β, e, fun k => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h k
  refine ⟨?_, congrArg BaseChange.Hom.total h₂, congrArg BaseChange.Hom.total h₃⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ν.hom) (congrArg BaseChange.Hom.total
    h₁)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ν.inv_hom_id).trans
      (Category.comp_id _))))

end SatakeTheory.MainEquivalence
