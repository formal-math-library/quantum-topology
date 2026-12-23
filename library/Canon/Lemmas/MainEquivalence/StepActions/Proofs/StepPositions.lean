import Canon.Lemmas.MainEquivalence.Commutators.TensorOperations
import Canon.Lemmas.MainEquivalence.SlotReadings.PositionLevels
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ColourPoints
import Canon.Lemmas.MainEquivalence.StepActions.StepShape

/-!
# The positions of steps

The positions of steps beside a module are those of the steps and that of the module.  Before the
first step acts, the position of the module is kept; after the last one has acted, all positions go
to that of the module.

## Main definitions and results

* `SatakeTheory.MainEquivalence.keepSteps`: the positions of the steps.
* `SatakeTheory.MainEquivalence.selectSlots`: the positions that an operation sends to the module.
* `SatakeTheory.MainEquivalence.disjoint_stepPositions`,
  `SatakeTheory.MainEquivalence.union_stepPositions`: how they are related.
-/

universe u w

open CategoryTheory InfinityCat InfinityCat.Operators LanglandsStatement
  SatakeTheory.LabelledOperator
open LanglandsStatement.HeckeActionOperad (slotMap slot_positionsMap slot_castAdd slot_natAdd)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The selection of all positions. -/
def allPoints (m : FinPtd.{w}) : m ⟶ FinPtd.of.{w} 1 := fun _ => some 0

theorem comp_allPoints {m m' : FinPtd.{w}} (f : m ⟶ m') (p : Fin m.card) :
    (f ≫ allPoints m') p = (f p).map fun _ => 0 := by
  change (f p).bind _ = _
  rcases f p with _ | q <;> rfl

/-- An invertible map keeps all positions. -/
theorem comp_allPoints_of_isIso {m m' : FinPtd.{w}} (f : m ⟶ m') [IsIso f] :
    f ≫ allPoints m' = allPoints m := by
  funext p
  rw [comp_allPoints]
  have h : (f ≫ inv f) p = some p := congrFun (IsIso.hom_inv_id f) p
  change (f p).bind _ = some p at h
  rcases hf : f p with _ | q
  · rw [hf] at h
    cases h
  · rfl

theorem eq_allPoints_of_isIso {m : FinPtd.{w}} (f : m ⟶ FinPtd.of.{w} 1) [IsIso f] :
    f = allPoints m := by
  have h : allPoints (FinPtd.of.{w} 1) = 𝟙 _ :=
    funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  rw [← comp_allPoints_of_isIso f, h, Category.comp_id]

variable {d : StepShape.{u + 1}} {s t : d ⟶ ⟨0⟩}

/-- The positions of the module with its steps. -/
abbrev slotPositions : CommonSlots.{u + 1} (Fin 1) ⥤ FinPtd.{u + 1} :=
  CommonSlots.forget (Fin 1) ⋙ HeckeActionOperad.toFinPtd

/-- The positions of the steps. -/
abbrev keepSteps (d : StepShape.{u + 1}) :
    slotPositions.obj (StepShape.slots.obj d) ⟶ FinPtd.of.{u + 1} 1 :=
  (CommonSlots.colourPositions.{u} (Fin 1)).forgetOthers.app (StepShape.slots.obj d) ≫ allPoints _

/-- The positions that an operation sends to the module. -/
abbrev selectSlots (t : d ⟶ ⟨0⟩) :
    slotPositions.obj (StepShape.slots.obj d) ⟶ FinPtd.of.{u + 1} 1 :=
  slotPositions.map (StepShape.slots.map t) ≫ allPoints _

theorem keepSteps_castAdd (a : Fin d.length) :
    keepSteps d (Fin.castAdd 1 a : Fin (d.length + 1)) = some 0 := by
  refine (comp_allPoints _ _).trans ?_
  have h := ((CommonSlots.colourPositions.{u} (Fin 1)).position_eq_some
    (X := StepShape.slots.obj d) (a := a)).2 rfl
  exact congrArg (Option.map fun _ => 0) h

theorem keepSteps_last :
    keepSteps d (Fin.natAdd d.length (0 : Fin 1) : Fin (d.length + 1)) = none := by
  refine (comp_allPoints _ _).trans ?_
  rw [Option.map_eq_none_iff]
  refine Option.eq_none_iff_forall_ne_some.2 fun a h => ?_
  have h := congrArg Fin.val ((CommonSlots.colourPositions.{u} (Fin 1)).position_eq_some.1 h)
  exact absurd h (a.isLt).ne

theorem toFinPtd_comp_allPoints {x y : HeckeActionOperad.{w}} (f : x ⟶ y) (p : Fin x.positions) :
    (HeckeActionOperad.toFinPtd.map f ≫ allPoints _) p = (slotMap f (x.slot p)).map fun _ => 0 := by
  refine (comp_allPoints _ _).trans ?_
  rw [← slot_positionsMap, Option.map_map]
  rfl

theorem selectSlots_last (t : d ⟶ ⟨0⟩) :
    selectSlots t (Fin.natAdd d.length (0 : Fin 1) : Fin (d.length + 1)) = some 0 := by
  refine (toFinPtd_comp_allPoints (StepShape.slots.map t).1 _).trans ?_
  exact congrArg (fun s => (slotMap (StepShape.slots.map t).1 s).map fun _ => 0)
    ((slot_natAdd _).trans Fin.lastCases_last)

theorem selectSlots_castAdd (t : d ⟶ ⟨0⟩) (a : Fin d.length) :
    selectSlots t (Fin.castAdd 1 a : Fin (d.length + 1)) =
      if a.castSucc < (show Fin (0 + 1) ↪o Fin (d.length + 1) from t) 0 then some 0 else none := by
  refine (toFinPtd_comp_allPoints (StepShape.slots.map t).1 _).trans ?_
  refine (congrArg (fun s => (slotMap (StepShape.slots.map t).1 s).map fun _ => 0)
    (slot_castAdd _)).trans ?_
  refine (apply_ite (Option.map _) _ _ _).trans ?_
  refine if_congr (isSome_act_stepOperation (0 : Fin 1) t a) rfl ?_
  rcases h : (StepShape.slots.map t).1.points.index a with _ | b
  · rfl
  · exact b.elim0

/-- Before the first step acts, the position of the module is kept. -/
theorem disjoint_stepPositions (ht : AtFirstPlace t) :
    Operators.Disjoint (keepSteps d) (selectSlots t) := by
  intro (p : Fin (d.length + 1))
  induction p using Fin.addCases with
  | left a =>
    refine .inr ((selectSlots_castAdd t a).trans (if_neg ?_))
    rw [ht]
    exact Fin.not_lt_zero _
  | right i => exact .inl (Subsingleton.elim (α := Fin 1) 0 i ▸ keepSteps_last)

/-- After the last step has acted, all positions are those of the module. -/
theorem union_stepPositions (hs : s = place (Fin.last d.length)) (t : d ⟶ ⟨0⟩) :
    selectSlots s = union (keepSteps d) (selectSlots t) := by
  funext (p : Fin (d.length + 1))
  induction p using Fin.addCases with
  | left a =>
    refine ((selectSlots_castAdd s a).trans (if_pos ?_)).trans
      (congrArg (Option.or · _) (keepSteps_castAdd a)).symm
    rw [hs]
    exact a.castSucc_lt_last
  | right i =>
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 i
    exact (selectSlots_last s).trans (congrArg₂ Option.or keepSteps_last (selectSlots_last t)).symm

/-- After all steps have acted. -/
theorem s_stepWord {𝒜 : Type*} [Category* 𝒜] {q : 𝒜 ⥤ StepShape.{w}} {n : ℕ} (x : q.Fiber ⟨n⟩) :
    ((stepWord q n).obj x).s = place (Fin.last _) := by
  have h {y : StepShape.{w}} (e : y = ⟨n⟩) : eqToHom e ≫
      (place (Fin.last n) : (⟨n⟩ : StepShape.{w}) ⟶ ⟨0⟩) = place (Fin.last y.length) := by
    subst e
    exact Category.id_comp _
  exact h x.2

/-- Arrows over the base go to arrows over their images. -/
theorem isHomLift_map_of_eq {𝒳 𝒟 𝒢 ℬ : Type*} [Category* 𝒳] [Category* 𝒟] [Category* 𝒢]
    [Category* ℬ] {R : 𝒳 ⥤ 𝒢} {P : 𝒢 ⥤ ℬ} {q : 𝒳 ⥤ 𝒟} {K : 𝒟 ⥤ ℬ} (e : R ⋙ P = q ⋙ K) {c d : 𝒟}
    {f : c ⟶ d} {x y : 𝒳} {φ : x ⟶ y} (hφ : q.IsHomLift f φ) : P.IsHomLift (K.map f) (R.map φ) := by
  have h : (q ⋙ K).IsHomLift (K.map f) φ := by
    subst_hom_lift q f φ
    exact IsHomLift.map (q ⋙ K) φ
  rw [← e] at h
  exact SegalAction.isHomLift_map _ _

/-- The positions of an operation after an arrow over a map of positions. -/
theorem positions_comp_eq {𝒮 E : Type*} [Category* 𝒮] [Category* E] {P : E ⥤ FinPtd.{w}}
    {hP : IsOperatorCategory P} {G : 𝒮 ⥤ Colours hP} {a b : E} {z : 𝒮} (f : OpTo G b z) [IsIso f]
    {φ : a ⟶ b} {c c' : FinPtd.{w}} {g : c ⟶ c'} (hg : P.IsHomLift g φ) (h : P.obj a = c) :
    (f.comp φ).positions = eqToHom h ≫ g ≫ allPoints _ := by
  subst_hom_lift P g φ
  have : IsIso f.positions := inferInstanceAs (IsIso (P.map f ≫ eqToHom (G.obj z).2))
  exact (OpTo.positions_comp φ f).trans ((congrArg (P.map φ ≫ ·) (eq_allPoints_of_isIso _)).trans
    (Category.id_comp _).symm)

end SatakeTheory.MainEquivalence

end
