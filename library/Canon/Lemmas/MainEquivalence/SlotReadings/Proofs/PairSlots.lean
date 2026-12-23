import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions
import Canon.Lemmas.MainEquivalence.SlotReadings.ModuleReading
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.StepPositions
import Canon.Lemmas.SatakeTheory.ModuleFibre.BaseActions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ColourTuples

/-!
# One colour beside a module, with labels

A colour beside a module has labels in a common set.  It may be forgotten, or it may act on the
module at these labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pairAction`: the colour acts.
* `SatakeTheory.MainEquivalence.CommonSlots.pairSlots`: the colour and the module with their labels.
* `SatakeTheory.MainEquivalence.CommonSlots.union_pairSlots`: the positions.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.Operators LanglandsStatement
  LanglandsStatement.HeckeActionOperad SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s t t' : ℕ}

/-- A colour, of either kind, acts on a module at the labels `e`, where the labels of the module go
to `l`. -/
def pairAction (b : Bool) (e : Fin (r + 1) → Fin t) (l : Fin s → Fin t) :
    ModuleFibre.withModule (oneColour.{u} r b) s ⟶ moduleObject t where
  points := forgetAll _
  scalars := fun i => Fin.elim0 i
  act _ := some e
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := l
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

variable {b : Bool} {e : Fin (r + 1) → Fin t} {l : Fin s → Fin t}

/-- Operations that act at given labels are equal. -/
theorem eq_pairAction {f : ModuleFibre.withModule (oneColour.{u} r b) s ⟶ moduleObject t}
    (hf : f.act (0 : Fin 1) = some e) (hl : f.label = l) : f = pairAction b e l :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) => Subsingleton.elim 0 a ▸ hf) hl
    fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

/-- A Hecke colour acts. -/
theorem actAt_eq : actAt e l = pairAction.{u} true e l :=
  eq_pairAction (compAct_of_index (relabelModule _ l) (colourAction r e) (a := (0 : Fin 1))
    (b := (0 : Fin 1)) rfl) rfl

/-- The Hecke map. -/
theorem heckeMap_eq : heckeMap r = pairAction.{u} true id Fin.elim0 :=
  eq_pairAction rfl (funext fun i => Fin.elim0 i)

/-- A base colour acts. -/
theorem relabelModule_comp_baseAction :
    relabelModule _ l ≫ baseAction r e = pairAction.{u} false e l :=
  eq_pairAction (compAct_of_index (relabelModule _ l) (baseAction r e) (a := (0 : Fin 1))
    (b := (0 : Fin 1)) rfl) rfl

/-- A change of labels after the action. -/
theorem pairAction_comp_relabelModule (q : Fin t → Fin t') :
    pairAction.{u} b e l ≫ relabelModule _ q = pairAction b (q ∘ e) (q ∘ l) :=
  eq_pairAction (compAct_of_none (pairAction b e l) (relabelModule _ q) (a := (0 : Fin 1)) rfl) rfl

namespace CommonSlots

/-- A colour beside a module, with labels in a common set. -/
@[simps operator]
def pairSlots (b : Bool) (e : Fin (r + 1) → Fin t) (l : Fin s → Fin t) :
    CommonSlots.{u + 1} (Fin t) where
  operator := ModuleFibre.withModule (oneColour r b) s
  cluster q := match q with
    | .colour _ => fun _ _ => trivial
    | .module => fun _ _ => trivial
  mark q := match q with
    | .colour _ => e
    | .module => l

/-- The colour is forgotten. -/
def pairToModule : pairSlots.{u} b e l ⟶ (relabel l).obj (moduleAlone s) :=
  ⟨forgetColours (oneColour r b) s, fun q q' h i => by
    match q, q', h with
    | .module, .module, _ => rfl⟩

/-- The colour acts. -/
def pairToValue : pairSlots.{u} b e l ⟶ moduleAlone t :=
  ⟨pairAction b e l, fun q q' h i => by
    match q, q', h with
    | .module, .module, _ => rfl
    | .colour _, .module, _ => rfl⟩

variable (b e l) in
/-- The position of the colour. -/
abbrev pairColour : HeckeActionOperad.toFinPtd.obj (pairSlots.{u} b e l).operator ⟶
    FinPtd.of.{u + 1} 1 :=
  (colourPositions.{u} (Fin t)).forgetOthers.app (pairSlots b e l) ≫ allPoints _

theorem pairColour_zero : pairColour.{u} b e l (0 : Fin 2) = some 0 := by
  refine (comp_allPoints _ _).trans ?_
  have h := ((colourPositions.{u} (Fin t)).position_eq_some
    (X := pairSlots b e l) (a := (0 : Fin 1))).2 rfl
  exact congrArg (Option.map fun _ => 0) h

theorem pairColour_one : pairColour.{u} b e l (1 : Fin 2) = none := by
  refine (comp_allPoints _ _).trans ?_
  rw [Option.map_eq_none_iff]
  refine Option.eq_none_iff_forall_ne_some.2 fun a h => ?_
  have h := congrArg Fin.val ((colourPositions.{u} (Fin t)).position_eq_some
    (X := pairSlots b e l) (p := (1 : Fin 2)) (a := a) |>.1 h)
  exact absurd h (a.isLt : a.val < 1).ne

theorem disjoint_pairSlots : Operators.Disjoint (pairColour.{u} b e l)
    (HeckeActionOperad.toFinPtd.map (pairToModule.{u} (b := b) (e := e) (l := l)).1) := by
  intro (p : Fin 2)
  match p with
  | 0 => exact .inr rfl
  | 1 => exact .inl pairColour_one

theorem union_pairSlots :
    HeckeActionOperad.toFinPtd.map (pairToValue.{u} (b := b) (e := e) (l := l)).1 =
      union (pairColour.{u} b e l)
        (HeckeActionOperad.toFinPtd.map (pairToModule.{u} (b := b) (e := e) (l := l)).1) := by
  funext (p : Fin 2)
  match p with
  | 0 => exact (congrArg (Option.or · _) pairColour_zero).symm
  | 1 => exact (congrArg (Option.or · _) pairColour_one).symm

end CommonSlots

end SatakeTheory.MainEquivalence

end
