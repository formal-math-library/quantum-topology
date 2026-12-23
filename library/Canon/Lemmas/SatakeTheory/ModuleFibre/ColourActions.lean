import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Operations

/-!
# One colour acting on a module with labels

A Hecke colour may act on the module along any map of its labels to those of the module, which are
kept.  The Hecke map and the action of the second of two colours are such actions after a change of
the labels of the module, and a change of labels after an action is one before an action.

## Main definitions

* `SatakeTheory.ModuleFibre.relabelModule`: the colours are kept, the labels of the module change.
* `SatakeTheory.ModuleFibre.colourAction`: one colour acts, the labels of the module are kept.

## Main results

* `SatakeTheory.ModuleFibre.colourAction_comp_relabelModule`
* `SatakeTheory.ModuleFibre.heckeMap_comp_relabelModule`,
  `SatakeTheory.ModuleFibre.relabelModule_comp_colourAction`
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

namespace SatakeTheory.ModuleFibre

/-- Colours beside the module with some labels. -/
abbrev withModule (P : FactorisationOperad.{w}) (s : ℕ) : HeckeActionOperad.{w} :=
  ⟨P, MarkedFin.of 0, s⟩

/-- The colours are kept and the labels of the module change. -/
noncomputable def relabelModule (P : FactorisationOperad.{w}) {s t : ℕ} (l : Fin s → Fin t) :
    withModule P s ⟶ withModule P t :=
  ofPoints (𝟙 P) l

/-- One Hecke colour acts on the module at some of its labels. -/
def colourAction (n : ℕ) {s : ℕ} (e : Fin (n + 1) → Fin s) :
    withModule.{w} (heckeObject n).points s ⟶ moduleObject s where
  points := forgetColour n
  scalars := fun i => Fin.elim0 i
  act _ := some e
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

variable (n : ℕ) {s t : ℕ}

/-- A change of labels after an action is one before an action. -/
theorem colourAction_comp_relabelModule (e : Fin (n + 1) → Fin s) (l : Fin s → Fin t) :
    colourAction.{w} n e ≫ relabelModule _ l = relabelModule _ l ≫ colourAction n (l ∘ e) :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    (compAct_of_none (colourAction n e) (relabelModule _ l) (a := a) rfl).trans
      (compAct_of_index (relabelModule _ l) (colourAction n (l ∘ e)) (a := a) (b := a) rfl).symm)
    rfl fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

/-- A change of labels after the Hecke map is one before an action. -/
theorem heckeMap_comp_relabelModule (l : Fin (n + 1) → Fin t) :
    heckeMap.{w} n ≫ relabelModule _ l = relabelModule _ Fin.elim0 ≫ colourAction n l :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    (compAct_of_none (heckeMap n) (relabelModule _ l) (a := a) rfl).trans
      (compAct_of_index (relabelModule _ Fin.elim0) (colourAction n l) (a := a) (b := a) rfl).symm)
    (funext fun i => Fin.elim0 i) fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

/-- The Hecke map is an action after a change of labels. -/
theorem relabelModule_comp_colourAction :
    relabelModule.{w} _ Fin.elim0 ≫ colourAction n id = heckeMap n :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    compAct_of_index (relabelModule _ Fin.elim0) (colourAction n id) (a := a) (b := a) rfl)
    (funext fun i => Fin.elim0 i) fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

/-- The action of the second of two colours is an action after a change of labels. -/
theorem relabelModule_comp_colourAction_rightLabel (m : ℕ) :
    relabelModule.{w} _ (leftLabel n m) ≫ colourAction m (rightLabel n m) = actSecondMap n m :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    compAct_of_index (relabelModule _ (leftLabel n m)) (colourAction m (rightLabel n m))
      (a := a) (b := a) rfl)
    rfl fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

end SatakeTheory.ModuleFibre
