import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ForgetColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleColour

/-!
# Base colours acting on a module with labels

A base colour may be tensored with a Hecke colour that has the same labels, or act on the module
after the Hecke colour: both are the same operation.

## Main definitions

* `SatakeTheory.ModuleFibre.baseColour`: one base colour.
* `SatakeTheory.ModuleFibre.baseAction`: it acts on the module at some of its labels.
* `SatakeTheory.ModuleFibre.baseBesideHecke`: one base colour and one Hecke colour.

## Main results

* `SatakeTheory.ModuleFibre.actHecke_comp_baseAction`: the two orders.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsTheory

namespace SatakeTheory.ModuleFibre

/-- One base colour with `n + 1` labels in one cluster. -/
abbrev baseColour (n : ℕ) : FactorisationOperad.{w} :=
  ⟨FinPtd.of 1, fun _ => FactorisationColour.whole n false⟩

/-- A base colour acts on the module at some of its labels. -/
def baseAction (n : ℕ) {s : ℕ} (e : Fin (n + 1) → Fin s) :
    withModule.{w} (baseColour n) s ⟶ moduleObject s where
  points := forgetAll _
  scalars := fun i => Fin.elim0 i
  act _ := some e
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.2

/-- One base colour and one Hecke colour, with `n + 1` labels each. -/
abbrev baseBesideHecke (n : ℕ) : FactorisationOperad.{w} :=
  ⟨FinPtd.of 2,
    Fin.cons (FactorisationColour.whole n false) fun _ => FactorisationColour.whole n true⟩

/-- The base colour is kept. -/
def keepBase (n : ℕ) : baseBesideHecke.{w} n ⟶ baseColour n where
  index := (Fin.cons (some (0 : Fin 1)) fun _ => none : Fin 2 → Option (Fin 1))
  label (a : Fin 2) _ h := by
    match a, h with
    | 0, _ => exact id
  reflects (a : Fin 2) _ h i i' _ := by
    match a, h with
    | 0, _ => trivial
  isHecke_eq_false (a : Fin 2) _ h _ := by
    match a, h with
    | 0, _ => rfl
  exists_eq_label _ h := nomatch h
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ (a : Fin 2) _ ha := by
    obtain ⟨h, h', -⟩ := ha
    match a, h, h' with
    | 0, h, _ => exact nomatch h

/-- The Hecke colour is kept. -/
def keepHecke (n : ℕ) : baseBesideHecke.{w} n ⟶ (heckeObject n).points where
  index := (Fin.cons none fun _ => some (0 : Fin 1) : Fin 2 → Option (Fin 1))
  label (a : Fin 2) _ h := by
    match a, h with
    | 1, _ => exact id
  reflects (a : Fin 2) _ h i i' _ := by
    match a, h with
    | 1, _ => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) 0 b), j, rfl, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ (a : Fin 2) (a' : Fin 2) ha ha' hne := by
    obtain ⟨-, h, -⟩ := ha
    obtain ⟨-, h', -⟩ := ha'
    match a, a', h, h', hne with
    | 1, 1, _, _, hne => exact absurd rfl hne

/-- The base colour is tensored with the Hecke colour. -/
def tensorBase (n : ℕ) : baseBesideHecke.{w} n ⟶ (heckeObject n).points where
  index := fun _ => some (0 : Fin 1)
  label (a : Fin 2) _ _ := by
    match a with
    | 0 => exact id
    | 1 => exact id
  reflects (a : Fin 2) _ _ i i' _ := by
    match a with
    | 0 => trivial
    | 1 => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) 0 b), j, rfl, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ (a : Fin 2) (a' : Fin 2) ha ha' hne := by
    obtain ⟨h, -⟩ := ha
    obtain ⟨h', -⟩ := ha'
    match a, a', h, h', hne with
    | 1, 1, _, _, hne => exact absurd rfl hne

/-- The Hecke colour acts and the base colour is kept. -/
def actHecke (n : ℕ) :
    withModule.{w} (baseBesideHecke n) 0 ⟶ withModule (baseColour n) (n + 1) where
  points := keepBase n
  scalars := fun i => Fin.elim0 i
  act (a : Fin 2) :=
    match a with
    | 0 => none
    | 1 => some fun i => i
  index_of_act (a : Fin 2) h := by
    match a with
    | 0 => exact nomatch (h : false = true)
    | 1 => rfl
  cluster_of_act (a : Fin 2) h _ _ := by
    match a with
    | 0 => exact nomatch (h : false = true)
    | 1 => trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total (a : Fin 2) (a' : Fin 2) h h' hne := by
    match a, a' with
    | 1, 1 => exact absurd rfl hne
    | 0, _ => exact nomatch (h.1 : false = true)
    | 1, 0 => exact nomatch (h'.1 : false = true)

/-- Maps of the base colour and the Hecke colour to the module are determined by the labels at
which they act. -/
theorem baseBesideHecke_hom_ext {n s t : ℕ} {f g : withModule.{w} (baseBesideHecke n) s ⟶
    moduleObject t} (h₀ : f.act (0 : Fin 2) = g.act (0 : Fin 2))
    (h₁ : f.act (1 : Fin 2) = g.act (1 : Fin 2)) (hl : f.label = g.label) : f = g := by
  refine action_hom_ext (factorisation_hom_ext (funext fun a => ?_) (fun _ b => Fin.elim0 b)
    fun b => Fin.elim0 b) (funext fun i => Fin.elim0 i) (fun (a : Fin 2) => ?_) hl
      fun (a : Fin 2) (a' : Fin 2) h h' hlt => ?_
  · exact (show ∀ o o' : Option (Fin 0), o = o' from fun o o' => by
      rcases o with _ | b <;> rcases o' with _ | b'
      · rfl
      · exact Fin.elim0 b'
      · exact Fin.elim0 b
      · exact Fin.elim0 b) _ _
  · match a with
    | 0 => exact h₀
    | 1 => exact h₁
  · match a, a' with
    | 1, 1 => exact absurd hlt (f.before_irrefl _)
    | 0, _ => exact nomatch h.2
    | 1, 0 => exact nomatch h'.2

/-- **The base colour may act after the Hecke colour** or be tensored with it before. -/
theorem actHecke_comp_baseAction (n : ℕ) :
    actHecke.{w} n ≫ baseAction n id = ofPoints (tensorBase n) id ≫ heckeMap n :=
  baseBesideHecke_hom_ext
    ((compAct_of_index (actHecke n) (baseAction n id) (a := (0 : Fin 2)) (b := (0 : Fin 1))
      rfl).trans (compAct_of_index (ofPoints (tensorBase n) id) (heckeMap n) (a := (0 : Fin 2))
        (b := (0 : Fin 1)) rfl).symm)
    ((compAct_of_none (actHecke n) (baseAction n id) (a := (1 : Fin 2)) rfl).trans
      (compAct_of_index (ofPoints (tensorBase n) id) (heckeMap n) (a := (1 : Fin 2))
        (b := (0 : Fin 1)) rfl).symm)
    (funext fun i => Fin.elim0 i)

/-- The Hecke colour acts and the base colour is forgotten. -/
theorem actHecke_comp_forgetColours (n : ℕ) :
    actHecke.{w} n ≫ forgetColours _ (n + 1) = ofPoints (keepHecke n) id ≫ heckeMap n :=
  baseBesideHecke_hom_ext
    ((compAct_of_index (actHecke n) (forgetColours _ (n + 1)) (a := (0 : Fin 2)) (b := (0 : Fin 1))
      rfl).trans (compAct_of_none (ofPoints (keepHecke n) id) (heckeMap n) (a := (0 : Fin 2))
        rfl).symm)
    ((compAct_of_none (actHecke n) (forgetColours _ (n + 1)) (a := (1 : Fin 2)) rfl).trans
      (compAct_of_index (ofPoints (keepHecke n) id) (heckeMap n) (a := (1 : Fin 2))
        (b := (0 : Fin 1)) rfl).symm)
    (funext fun i => Fin.elim0 i)

end SatakeTheory.ModuleFibre
