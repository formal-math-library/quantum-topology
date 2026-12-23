import Canon.Lemmas.SatakeTheory.Existence.Joins.Words
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# One position of a tuple

The colour at one position of a tuple of colours is itself a tuple, to which the whole one projects.
A map that forgets all other positions comes from it.  In a category over the operators, such as the
homotopy category of a family of sheaves, an object over a tuple has a member at each position; a
map to it is a family of maps to its members.

## Main definitions and results

* `SatakeTheory.positionMap X b`: the colour at the position `b` alone.
* `SatakeTheory.positionMap_comp_ofPosition`: maps that forget all other positions.
* `SatakeTheory.HasMembers P`: maps to an object over a tuple are families of maps to its members.
* `SatakeTheory.HasImages P`: universal images along all maps of tuples.
-/

universe w v u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

variable {X Y : FactorisationOperad.{w}}

/-- One position alone. -/
def positionIndex {n : ℕ} (b a : Fin n) : Option (Fin 1) := if a = b then some 0 else none

theorem positionIndex_self {n : ℕ} (b : Fin n) (c : Fin 1) : positionIndex b b = some c :=
  (if_pos rfl).trans (congrArg some (Subsingleton.elim _ _))

theorem eq_of_positionIndex {n : ℕ} {b a : Fin n} {c : Fin 1} (h : positionIndex b a = some c) :
    a = b := by
  by_contra h'
  cases (if_neg h').symm.trans h

/-- The colour at one position of a tuple alone. -/
def positionMap (X : FactorisationOperad.{w}) (b : Fin X.index.card) : X ⟶ single (X.colour b) where
  index := positionIndex b
  label a _ h i := Fin.cast (by rw [eq_of_positionIndex h]; rfl) i
  reflects a _ h i i' hi := by
    obtain rfl := eq_of_positionIndex h
    exact hi
  isHecke_eq_false a _ h hk := by
    obtain rfl := eq_of_positionIndex h
    exact hk
  exists_eq_label c hk j := ⟨b, positionIndex_self b c, j, hk, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ _ _ h h' hne :=
    absurd ((eq_of_positionIndex h.2.choose).trans (eq_of_positionIndex h'.2.choose).symm) hne

/-- A map that forgets all positions but one, on the colour there. -/
def ofPosition (f : X ⟶ Y) {b : Fin X.index.card} (hb : ∀ a c, f.index a = some c → a = b) :
    single (X.colour b) ⟶ Y where
  index := (fun _ => f.index b : Fin 1 → Option (Fin Y.index.card))
  label _ c h i := f.label b c h i
  reflects _ c h i i' := f.reflects b c h i i'
  isHecke_eq_false _ c h hk := f.isHecke_eq_false b c h hk
  exists_eq_label c hk j := by
    obtain ⟨a, h, i, hk', rfl⟩ := f.exists_eq_label c hk j
    obtain rfl := hb a c h
    exact ⟨(0 : Fin 1), h, i, hk', rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ _ _ _ _ hne := absurd (Subsingleton.elim (α := Fin 1) _ _) hne

/-- **A map that forgets all positions but one** comes from the colour there. -/
theorem positionMap_comp_ofPosition (f : X ⟶ Y) {b : Fin X.index.card}
    (hb : ∀ a c, f.index a = some c → a = b) : positionMap X b ≫ ofPosition f hb = f := by
  refine hom_ext_of_before (funext fun a => ?_) (fun a c h h' i => ?_) fun c j a a' h => ?_
  · change (positionIndex b a).bind (fun _ => f.index b) = f.index a
    by_cases h : a = b
    · rw [h, positionIndex_self b 0]
      rfl
    · rw [positionIndex, if_neg h]
      rcases h' : f.index a with _ | c
      · rfl
      · exact absurd (hb a c h') h
  · obtain rfl := hb a c h'
    exact Hom.comp_label (positionMap X a) (ofPosition f hb) (positionIndex_self a 0) h' i
  · obtain ⟨-, -, ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ := h
    · exact h.elim
    · exact h.elim

variable {𝒳 : Type u} [Category.{v} 𝒳]

/-- In a category over the operators the maps to an object over a tuple are the families of maps to
its members. -/
def HasMembers (P : 𝒳 ⥤ FactorisationOperad.{w}) : Prop :=
  ∀ {R X : FactorisationOperad.{w}} {D F : 𝒳} (g : R ⟶ X), P.obj D = R → P.obj F = X →
    ∀ {E : Fin X.index.card → 𝒳} (m : ∀ b, F ⟶ E b)
      (_ : ∀ b, P.IsStronglyCocartesian (positionMap X b) (m b)) (φ : ∀ b, D ⟶ E b)
      (_ : ∀ b, P.IsHomLift (g ≫ positionMap X b) (φ b)),
      ∃! θ : D ⟶ F, P.IsHomLift g θ ∧ ∀ b, θ ≫ m b = φ b

/-- In a category over the operators objects have universal images along all maps of tuples. -/
def HasImages (P : 𝒳 ⥤ FactorisationOperad.{w}) : Prop :=
  ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) (D : 𝒳), P.obj D = X →
    ∃ (F : 𝒳) (φ : D ⟶ F), P.IsStronglyCocartesian f φ

end SatakeTheory
