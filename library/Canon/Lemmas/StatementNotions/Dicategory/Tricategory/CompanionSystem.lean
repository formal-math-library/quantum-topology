/-
The companion systems of the bicategories of morphisms of a dicategory object.
-/
import Canon.Lemmas.Bicategory.Companions.Natural
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompanionComposites

/-!
# Companion systems in a dicategory object

The bicategory of morphisms between two 0-cells of a dicategory object has a companion system. Its
tight morphisms are the isomorphisms of 1-cells over identities and its cores are the isomorphisms
of 2-cells.

## Main definitions

* `StatementNotions.HomBicategory.companions C a b`: the companion system.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b : ZeroCell C}
  {D E F G D' E' F' D'' E'' : HomBicategory C a b}

/-- An isomorphism of 2-cells, or none: the cores of the companion system. -/
def Core (f : D ⟶ E) (g : D' ⟶ E') : Type v := Option (f.1 ≅ g.1)

/-- A core over two isomorphisms of 1-cells. -/
def Core.IsOver {f : D ⟶ E} {g : D' ⟶ E'} (φ : Tight D D') (ψ : Tight E E') (p : Core f g) : Prop :=
  ∃ h : p.isSome, HomBicategory.IsOver φ.1.hom ψ.1.hom (p.get h).hom

open Classical in
/-- Two cores, one above the other. -/
def Core.stack {f : D ⟶ E} {g : E ⟶ F} {f' : D' ⟶ E'} {g' : E' ⟶ F'} :
    Core f f' → Core g g' → Core (f ≫ g) (f' ≫ g')
  | some p, some q =>
    if w : IsEqUpTo (C.t₁.toFunctor.map p.hom) (C.s₁.toFunctor.map q.hom) then some (stackIso p q w)
    else none
  | _, _ => none

/-- The composite of two cores. -/
def Core.trans {f : D ⟶ E} {g : D' ⟶ E'} {h : D'' ⟶ E''} : Core f g → Core g h → Core f h
  | some p, some q => some (p ≪≫ q)
  | _, _ => none

/-- Two isomorphisms with one isomorphism between them, one above the other. -/
theorem Core.stack_some {f : D ⟶ E} {g : E ⟶ F} {f' : D' ⟶ E'} {g' : E' ⟶ F'} (p : f.1 ≅ f'.1)
    (q : g.1 ≅ g'.1) (w : IsEqUpTo (C.t₁.toFunctor.map p.hom) (C.s₁.toFunctor.map q.hom)) :
    Core.stack (some p) (some q) = some (stackIso p q w) :=
  dif_pos w

/-- Two cores, one above the other, are over the outer isomorphisms. -/
theorem Core.IsOver.stack {f : D ⟶ E} {g : E ⟶ F} {f' : D' ⟶ E'} {g' : E' ⟶ F'} {φ : Tight D D'}
    {ψ : Tight E E'} {χ : Tight F F'} {p : Core f f'} {q : Core g g'} (hp : p.IsOver φ ψ)
    (hq : q.IsOver ψ χ) : (p.stack q).IsOver φ χ := by
  obtain ⟨e, o⟩ := hp
  obtain ⟨e', o'⟩ := hq
  match p, q, e, e', o, o' with
  | some p, some q, _, _, o, o' =>
    rw [Core.stack_some p q (o.composable o')]
    exact ⟨rfl, o.stack o'⟩

variable (C a b) in
/-- The companion system of the bicategory of morphisms from `a` to `b`. -/
def companions : Companions.{v, v} (HomBicategory C a b) where
  Tight := Tight
  refl := Tight.refl
  trans := Tight.trans
  refl_trans := Tight.refl_trans
  trans_refl := Tight.trans_refl
  trans_assoc := Tight.trans_assoc
  companion := Tight.companion
  unitIso := companionUnit
  compIso := companionComp
  compIso_assoc := companionComp_assoc
  unitIso_left := companionUnit_left
  unitIso_right := companionUnit_right
  Core := Core
  IsOver := Core.IsOver
  cell φ ψ p h := companionCell φ ψ (p.get h.fst) h.snd
  idCore f := some (Iso.refl f.1)
  isOver_idCore f := ⟨rfl, isOver_id f⟩
  cell_idCore := companionCell_id
  transCore := Core.trans
  isOver_transCore {a b a' b' a'' b'' f g h φ ψ φ' ψ' p q} hp hq := by
    obtain ⟨e, o⟩ := hp
    obtain ⟨e', o'⟩ := hq
    match p, q, e, e', o, o' with
    | some p, some q, _, _, o, o' => exact ⟨rfl, o.comp o'⟩
  cell_transCore {a b a' b' a'' b'' f g h φ ψ φ' ψ' p q} hp hq := by
    obtain ⟨e, o⟩ := hp
    obtain ⟨e', o'⟩ := hq
    match p, q, e, e', o, o' with
    | some p, some q, _, _, o, o' => exact companionCell_paste o o'
  glueCore := Core.stack
  isOver_glueCore := Core.IsOver.stack
  cell_glueCore {a b c a' b' c' f g f' g' φ ψ χ p q} hp hq := by
    have hpq := hp.stack hq
    obtain ⟨e, o⟩ := hp
    obtain ⟨e', o'⟩ := hq
    match p, q, e, e', o, o' with
    | some p, some q, _, _, o, o' =>
      have key (r : Core (f ≫ g) (f' ≫ g')) (hr : r = some (stackIso p q (o.composable o')))
          (h : r.IsOver φ χ) : (companionCell φ χ (r.get h.fst) h.snd).hom =
            (companionCell φ χ (stackIso p q (o.composable o')) (o.stack o')).hom := by
        subst hr
        rfl
      exact (key _ (Core.stack_some p q _) hpq).trans (companionCell_stack o o')
  unitCore a a' φ := some (C.id₂.toFunctor.mapIso φ.1)
  isOver_unitCore φ := ⟨rfl, isOver_idMap φ.1.hom⟩
  cell_unitCore := companionCell_idMap

end StatementNotions.HomBicategory
