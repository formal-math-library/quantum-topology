import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListBlockComp
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpBlock

/-!
# Values at short blocks

Between values at lists of discs consider the maps which identify each disc with a block of at most
two discs in the canonical way. Composites of these are of the same kind, and the blocks determine
the map. So laws between such composites are equations between blocks.

## Main definitions

* `Canon.IsShortProduct`: the canonical identification of a product of at most two factors.
* `Canon.ListedMove.IsShortBlockMap`: the maps of values given by short blocks.

## Main results

* `Canon.ListedMove.IsShortBlockMap.comp`: composites.
* `Canon.ListedMove.IsShortBlockMap.unique`: the blocks determine the map.
* `Canon.ListedMove.isShortBlockMap_eqToHom`: renumbering.
* `Canon.ListedMove.isShortBlockMap_blockValueIso`: values at lists of short blocks.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w}

/-- The canonical identification of a product of no, one or two factors. -/
def IsShortProduct (X : α → C) (l : List α) {y : C} (m : tensorList X l ⟶ y) : Prop :=
  (∃ (hl : l = []) (hy : 𝟙_ C = y), m = eqToHom (congrArg (tensorList X) hl) ≫ eqToHom hy) ∨
    (∃ (i : α) (hl : l = [i]) (hy : X i = y),
      m = eqToHom (congrArg (tensorList X) hl) ≫ (ρ_ (X i)).hom ≫ eqToHom hy) ∨
    ∃ (i j : α) (hl : l = [i, j]) (hy : X i ⊗ X j = y),
      m = eqToHom (congrArg (tensorList X) hl) ≫ X i ◁ (ρ_ (X j)).hom ≫ eqToHom hy

namespace IsShortProduct

variable {X : α → C} {l : List α} {y : C}

theorem empty : IsShortProduct X [] (𝟙 (𝟙_ C)) :=
  .inl ⟨rfl, rfl, (Category.comp_id _).symm⟩

theorem single (i : α) : IsShortProduct X [i] (ρ_ (X i)).hom :=
  .inr (.inl ⟨i, rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩)

theorem pair (i j : α) : IsShortProduct X [i, j] (X i ◁ (ρ_ (X j)).hom) :=
  .inr (.inr ⟨i, j, rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩)

theorem unique {m m' : tensorList X l ⟶ y} (h : IsShortProduct X l m)
    (h' : IsShortProduct X l m') : m = m' := by
  rcases h with ⟨rfl, _, rfl⟩ | ⟨i, rfl, _, rfl⟩ | ⟨i, j, rfl, _, rfl⟩ <;>
    rcases h' with ⟨hl, _, rfl⟩ | ⟨i', hl, _, rfl⟩ | ⟨i', j', hl, _, rfl⟩ <;>
    simp only [reduceCtorEq, List.cons.injEq, and_true, and_false] at hl
  · rfl
  · subst hl; rfl
  · obtain ⟨rfl, rfl⟩ := hl; rfl

theorem congr_eqToHom {l' : List α} {y' : C} {m : tensorList X l' ⟶ y'}
    (h : IsShortProduct X l' m) (hl : l = l') (hy : y' = y) :
    IsShortProduct X l (eqToHom (congrArg (tensorList X) hl) ≫ m ≫ eqToHom hy) := by
  subst hl hy
  simpa using h

end IsShortProduct

section Composite

variable {β : Type*} {X : α → C} {B : β → List α} {Z : β → C}
  (e : ∀ b, tensorList X (B b) ≅ Z b)

/-- Identifications of blocks, then of a short block of these, make a short one when a block of two
consists of blocks of one. -/
theorem isShortProduct_comp (he : ∀ b, IsShortProduct X (B b) (e b).hom) {l : List β} {y : C}
    {m : tensorList Z l ⟶ y} (hm : IsShortProduct Z l m)
    (hlen : l.length ≤ 1 ∨ ∀ c ∈ l, (B c).length = 1) :
    IsShortProduct X (l.flatMap B) ((tensorListBlockIso X B e l).hom ≫ m) := by
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨c, rfl, rfl, rfl⟩ | ⟨c, d, rfl, rfl, rfl⟩
  · have key {I : C} : (𝟙 I ≫ 𝟙 I) ≫ 𝟙 I ≫ 𝟙 I = 𝟙 I := by simp
    exact (key (I := 𝟙_ C)).symm ▸ IsShortProduct.empty
  · have hc : [c].flatMap B = B c := by simp
    have key : ∀ (P : List α) {z : C} (u : tensorList X P ⟶ z),
        ((tensorListAppendIso X P []).hom ≫ (u ⊗ₘ (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)))) ≫
            𝟙 _ ≫ (ρ_ z).hom ≫ 𝟙 z =
          eqToHom (congrArg (tensorList X) (List.append_nil P)) ≫ u ≫ 𝟙 z := by
      intro P z u
      simp [tensorListAppendIso_nil_right]
    have h₁ := congrArg (fun t => t ≫ 𝟙 _ ≫ (ρ_ (Z c)).hom ≫ 𝟙 (Z c))
      (tensorListBlockIso_cons X B e c [])
    exact (congrArg (IsShortProduct X _) (h₁.trans (key (B c) (e c).hom))).mpr
      ((he c).congr_eqToHom hc rfl)
  · have hp := hlen.resolve_left (by simp)
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.1 (hp c List.mem_cons_self)
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.1 (hp d (List.mem_cons_of_mem _ List.mem_cons_self))
    have key : ∀ {P Q : List α} (hP : P = [i]) (hQ : Q = [j]) {z z' : C} {u : tensorList X P ⟶ z}
        {v : tensorList X Q ⟶ z'}, IsShortProduct X P u → IsShortProduct X Q v →
        IsShortProduct X (P ++ (Q ++ []))
          (((tensorListAppendIso X P (Q ++ [])).hom ≫
              (u ⊗ₘ ((tensorListAppendIso X Q []).hom ≫ (v ⊗ₘ (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)))))) ≫
            𝟙 _ ≫ z ◁ (ρ_ z').hom ≫ 𝟙 _) := by
      intro P Q hP hQ z z' u v hu hv
      subst hP hQ
      obtain ⟨hl, -, -⟩ | ⟨i', hl, rfl, rfl⟩ | ⟨i', j', hl, -, -⟩ := hu <;>
        simp only [reduceCtorEq, List.cons.injEq, and_true, and_false] at hl
      obtain ⟨hl', -, -⟩ | ⟨j', hl', rfl, rfl⟩ | ⟨j', k', hl', -, -⟩ := hv <;>
        simp only [reduceCtorEq, List.cons.injEq, and_true, and_false] at hl'
      subst hl hl'
      have key' {x x' : C} : (((x ◁ (λ_ (x' ⊗ 𝟙_ C)).inv ≫ (α_ x (𝟙_ C) (x' ⊗ 𝟙_ C)).inv)) ≫
          ((𝟙 _ ≫ (ρ_ x).hom ≫ 𝟙 x) ⊗ₘ ((x' ◁ (λ_ (𝟙_ C)).inv ≫
            (α_ x' (𝟙_ C) (𝟙_ C)).inv) ≫ ((𝟙 _ ≫ (ρ_ x').hom ≫ 𝟙 x') ⊗ₘ
              (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)))))) ≫ 𝟙 _ ≫ x ◁ (ρ_ x').hom ≫ 𝟙 _ =
          x ◁ (ρ_ x').hom := by
        simp only [tensorHom_def]
        monoidal
      exact (congrArg (IsShortProduct X [i, j]) key').mpr (.pair i j)
    have := key hi hj (he c) (he d)
    have h₁ := tensorListBlockIso_cons X B e c [d]
    rw [tensorListBlockIso_cons X B e d []] at h₁
    exact cast (congrArg (fun t => IsShortProduct X _ (t ≫ _)) h₁.symm) this

end Composite

namespace DiscTuple

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {r : ℕ}

/-- The split first disc is a short block. -/
theorem isShortProduct_mergeBlockIso (b : Fin (r + 1)) (X : Fin (r + 2) → A) :
    IsShortProduct X (mergeBlocks r b) ((mergeBlockIso A b).hom.app X) := by
  induction b using Fin.cases with
  | zero => exact .pair 0 1
  | succ i => exact .single i.succ.succ

/-- The first disc left out is an empty block. -/
theorem isShortProduct_addUnitBlockIso (b : Fin (r + 1)) (X : Fin r → A) :
    IsShortProduct X (addUnitBlocks r b) ((addUnitBlockIso A b).hom.app X) := by
  induction b using Fin.cases with
  | zero => exact .empty
  | succ i => exact .single i

end DiscTuple

namespace ListedMove

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (a : Mon A) {r r' r'' : ℕ}

/-- A map of values which identifies every disc with a short block of discs canonically. -/
def IsShortBlockMap {L' : List (Fin r')} {L : List (Fin r)} (X : Fin r' → A) (Y : Fin r → A)
    (B : Fin r → List (Fin r')) (m : (value a L').obj X ⟶ (value a L).obj Y) : Prop :=
  ∃ (e : ∀ b, tensorList X (B b) ≅ Y b) (h : L' = L.flatMap B),
    (∀ b, IsShortProduct X (B b) (e b).hom) ∧ m = (freeModule a).map
      (eqToHom (congrArg (tensorList X) h) ≫ (tensorListBlockIso X B e L).hom)

variable {a}

/-- Renumbering is a map of short blocks. -/
theorem isShortBlockMap_eqToHom {L' : List (Fin r')} {L : List (Fin r)} {X : Fin r' → A}
    {Y : Fin r → A} {B : Fin r → List (Fin r')} (s : Fin r → Fin r') (hB : ∀ b, B b = [s b])
    (hL : L' = L.map s) (hX : ∀ b, X (s b) = Y b)
    (h : (value a L').obj X = (value a L).obj Y) :
    IsShortBlockMap a X Y B (eqToHom h) := by
  obtain rfl : B = fun b => [s b] := funext hB
  obtain rfl : Y = fun b => X (s b) := funext fun b => (hX b).symm
  have hL' : L' = L.flatMap fun b => [s b] := hL.trans List.map_eq_flatMap
  refine ⟨fun b => ρ_ (X (s b)), hL', fun b => .single _, ?_⟩
  suffices ∀ L : List (Fin r), ∃ h' : tensorList X (L.flatMap fun b => [s b]) =
      tensorList (fun b => X (s b)) L,
      (tensorListBlockIso X (fun b => [s b]) (fun b => ρ_ (X (s b))) L).hom = eqToHom h' by
    obtain ⟨h', e⟩ := this L
    rw [e, eqToHom_trans, eqToHom_map]
    rfl
  intro L
  induction L with
  | nil => exact ⟨rfl, Category.comp_id _⟩
  | cons b L ih =>
    obtain ⟨h', e⟩ := ih
    refine ⟨congrArg (X (s b) ⊗ ·) h', ?_⟩
    refine (tensorListBlockIso_cons X (fun b => [s b]) (fun b => ρ_ (X (s b))) b L).trans ?_
    rw [e]
    have key : ∀ {x R R' : A} (h : R = R'),
        (x ◁ (λ_ R).inv ≫ (α_ x (𝟙_ A) R).inv) ≫ ((ρ_ x).hom ⊗ₘ eqToHom h) =
          eqToHom (congrArg (x ⊗ ·) h) := by
      intro x R R' h
      subst h
      simp [tensorHom_def]
    exact key h'

/-- The value at a list of short blocks is a map of short blocks. -/
theorem isShortBlockMap_blockValueIso {B : Fin r → List (Fin r')}
    {G : (Fin r' → A) ⥤ (Fin r → A)}
    (e : ∀ b, tensorListFunctor A (B b) ≅ G ⋙ Pi.eval (fun _ => A) b)
    (he : ∀ b X, IsShortProduct X (B b) ((e b).hom.app X)) {L : List (Fin r)}
    {L' : List (Fin r')} (h : L' = L.flatMap B) (X : Fin r' → A) :
    IsShortBlockMap a X (G.obj X) B ((blockValueIso a e h).hom.app X) :=
  ⟨fun b => (e b).app X, h, fun b => he b X, blockValueIso_app e h X⟩

namespace IsShortBlockMap

variable {L' : List (Fin r')} {L : List (Fin r)} {X : Fin r' → A} {Y : Fin r → A}

/-- The blocks determine the map. -/
theorem unique {B B' : Fin r → List (Fin r')} {m m' : (value a L').obj X ⟶ (value a L).obj Y}
    (h : IsShortBlockMap a X Y B m) (h' : IsShortBlockMap a X Y B' m') (hB : ∀ b, B b = B' b) :
    m = m' := by
  obtain rfl := funext hB
  obtain ⟨e, hL, he, rfl⟩ := h
  obtain ⟨e', _, he', rfl⟩ := h'
  obtain rfl : e = e' := funext fun b => Iso.ext ((he b).unique (he' b))
  rfl

/-- Composites of maps of short blocks. -/
theorem comp {L'' : List (Fin r'')} {X' : Fin r'' → A} {B : Fin r → List (Fin r')}
    {B' : Fin r' → List (Fin r'')} {m' : (value a L'').obj X' ⟶ (value a L').obj X}
    {m : (value a L').obj X ⟶ (value a L).obj Y} (h' : IsShortBlockMap a X' X B' m')
    (h : IsShortBlockMap a X Y B m)
    (hlen : ∀ b, (B b).length ≤ 1 ∨ ∀ c ∈ B b, (B' c).length = 1) :
    IsShortBlockMap a X' Y (fun b => (B b).flatMap B') (m' ≫ m) := by
  obtain ⟨e, hL, he, rfl⟩ := h
  obtain ⟨e', hL', he', rfl⟩ := h'
  subst hL
  refine ⟨fun b => tensorListBlockIso X' B' e' (B b) ≪≫ e b, hL'.trans List.flatMap_assoc,
    fun b => isShortProduct_comp e' he' (he b) (hlen b), ?_⟩
  refine ((freeModule a).map_comp _ _).symm.trans (congrArg (freeModule a).map ?_)
  rw [eqToHom_refl, Category.id_comp, Category.assoc, tensorListBlockIso_comp, eqToHom_trans_assoc]

end IsShortBlockMap

end ListedMove

end Canon

end
