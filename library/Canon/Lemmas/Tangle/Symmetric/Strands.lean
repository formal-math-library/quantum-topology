/-
Normal forms of crossings, cups and caps in a symmetric monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Strands in a symmetric monoidal category

Two objects of a symmetric monoidal category that are dual to each other, with an involutive full
turn, are read as strands of two directions. Every morphism from the unit made of crossings, cups
and caps is a product of arcs and circles, and it is determined by the pairs of ends that the arcs
join, by the turns of the arcs modulo two, and by the numbers of circles with and without a turn.

## Main definitions

* `SymmetricStrands.Strands`: strands of two directions.
* `SymmetricStrands.Step`: one crossing, cup or cap beside other strands.
* `SymmetricStrands.Code`: normal forms, with the value `SymmetricStrands.Strands.val`.

## Main results

* `SymmetricStrands.Strands.IsCoded.ev`: normal forms are closed under crossings, cups and caps.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SymmetricStrands

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- A morphism from the unit to a product of two factors, put in front. -/
def front {X Y : D} (c : 𝟙_ D ⟶ X ⊗ Y) (U : D) : U ⟶ X ⊗ (Y ⊗ U) :=
  (λ_ U).inv ≫ c ▷ U ≫ (α_ X Y U).hom

/-- A morphism from a product of two factors to the unit, applied to the first factors. -/
def close {X Y : D} (c : X ⊗ Y ⟶ 𝟙_ D) (U : D) : X ⊗ (Y ⊗ U) ⟶ U :=
  (α_ X Y U).inv ≫ c ▷ U ≫ (λ_ U).hom

@[reassoc]
theorem front_natural {X Y : D} (c : 𝟙_ D ⟶ X ⊗ Y) {U U' : D} (f : U ⟶ U') :
    f ≫ front c U' = front c U ≫ X ◁ Y ◁ f := by
  simp only [front, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ D ◁ f ≫ c ▷ U') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

@[reassoc]
theorem close_natural {X Y : D} (c : X ⊗ Y ⟶ 𝟙_ D) {U U' : D} (f : U ⟶ U') :
    close c U ≫ f = X ◁ Y ◁ f ≫ close c U' := by
  simp only [close, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (c ▷ U ≫ 𝟙_ D ◁ f) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem Strands.comp_front_close {X Y U : D} (c : 𝟙_ D ⟶ X ⊗ Y) (d : X ⊗ Y ⟶ 𝟙_ D) (f : 𝟙_ D ⟶ U) :
    f ≫ front c U ≫ close d U = (c ≫ d) ≫ f := by
  simp only [front, close, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ D ◁ f ≫ (c ≫ d) ▷ U) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

section Exchange

variable [BraidedCategory D]

/-- The first two factors of a product are exchanged. -/
def exch (X Y U : D) : X ⊗ (Y ⊗ U) ⟶ Y ⊗ (X ⊗ U) :=
  (α_ X Y U).inv ≫ (β_ X Y).hom ▷ U ≫ (α_ Y X U).hom

@[reassoc]
theorem whiskerLeft_exch (X Y : D) {U U' : D} (h : U ⟶ U') :
    X ◁ Y ◁ h ≫ exch X Y U' = exch X Y U ≫ Y ◁ X ◁ h := by
  simp only [exch, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ ((X ⊗ Y) ◁ h ≫ (β_ X Y).hom ▷ U') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

@[reassoc]
theorem exch_yang_baxter (X Y Z U : D) :
    exch X Y (Z ⊗ U) ≫ Y ◁ exch X Z U ≫ exch Y Z (X ⊗ U) =
      X ◁ exch Y Z U ≫ exch X Z (Y ⊗ U) ≫ Z ◁ exch X Y U := by
  simp only [exch, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ ((α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom) ▷ U ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [BraidedCategory.yang_baxter]; monoidal

/-- A strand passes a cup from the left to the right. -/
@[reassoc]
theorem front_exch {X Y : D} (c : 𝟙_ D ⟶ X ⊗ Y) (Z U : D) :
    Z ◁ front c U ≫ exch Z X (Y ⊗ U) ≫ X ◁ exch Z Y U = front c (Z ⊗ U) := by
  simp only [front, exch, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (Z ◁ c ≫ ((α_ Z X Y).inv ≫ (β_ Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫
      X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv)) ▷ U ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_naturality_right]
      simp only [braiding_tensorUnit_right, Category.assoc]
      monoidal

/-- A strand passes a cap from the left to the right. -/
@[reassoc]
theorem exch_close {X Y : D} (c : X ⊗ Y ⟶ 𝟙_ D) (Z U : D) :
    exch Z X (Y ⊗ U) ≫ X ◁ exch Z Y U ≫ close c (Z ⊗ U) = Z ◁ close c U := by
  simp only [close, exch, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (((α_ Z X Y).inv ≫ (β_ Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫
      X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv) ≫ c ▷ Z) ▷ U ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← BraidedCategory.braiding_tensor_right_hom, ← BraidedCategory.braiding_naturality_right]
      simp only [braiding_tensorUnit_right]
      monoidal

end Exchange

@[reassoc (attr := simp)]
theorem exch_exch [SymmetricCategory D] (X Y U : D) : exch X Y U ≫ exch Y X U = 𝟙 _ := by
  simp [exch, ← comp_whiskerRight_assoc]

/-- Strands of two directions in a symmetric monoidal category: two objects that are dual to each
other on both sides, with an involutive full turn, such that a cup or a cap with exchanged legs is
the other one with a turn. -/
structure Strands (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] where
  /-- The strands. -/
  X : Bool → D
  /-- The cups. -/
  cup {s t : Bool} (h : s ≠ t) : 𝟙_ D ⟶ X s ⊗ X t
  /-- The caps. -/
  cap {s t : Bool} (h : s ≠ t) : X s ⊗ X t ⟶ 𝟙_ D
  /-- The full turns. -/
  turn (s : Bool) : X s ⟶ X s
  zig {s t : Bool} (h : s ≠ t) : (λ_ (X s)).inv ≫ cup h ▷ X s ≫ (α_ _ _ _).hom ≫
    X s ◁ cap h.symm ≫ (ρ_ _).hom = 𝟙 (X s)
  zag {s t : Bool} (h : s ≠ t) : (ρ_ (X t)).inv ≫ X t ◁ cup h ≫ (α_ _ _ _).inv ≫
    cap h.symm ▷ X t ≫ (λ_ _).hom = 𝟙 (X t)
  turn_turn (s : Bool) : turn s ≫ turn s = 𝟙 _
  cup_braiding {s t : Bool} (h : s ≠ t) : cup h ≫ (β_ (X s) (X t)).hom = cup h.symm ≫ turn t ▷ X s
  braiding_cap {s t : Bool} (h : s ≠ t) : (β_ (X s) (X t)).hom ≫ cap h.symm = turn s ▷ X t ≫ cap h
  cup_turn {s t : Bool} (h : s ≠ t) : cup h ≫ X s ◁ turn t = cup h ≫ turn s ▷ X t
  turn_cap {s t : Bool} (h : s ≠ t) : X s ◁ turn t ≫ cap h = turn s ▷ X t ≫ cap h

/-- The ways to put the letter `t` into the word `w`, with the word that comes out. -/
inductive Ins (t : Bool) : List Bool → List Bool → Type
  | here (w : List Bool) : Ins t w (t :: w)
  | there (a : Bool) {w u : List Bool} (i : Ins t w u) : Ins t (a :: w) (a :: u)

theorem Ins.length_eq {t : Bool} {w u : List Bool} (i : Ins t w u) : u.length = w.length + 1 := by
  induction i with
  | here w => rfl
  | there a i ih => exact congrArg (· + 1) ih

/-- One crossing, cup or cap beside other strands. -/
inductive Step : List Bool → List Bool → Type
  | cross (s t : Bool) (u : List Bool) : Step (s :: t :: u) (t :: s :: u)
  | cup {s t : Bool} (h : s ≠ t) (u : List Bool) : Step u (s :: t :: u)
  | cap {s t : Bool} (h : s ≠ t) (u : List Bool) : Step (s :: t :: u) u
  | there (a : Bool) {u u' : List Bool} (g : Step u u') : Step (a :: u) (a :: u')

/-- Codes for arcs that join the letters of a word in pairs, each with a number of turns modulo
two, and for numbers of circles of two kinds. -/
inductive Code : List Bool → Type
  | loops (m n : ℕ) : Code []
  | arc {s t : Bool} (h : s ≠ t) (e : Bool) {w u : List Bool} (i : Ins t w u) (c : Code w) :
      Code (s :: u)

namespace Strands

variable [SymmetricCategory D] (P : Strands D)

/-- The product of the letters of a word. -/
@[reducible]
def obj : List Bool → D
  | [] => 𝟙_ D
  | s :: u => P.X s ⊗ obj u

/-- A letter moves from the front to its place. -/
def ins {t : Bool} : {w u : List Bool} → Ins t w u → (P.X t ⊗ P.obj w ⟶ P.obj u)
  | _, _, .here _ => 𝟙 _
  | _, _, .there a i => exch (P.X t) (P.X a) _ ≫ P.X a ◁ ins i

/-- A letter moves from its place to the front. -/
def out {t : Bool} : {w u : List Bool} → Ins t w u → (P.obj u ⟶ P.X t ⊗ P.obj w)
  | _, _, .here _ => 𝟙 _
  | _, _, .there a i => P.X a ◁ out i ≫ exch (P.X a) (P.X t) _

/-- The morphism of a crossing, a cup or a cap. -/
def ev : {u u' : List Bool} → Step u u' → (P.obj u ⟶ P.obj u')
  | _, _, .cross s t u => exch (P.X s) (P.X t) (P.obj u)
  | _, _, .cup h u => front (P.cup h) (P.obj u)
  | _, _, .cap h u => close (P.cap h) (P.obj u)
  | _, _, .there a g => P.X a ◁ ev g

/-- The turns of a strand. -/
def turns (s : Bool) (e : Bool) : P.X s ⟶ P.X s :=
  bif e then P.turn s else 𝟙 _

/-! ### Places of letters -/

/-- Two letters may be put into a word in either order. -/
theorem exists_ins_comm {r t : Bool} {w₂ w₁ u : List Bool} (i₀ : Ins r w₂ w₁) (i₁ : Ins t w₁ u) :
    ∃ (z : List Bool) (j₁ : Ins t w₂ z) (j₂ : Ins r z u),
      P.X t ◁ P.ins i₀ ≫ P.ins i₁ =
        exch (P.X t) (P.X r) _ ≫ P.X r ◁ P.ins j₁ ≫ P.ins j₂ := by
  induction i₁ generalizing w₂ with
  | here w =>
    refine ⟨_, .here w₂, .there t i₀, ?_⟩
    rw [ins, ins, ins, whiskerLeft_id, Category.id_comp, ← Category.assoc, exch_exch,
      Category.id_comp]
    exact Category.comp_id _
  | there a i₁ ih =>
    cases i₀ with
    | here w =>
      refine ⟨_, i₁, .here _, ?_⟩
      rw [ins, ins, ins, whiskerLeft_id, Category.id_comp, Category.comp_id]
    | there a i₀ =>
      obtain ⟨z, j₁, j₂, h⟩ := ih i₀
      refine ⟨_, .there a j₁, .there a j₂, ?_⟩
      simp only [ins, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [whiskerLeft_exch_assoc, ← whiskerLeft_comp, h, whiskerLeft_exch_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp]
      rw [← exch_yang_baxter_assoc]

theorem exch_close_self {X Y : D} (c : Y ⊗ X ⟶ 𝟙_ D) (U : D) :
    exch X Y U ≫ close c U = close ((β_ X Y).hom ≫ c) U := by
  simp [exch, close]

@[simp]
theorem turns_false (s : Bool) : P.turns s false = 𝟙 _ := rfl

@[simp]
theorem cups_false {s t : Bool} (h : s ≠ t) : P.cup h ≫ P.turns s false ▷ P.X t = P.cup h := by
  simp

/-- A step above a letter that moves to its place is a step below it, or it only changes the place,
or it closes the letter with another one. -/
theorem ins_ev {t : Bool} {w u u' : List Bool} (i : Ins t w u) (g : Step u u') :
    (∃ (w' : List Bool) (g' : Step w w') (i' : Ins t w' u'),
      P.ins i ≫ P.ev g = P.X t ◁ P.ev g' ≫ P.ins i') ∨
    (∃ i' : Ins t w u', P.ins i ≫ P.ev g = P.ins i') ∨
    ∃ (b : Bool) (h : t ≠ b) (e : Bool) (j : Ins b u' w), P.ins i ≫ P.ev g =
      P.X t ◁ P.out j ≫ close (P.turns t e ▷ P.X b ≫ P.cap h) (P.obj u') := by
  induction i generalizing u' with
  | here w =>
    cases g with
    | cross _ b w => exact .inr (.inl ⟨.there b (.here w), by simp [ins, ev]⟩)
    | cup h u =>
      refine .inl ⟨_, .cup h w, .there _ (.there _ (.here w)), ?_⟩
      simp only [ins, ev, Category.id_comp, whiskerLeft_id, Category.comp_id]
      exact (front_exch (P.cup h) _ _).symm
    | cap h w => exact .inr (.inr ⟨_, h, false, .here _, by simp [ins, ev, out, turns]⟩)
    | there _ g => exact .inl ⟨_, g, .here _, by simp [ins, ev]⟩
  | @there a w u i ih =>
    cases g with
    | cross _ b u =>
      cases i with
      | here w => exact .inr (.inl ⟨.here _, by simp [ins, ev]⟩)
      | there b i =>
        refine .inl ⟨_, .cross a b _, .there b (.there a i), ?_⟩
        simp only [ins, ev, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← exch_yang_baxter_assoc, whiskerLeft_exch]
    | cup h u =>
      refine .inl ⟨_, .cup h _, .there _ (.there _ (.there a i)), ?_⟩
      simp only [ins, ev, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [front_exch_assoc, front_natural, front_natural_assoc]
    | @cap _ b h u =>
      cases i with
      | here w =>
        refine .inr (.inr ⟨_, h.symm, true, .here _, ?_⟩)
        simp only [ins, ev, out, whiskerLeft_id, Category.comp_id, Category.id_comp, turns,
          cond_true]
        rw [exch_close_self, P.braiding_cap h.symm]
      | there b i =>
        refine .inl ⟨_, .cap h _, i, ?_⟩
        simp only [ins, ev, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← close_natural, exch_close_assoc]
    | there _ g =>
      obtain ⟨w', g', i', h⟩ | ⟨i', h⟩ | ⟨b, h, e, j, hj⟩ := ih g
      · refine .inl ⟨_, .there a g', .there a i', ?_⟩
        simp only [ins, ev, Category.assoc]
        rw [← whiskerLeft_comp, h, whiskerLeft_exch_assoc, MonoidalCategory.whiskerLeft_comp]
      · exact .inr
          (.inl ⟨.there a i', by simp only [ins, ev, Category.assoc, ← whiskerLeft_comp, h]⟩)
      · refine .inr (.inr ⟨b, h, e, .there a j, ?_⟩)
        simp only [ins, ev, out, Category.assoc]
        rw [← whiskerLeft_comp, hj, MonoidalCategory.whiskerLeft_comp, ← whiskerLeft_exch_assoc,
          ← exch_close, exch_exch_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A cup in front of a strand comes from the right of it. -/
@[reassoc]
theorem front_exch' {X Y : D} (c : 𝟙_ D ⟶ X ⊗ Y) (Z U : D) :
    front c (Z ⊗ U) ≫ X ◁ exch Y Z U = Z ◁ front c U ≫ exch Z X (Y ⊗ U) := by
  rw [← front_exch]
  simp [← MonoidalCategory.whiskerLeft_comp]

/-- A cap in front of a strand goes to the right of it. -/
@[reassoc]
theorem exch_close' {X Y : D} (c : X ⊗ Y ⟶ 𝟙_ D) (Z U : D) :
    X ◁ exch Z Y U ≫ close c (Z ⊗ U) = exch X Z (Y ⊗ U) ≫ Z ◁ close c U := by
  rw [← exch_close, exch_exch_assoc]

/-- A cup in front of two strands comes from the right of them. -/
@[reassoc]
theorem front_exch_exch {X Y : D} (c : 𝟙_ D ⟶ X ⊗ Y) (Z Z' U : D) :
    front c (Z ⊗ (Z' ⊗ U)) ≫ X ◁ exch Y Z (Z' ⊗ U) ≫ exch X Z (Y ⊗ (Z' ⊗ U)) ≫
      Z ◁ X ◁ exch Y Z' U = Z ◁ Z' ◁ front c U ≫ Z ◁ exch Z' X (Y ⊗ U) := by
  rw [front_exch'_assoc, exch_exch_assoc, ← MonoidalCategory.whiskerLeft_comp, front_exch',
    MonoidalCategory.whiskerLeft_comp]

/-! ### Values of codes -/

@[reassoc]
theorem front_exch_self {X Y : D} (c : 𝟙_ D ⟶ X ⊗ Y) (U : D) :
    front c U ≫ exch X Y U = front (c ≫ (β_ X Y).hom) U := by
  simp [exch, front]

@[reassoc (attr := simp)]
theorem turns_turns (s e e' : Bool) : P.turns s e ≫ P.turns s e' = P.turns s (xor e e') := by
  cases e <;> cases e' <;> simp [turns, P.turn_turn]

/-- A cup with turns. -/
def cups {s t : Bool} (h : s ≠ t) (e : Bool) : 𝟙_ D ⟶ P.X s ⊗ P.X t :=
  P.cup h ≫ P.turns s e ▷ P.X t

theorem cups_turns {s t : Bool} (h : s ≠ t) (e e' : Bool) :
    P.cups h e ≫ P.turns s e' ▷ P.X t = P.cups h (xor e e') := by
  simp [cups, ← comp_whiskerRight]

theorem cups_turns' {s t : Bool} (h : s ≠ t) (e e' : Bool) :
    P.cups h e ≫ P.X s ◁ P.turns t e' = P.cups h (xor e e') := by
  have h1 : P.cup h ≫ P.X s ◁ P.turns t e' = P.cup h ≫ P.turns s e' ▷ P.X t := by
    cases e'
    · simp [turns]
    · exact P.cup_turn h
  rw [cups, Category.assoc, ← whisker_exchange, reassoc_of% h1, ← comp_whiskerRight, turns_turns,
    Bool.xor_comm, cups]

theorem cups_braiding {s t : Bool} (h : s ≠ t) (e : Bool) :
    P.cups h e ≫ (β_ (P.X s) (P.X t)).hom = P.cups h.symm (!e) := by
  rw [cups, Category.assoc, BraidedCategory.braiding_naturality_left, reassoc_of% P.cup_braiding h,
    ← Bool.true_xor e]
  exact (Category.assoc _ _ _).symm.trans (P.cups_turns' h.symm true e)

/-- The zigzag of a strand beside others. -/
theorem front_close {s t : Bool} (h : s ≠ t) (U : D) :
    front (P.cup h) (P.X s ⊗ U) ≫ P.X s ◁ close (P.cap h.symm) U = 𝟙 _ := by
  simp only [front, close, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ ((λ_ (P.X s)).inv ≫ P.cup h ▷ P.X s ≫ (α_ _ _ _).hom ≫
      P.X s ◁ P.cap h.symm ≫ (ρ_ _).hom) ▷ U ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [P.zig h]; monoidal

/-- The zigzag of a strand with turns. -/
theorem front_cups_close {s t : Bool} (h : s ≠ t) (e e' : Bool) (U : D) :
    front (P.cups h e) (P.X s ⊗ U) ≫
      P.X s ◁ close (P.turns t e' ▷ P.X s ≫ P.cap h.symm) U = P.turns s (xor e e') ▷ U := by
  have h1 : front (P.cups h e) (P.X s ⊗ U) ≫ P.X s ◁ P.turns t e' ▷ (P.X s ⊗ U) =
      front (P.cups h (xor e e')) (P.X s ⊗ U) := by
    rw [← cups_turns']
    simp only [front, comp_whiskerRight, Category.assoc]
    monoidal
  have h2 : front (P.cups h (xor e e')) (P.X s ⊗ U) =
      front (P.cup h) (P.X s ⊗ U) ≫ P.turns s (xor e e') ▷ _ := by
    simp only [front, cups, comp_whiskerRight, Category.assoc]
    monoidal
  have h3 : close (P.turns t e' ▷ P.X s ≫ P.cap h.symm) U =
      P.turns t e' ▷ (P.X s ⊗ U) ≫ close (P.cap h.symm) U := by
    simp only [close, comp_whiskerRight, Category.assoc]
    monoidal
  rw [h3, MonoidalCategory.whiskerLeft_comp, reassoc_of% h1, h2, Category.assoc, ← whisker_exchange,
    ← Category.assoc, front_close, Category.id_comp]

/-- A circle with turns. -/
def circle (e : Bool) : 𝟙_ D ⟶ 𝟙_ D :=
  P.cups Bool.false_ne_true e ≫ P.cap Bool.false_ne_true

/-- Several circles, without and with a turn. -/
def circles (m n : ℕ) : 𝟙_ D ⟶ 𝟙_ D :=
  (fun f => P.circle false ≫ f)^[m] ((fun f => P.circle true ≫ f)^[n] (𝟙 _))

omit [SymmetricCategory D] in
theorem unit_comp_comm (a b : 𝟙_ D ⟶ 𝟙_ D) : a ≫ b = b ≫ a := by
  have h := whisker_exchange a b
  simp only [id_whiskerLeft, whiskerRight_id, unitors_equal, unitors_inv_equal] at h
  simpa using h.symm

theorem circles_succ (m n : ℕ) : P.circles (m + 1) n = P.circle false ≫ P.circles m n :=
  Function.iterate_succ_apply' _ _ _

theorem circles_succ' (m n : ℕ) : P.circles m (n + 1) = P.circle true ≫ P.circles m n := by
  induction m with
  | zero => exact Function.iterate_succ_apply' _ _ _
  | succ m ih =>
    rw [circles_succ, circles_succ, ih, ← Category.assoc, ← Category.assoc,
      unit_comp_comm (P.circle false)]

theorem exists_circle_comp (e : Bool) (m n : ℕ) :
    ∃ m' n', P.circle e ≫ P.circles m n = P.circles m' n' := by
  cases e with
  | false => exact ⟨m + 1, n, (P.circles_succ m n).symm⟩
  | true => exact ⟨m, n + 1, (P.circles_succ' m n).symm⟩

theorem cups_cap_symm {s t : Bool} (h : s ≠ t) (e : Bool) :
    P.cups h.symm e ≫ P.cap h.symm = P.cups h e ≫ P.cap h := by
  have h1 := P.cups_braiding h (!e)
  rw [Bool.not_not] at h1
  rw [← h1, Category.assoc, P.braiding_cap h, ← Category.assoc]
  congr 1
  exact (P.cups_turns h (!e) true).trans (by simp)

theorem cups_cap {s t : Bool} (h : s ≠ t) (e : Bool) : P.cups h e ≫ P.cap h = P.circle e := by
  cases s <;> cases t
  · exact absurd rfl h
  · rfl
  · exact (P.cups_cap_symm h.symm e).trans rfl
  · exact absurd rfl h

/-- The morphism of a code. -/
def val : {u : List Bool} → Code u → (𝟙_ D ⟶ P.obj u)
  | _, .loops m n => P.circles m n
  | _, .arc (s := s) h e i c => val c ≫ front (P.cups h e) _ ≫ P.X s ◁ P.ins i

/-- The morphisms with a code. -/
def IsCoded {u : List Bool} (f : 𝟙_ D ⟶ P.obj u) : Prop :=
  ∃ c : Code u, f = P.val c

/-- The composites of crossings. -/
inductive IsShuffle : {u u' : List Bool} → (P.obj u ⟶ P.obj u') → Prop
  | refl (u : List Bool) : IsShuffle (𝟙 (P.obj u))
  | step {u u' u'' : List Bool} (g : Step u u') (hg : u.length = u'.length)
      {f : P.obj u' ⟶ P.obj u''} (hf : IsShuffle f) : IsShuffle (P.ev g ≫ f)

variable {P}

theorem IsShuffle.trans {u u' u'' : List Bool} {f : P.obj u ⟶ P.obj u'} {g : P.obj u' ⟶ P.obj u''}
    (hf : P.IsShuffle f) (hg : P.IsShuffle g) : P.IsShuffle (f ≫ g) := by
  induction hf with
  | refl u => rwa [Category.id_comp]
  | step g' h _ ih => rw [Category.assoc]; exact .step g' h (ih hg)

theorem IsShuffle.whiskerLeft (a : Bool) {u u' : List Bool} {f : P.obj u ⟶ P.obj u'}
    (hf : P.IsShuffle f) : P.IsShuffle (u := a :: u) (u' := a :: u') (P.X a ◁ f) := by
  induction hf with
  | refl u => rw [whiskerLeft_id]; exact .refl (a :: u)
  | step g h _ ih =>
    rw [MonoidalCategory.whiskerLeft_comp]
    exact .step (.there a g) (congrArg (· + 1) h) ih

variable (P)

theorem isShuffle_ev_cross (s t : Bool) (u : List Bool) :
    P.IsShuffle (u := s :: t :: u) (u' := t :: s :: u) (exch (P.X s) (P.X t) (P.obj u)) := by
  have := IsShuffle.step (P := P) (.cross s t u) rfl (.refl _)
  rwa [Category.comp_id] at this

theorem isShuffle_ins {t : Bool} {w u : List Bool} (i : Ins t w u) :
    P.IsShuffle (u := t :: w) (P.ins i) := by
  induction i with
  | here w => exact .refl (t :: w)
  | there a i ih => exact (P.isShuffle_ev_cross t a _).trans (ih.whiskerLeft a)

theorem isShuffle_out {t : Bool} {w u : List Bool} (i : Ins t w u) :
    P.IsShuffle (u' := t :: w) (P.out i) := by
  induction i with
  | here w => exact .refl (t :: w)
  | there a i ih => exact (ih.whiskerLeft a).trans (P.isShuffle_ev_cross a t _)

variable {P}

theorem IsCoded.shuffle {n : ℕ} (H : ∀ {u u' : List Bool} (g : Step u u'), u.length ≤ n →
      ∀ {f : 𝟙_ D ⟶ P.obj u}, P.IsCoded f → P.IsCoded (f ≫ P.ev g))
    {u u' : List Bool} {g : P.obj u ⟶ P.obj u'} (hg : P.IsShuffle g) (hu : u.length ≤ n)
    {f : 𝟙_ D ⟶ P.obj u} (hf : P.IsCoded f) : P.IsCoded (f ≫ g) := by
  induction hg with
  | refl u => rwa [Category.comp_id]
  | step g h _ ih =>
    rw [← Category.assoc]
    exact ih (h ▸ hu) (H g hu hf)

theorem IsCoded.turns {s : Bool} {u : List Bool} {f : 𝟙_ D ⟶ P.obj (s :: u)} (hf : P.IsCoded f)
    (e : Bool) : P.IsCoded (u := s :: u) (f ≫ P.turns s e ▷ P.obj u) := by
  obtain ⟨c, rfl⟩ := hf
  cases c with
  | @arc _ t h e' w _ i c =>
    refine ⟨.arc h (xor e' e) i c, ?_⟩
    simp only [val, ← cups_turns, Category.assoc]
    rw [whisker_exchange]
    simp only [front, comp_whiskerRight, Category.assoc]
    monoidal

theorem IsCoded.circle {u : List Bool} {f : 𝟙_ D ⟶ P.obj u} (hf : P.IsCoded f) (e : Bool) :
    P.IsCoded (P.circle e ≫ f) := by
  obtain ⟨c, rfl⟩ := hf
  induction c with
  | loops m n =>
    obtain ⟨m', n', h⟩ := P.exists_circle_comp e m n
    exact ⟨.loops m' n', h⟩
  | arc h e' i c ih =>
    obtain ⟨c', hc⟩ := ih
    exact ⟨.arc h e' i c', by simp only [val, ← hc, Category.assoc]⟩

theorem IsCoded.ev_of_le {n : ℕ} : ∀ {u u' : List Bool} (g : Step u u'), u.length ≤ n →
    ∀ {f : 𝟙_ D ⟶ P.obj u}, P.IsCoded f → P.IsCoded (f ≫ P.ev g) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro u u' g hu f hf
  obtain ⟨c, rfl⟩ := hf
  cases c with
  | loops m k =>
    cases g with
    | cup h u => exact ⟨.arc h false (.here _) (.loops m k), by simp [val, ev, ins, cups]⟩
  | @arc s t h e w u i c =>
    have hw : u.length = w.length + 1 := i.length_eq
    have hlt : w.length < n := by simp only [List.length_cons] at hu; omega
    cases g with
    | cross _ b u =>
      cases i with
      | here w =>
        refine ⟨.arc h.symm (!e) (.here _) c, ?_⟩
        simp only [val, ev, ins, whiskerLeft_id, Category.comp_id, Category.assoc]
        rw [front_exch_self, cups_braiding]
      | there b i =>
        cases c with
        | @arc _ r h' e' _ _ i₀ c =>
          obtain ⟨z, j₁, j₂, hj⟩ := P.exists_ins_comm i₀ i
          refine ⟨.arc h' e' (.there s j₂) (.arc h e j₁ c), ?_⟩
          simp only [val, ev, ins, Category.assoc, MonoidalCategory.whiskerLeft_comp]
          have h1 := congrArg (fun f => P.X s ◁ P.X b ◁ f) hj
          simp only [MonoidalCategory.whiskerLeft_comp] at h1
          have h2 := congrArg (fun f => P.X s ◁ f)
            (whiskerLeft_exch (P.X t) (P.X b) (P.ins i₀))
          simp only [MonoidalCategory.whiskerLeft_comp] at h2
          rw [front_natural_assoc (P.cups h e) (P.X b ◁ P.ins i₀), reassoc_of% h2, reassoc_of% h1,
            whiskerLeft_exch, whiskerLeft_exch_assoc, whiskerLeft_exch_assoc,
            front_exch_exch_assoc, front_natural_assoc (P.cups h' e') (P.X s ◁ P.ins j₁),
            front_natural_assoc (P.cups h' e') (front (P.cups h e) _)]
          have h3 := congrArg (fun f => P.X b ◁ f) (whiskerLeft_exch (P.X r) (P.X s) (P.ins j₁))
          simp only [MonoidalCategory.whiskerLeft_comp] at h3
          rw [reassoc_of% h3]
    | cup h' u => exact ⟨.arc h' false (.here _) (.arc h e i c), by simp [val, ev, ins, cups]⟩
    | @cap _ b h' u =>
      cases i with
      | here w =>
        obtain ⟨c', hc'⟩ := IsCoded.circle (P := P) ⟨c, rfl⟩ e
        refine ⟨c', ?_⟩
        rw [← hc']
        simp only [val, ev, ins, whiskerLeft_id, Category.id_comp, Category.assoc]
        rw [comp_front_close, cups_cap]
      | @there b w u i =>
        obtain rfl : b = t := by revert h h'; cases b <;> cases s <;> cases t <;> simp
        have h1 := IsCoded.turns (P := P) ⟨c, rfl⟩ (!e)
        have h2 := IsCoded.shuffle (IH _ hlt) (P.isShuffle_ins i) le_rfl h1
        convert h2 using 1
        simp only [val, ev, ins, Category.assoc, MonoidalCategory.whiskerLeft_comp]
        rw [← close_natural, exch_close'_assoc, front_exch_self_assoc, cups_braiding]
        have h3 := P.front_cups_close h.symm (!e) false (P.obj w)
        rw [turns_false, id_whiskerRight, Category.id_comp, Bool.xor_false] at h3
        rw [reassoc_of% h3]
    | there _ g =>
      obtain ⟨w', g', i', hg⟩ | ⟨i', hg⟩ | ⟨b, h', e', j, hj⟩ := P.ins_ev i g
      · obtain ⟨c', hc'⟩ := IH _ hlt g' le_rfl ⟨c, rfl⟩
        refine ⟨.arc h e i' c', ?_⟩
        simp only [val, ev, Category.assoc, ← hc']
        rw [← whiskerLeft_comp, hg, MonoidalCategory.whiskerLeft_comp, ← front_natural_assoc]
      · exact ⟨.arc h e i' c, by simp only [val, ev, Category.assoc, ← whiskerLeft_comp, hg]⟩
      · obtain rfl : b = s := by revert h h'; cases b <;> cases s <;> cases t <;> simp
        have h1 : P.IsCoded (u := b :: _) (P.val c ≫ P.out j) :=
          IsCoded.shuffle (IH _ hlt) (P.isShuffle_out j) le_rfl ⟨c, rfl⟩
        have h2 := h1.turns (xor e e')
        convert h2 using 1
        simp only [val, ev, Category.assoc]
        rw [← whiskerLeft_comp, hj, MonoidalCategory.whiskerLeft_comp, ← front_natural_assoc,
          front_cups_close]

/-- **The morphisms with a code are closed under crossings, cups and caps.** -/
theorem IsCoded.ev {u u' : List Bool} (g : Step u u') {f : 𝟙_ D ⟶ P.obj u} (hf : P.IsCoded f) :
    P.IsCoded (f ≫ P.ev g) :=
  IsCoded.ev_of_le g le_rfl hf

end Strands

end SymmetricStrands
