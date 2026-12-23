import Canon.Lemmas.StringNet.Thread
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Threading strands twice

Dressing a vertex by strands and then dressing the result by further strands is the same as
dressing the vertex once by the pairs of strands: the strands of the second dressing lie outside
those of the first. This is the combinatorial core of the composition law of the loop
operators on a string-net space.

## Main results

* `StringNet.thread_stack`: threading two families of strands one after the other is threading
  the family of their pairs.
* `StringNet.dressWord_stack`: the same for the dressed vertex.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

/-- The regrouping of a leg dressed twice, by the strands `P₁`, `S₁` and then by the strands
`P₂`, `S₂`, as the leg dressed by the pairs of strands `P₂ ⊗ P₁` and `S₁ ⊗ S₂`. -/
def flatten (P₂ P₁ A S₁ S₂ : C) :
    (P₂ ⊗ ((P₁ ⊗ A) ⊗ S₁)) ⊗ S₂ ≅ ((P₂ ⊗ P₁) ⊗ A) ⊗ (S₁ ⊗ S₂) where
  hom := 𝟙 _ ⊗≫ 𝟙 _
  inv := 𝟙 _ ⊗≫ 𝟙 _
  hom_inv_id := by monoidal
  inv_hom_id := by monoidal

/-- The corner morphism of a pair of strands: the corner morphism `κ₂` of the outer strands is
inserted between the two strands of the corner morphism `κ₁` of the inner ones. -/
def nestCorner {S₁ P₁ S₂ P₂ : C} (κ₁ : 𝟙_ C ⟶ S₁ ⊗ P₁) (κ₂ : 𝟙_ C ⟶ S₂ ⊗ P₂) :
    𝟙_ C ⟶ (S₁ ⊗ S₂) ⊗ (P₂ ⊗ P₁) :=
  κ₁ ≫ S₁ ◁ insertCorner κ₂ P₁ ≫ (α_ S₁ S₂ (P₂ ⊗ P₁)).inv

/-- The evaluation of a pair of strands against a pair of strands: the inner strands are
contracted by `ev₁` and then the outer ones by `ev₂`. -/
def nestEval {P₂ P₁ Q₁ Q₂ : C} (ev₂ : P₂ ⊗ Q₂ ⟶ 𝟙_ C) (ev₁ : P₁ ⊗ Q₁ ⟶ 𝟙_ C) :
    (P₂ ⊗ P₁) ⊗ (Q₁ ⊗ Q₂) ⟶ 𝟙_ C :=
  (α_ P₂ P₁ (Q₁ ⊗ Q₂)).hom ≫ P₂ ◁ ((α_ P₁ Q₁ Q₂).inv ≫ ev₁ ▷ Q₂ ≫ (λ_ Q₂).hom) ≫ ev₂

/-- Two threadings one after the other: the inner strand `P₁` is threaded through `W` by `t₁`,
then the outer strand `P₂` is threaded through the result by `t₂`, and the result is regrouped
by `w`. -/
def stack {P₂ P₁ W W₁ P₁' W₂ P₂' W₁₂ : C} (t₁ : P₁ ⊗ W ⟶ W₁ ⊗ P₁') (t₂ : P₂ ⊗ W₁ ⟶ W₂ ⊗ P₂')
    (w : W₂ ⟶ W₁₂) : (P₂ ⊗ P₁) ⊗ W ⟶ W₁₂ ⊗ (P₂' ⊗ P₁') :=
  (α_ P₂ P₁ W).hom ≫ P₂ ◁ t₁ ≫ (α_ P₂ W₁ P₁').inv ≫ t₂ ▷ P₁' ≫ (α_ W₂ P₂' P₁').hom ≫
    w ▷ (P₂' ⊗ P₁')

/-- One step of threading a pair of strands is the step for the inner strand followed by the
step for the outer strand. -/
theorem threadStep_stack {P₁ A S₁ P₁' W W₁' P₁'' P₂ S₂ P₂' W₂' P₂'' W₁₂' : C}
    (κ₁ : 𝟙_ C ⟶ S₁ ⊗ P₁') (κ₂ : 𝟙_ C ⟶ S₂ ⊗ P₂') (t₁ : P₁' ⊗ W ⟶ W₁' ⊗ P₁'')
    (t₂ : P₂' ⊗ W₁' ⟶ W₂' ⊗ P₂'') (w : W₂' ⟶ W₁₂') :
    stack (threadStep (P := P₁) (A := A) κ₁ t₁) (threadStep (P := P₂) κ₂ t₂)
        ((flatten P₂ P₁ A S₁ S₂).hom ⊗ₘ w) =
      threadStep (nestCorner κ₁ κ₂) (stack t₁ t₂ w) := by
  calc
    _ = 𝟙 _ ⊗≫ ((P₂ ⊗ P₁) ⊗ A) ◁ κ₁ ▷ W ⊗≫
          ((((P₂ ⊗ P₁) ⊗ A) ⊗ S₁) ◁ t₁ ≫
            ((ρ_ (((P₂ ⊗ P₁) ⊗ A) ⊗ S₁)).inv ≫ (((P₂ ⊗ P₁) ⊗ A) ⊗ S₁) ◁ κ₂) ▷ (W₁' ⊗ P₁'')) ⊗≫
          ((((P₂ ⊗ P₁) ⊗ A) ⊗ S₁) ⊗ S₂) ◁ t₂ ▷ P₁'' ⊗≫
          ((((P₂ ⊗ P₁) ⊗ A) ⊗ (S₁ ⊗ S₂)) ◁ w) ▷ (P₂'' ⊗ P₁'') ⊗≫ 𝟙 _ := by
      dsimp only [stack, threadStep, insertCorner, flatten]
      monoidal
    _ = 𝟙 _ ⊗≫ ((P₂ ⊗ P₁) ⊗ A) ◁ κ₁ ▷ W ⊗≫
          (((ρ_ (((P₂ ⊗ P₁) ⊗ A) ⊗ S₁)).inv ≫ (((P₂ ⊗ P₁) ⊗ A) ⊗ S₁) ◁ κ₂) ▷ (P₁' ⊗ W) ≫
            ((((P₂ ⊗ P₁) ⊗ A) ⊗ S₁) ⊗ (S₂ ⊗ P₂')) ◁ t₁) ⊗≫
          ((((P₂ ⊗ P₁) ⊗ A) ⊗ S₁) ⊗ S₂) ◁ t₂ ▷ P₁'' ⊗≫
          ((((P₂ ⊗ P₁) ⊗ A) ⊗ (S₁ ⊗ S₂)) ◁ w) ▷ (P₂'' ⊗ P₁'') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [stack, threadStep, insertCorner, nestCorner]
      monoidal

variable {A P₁ S₁ P₂ S₂ : ι → C} (s : ι → ι)

/-- Threading two families of strands one after the other, the second outside the first, is
threading the family of the pairs of strands. -/
theorem thread_stack (κ₁ : ∀ i, 𝟙_ C ⟶ S₁ i ⊗ P₁ (s i)) (κ₂ : ∀ i, 𝟙_ C ⟶ S₂ i ⊗ P₂ (s i))
    (n : ℕ) (i : ι) :
    stack (thread (A := A) s κ₁ n i) (thread (A := fun j => (P₁ j ⊗ A j) ⊗ S₁ j) s κ₂ n i)
        (listMap (fun j => (flatten (P₂ j) (P₁ j) (A j) (S₁ j) (S₂ j)).hom)
          (List.iterate s i n)) =
      thread (A := A) (P := fun j => P₂ j ⊗ P₁ j) (S := fun j => S₁ j ⊗ S₂ j) s
        (fun j => nestCorner (κ₁ j) (κ₂ j)) n i := by
  induction n generalizing i with
  | zero =>
    change stack ((ρ_ (P₁ i)).hom ≫ (λ_ (P₁ i)).inv) ((ρ_ (P₂ i)).hom ≫ (λ_ (P₂ i)).inv)
      (𝟙 (𝟙_ C)) = (ρ_ (P₂ i ⊗ P₁ i)).hom ≫ (λ_ (P₂ i ⊗ P₁ i)).inv
    dsimp only [stack]
    monoidal
  | succ n ih =>
    exact (threadStep_stack (κ₁ i) (κ₂ i) (thread (A := A) s κ₁ n (s i))
      (thread (A := fun j => (P₁ j ⊗ A j) ⊗ S₁ j) s κ₂ n (s i)) _).trans
      (congrArg (threadStep (nestCorner (κ₁ i) (κ₂ i))) (ih (s i)))

/-- The vertex obtained by joining the strand that leaves a threading on the right to the
strand that enters it on the left, around the vertex. -/
def close {P P' Q W : C} (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (m : P ⟶ W ⊗ P') :
    𝟙_ C ⟶ W :=
  cl ≫ m ▷ Q ≫ (α_ W P' Q).hom ≫ W ◁ ev ≫ (ρ_ W).hom

/-- A dressed vertex is the closure of the threading of its strands. -/
theorem dressWord_eq_close {A P S : ι → C} (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (n : ℕ) (i : ι)
    {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord s κ n i cl ev ψ = close cl ev ((ρ_ (P i)).inv ≫ P i ◁ ψ ≫ thread s κ n i) :=
  rfl

/-- Closing a threading commutes with a morphism on the legs. -/
theorem close_comp_whiskerRight {P P' Q W W' : C} (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C)
    (m : P ⟶ W ⊗ P') (w : W ⟶ W') : close cl ev (m ≫ w ▷ P') = close cl ev m ≫ w := by
  dsimp only [close]
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

/-- Closing a threading, threading the result and closing again is closing once the two
threadings one after the other, by the pairs of strands. -/
theorem close_close {P₁ P₁' Q₁ W₁ P₂ P₂' Q₂ W₂ : C} (cl₁ : 𝟙_ C ⟶ P₁ ⊗ Q₁)
    (ev₁ : P₁' ⊗ Q₁ ⟶ 𝟙_ C) (cl₂ : 𝟙_ C ⟶ P₂ ⊗ Q₂) (ev₂ : P₂' ⊗ Q₂ ⟶ 𝟙_ C)
    (m₁ : P₁ ⟶ W₁ ⊗ P₁') (t₂ : P₂ ⊗ W₁ ⟶ W₂ ⊗ P₂') :
    close cl₂ ev₂ ((ρ_ P₂).inv ≫ P₂ ◁ close cl₁ ev₁ m₁ ≫ t₂) =
      close (nestCorner cl₂ cl₁) (nestEval ev₂ ev₁)
        (P₂ ◁ m₁ ≫ (α_ P₂ W₁ P₁').inv ≫ t₂ ▷ P₁' ≫ (α_ W₂ P₂' P₁').hom) := by
  calc
    _ = cl₂ ⊗≫ P₂ ◁ cl₁ ▷ Q₂ ⊗≫ P₂ ◁ m₁ ▷ (Q₁ ⊗ Q₂) ⊗≫
          ((P₂ ⊗ W₁) ◁ (ev₁ ▷ Q₂) ≫ t₂ ▷ (𝟙_ C ⊗ Q₂)) ⊗≫ W₂ ◁ ev₂ ⊗≫ 𝟙 _ := by
      dsimp only [close]
      monoidal
    _ = cl₂ ⊗≫ P₂ ◁ cl₁ ▷ Q₂ ⊗≫ P₂ ◁ m₁ ▷ (Q₁ ⊗ Q₂) ⊗≫
          (t₂ ▷ ((P₁' ⊗ Q₁) ⊗ Q₂) ≫ (W₂ ⊗ P₂') ◁ (ev₁ ▷ Q₂)) ⊗≫ W₂ ◁ ev₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [close, nestCorner, nestEval, insertCorner]
      monoidal

/-- Dressing a vertex by a family of strands and then by a second family, outside the first,
is dressing it once by the family of the pairs of strands. -/
theorem dressWord_stack (κ₁ : ∀ i, 𝟙_ C ⟶ S₁ i ⊗ P₁ (s i)) (κ₂ : ∀ i, 𝟙_ C ⟶ S₂ i ⊗ P₂ (s i))
    (n : ℕ) (i : ι) {Q₁ Q₂ : C} (cl₁ : 𝟙_ C ⟶ P₁ i ⊗ Q₁) (ev₁ : P₁ (s^[n] i) ⊗ Q₁ ⟶ 𝟙_ C)
    (cl₂ : 𝟙_ C ⟶ P₂ i ⊗ Q₂) (ev₂ : P₂ (s^[n] i) ⊗ Q₂ ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord (A := fun j => (P₁ j ⊗ A j) ⊗ S₁ j) s κ₂ n i cl₂ ev₂
          (dressWord s κ₁ n i cl₁ ev₁ ψ) ≫
        listMap (fun j => (flatten (P₂ j) (P₁ j) (A j) (S₁ j) (S₂ j)).hom)
          (List.iterate s i n) =
      dressWord (A := A) (P := fun j => P₂ j ⊗ P₁ j) (S := fun j => S₁ j ⊗ S₂ j) s
        (fun j => nestCorner (κ₁ j) (κ₂ j)) n i (nestCorner cl₂ cl₁) (nestEval ev₂ ev₁) ψ := by
  rw [dressWord_eq_close, dressWord_eq_close, dressWord_eq_close, close_close,
    ← close_comp_whiskerRight, ← thread_stack]
  congr 1
  dsimp only [stack]
  monoidal

/-- Dressing a vertex by a family of strands and then by a second family, outside the first,
is dressing it once by the family of the pairs of strands, up to the regrouping of the legs. -/
theorem dressWord_dressWord (κ₁ : ∀ i, 𝟙_ C ⟶ S₁ i ⊗ P₁ (s i))
    (κ₂ : ∀ i, 𝟙_ C ⟶ S₂ i ⊗ P₂ (s i)) (n : ℕ) (i : ι) {Q₁ Q₂ : C} (cl₁ : 𝟙_ C ⟶ P₁ i ⊗ Q₁)
    (ev₁ : P₁ (s^[n] i) ⊗ Q₁ ⟶ 𝟙_ C) (cl₂ : 𝟙_ C ⟶ P₂ i ⊗ Q₂)
    (ev₂ : P₂ (s^[n] i) ⊗ Q₂ ⟶ 𝟙_ C) (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord (A := fun j => (P₁ j ⊗ A j) ⊗ S₁ j) s κ₂ n i cl₂ ev₂
        (dressWord s κ₁ n i cl₁ ev₁ ψ) =
      dressWord (A := A) (P := fun j => P₂ j ⊗ P₁ j) (S := fun j => S₁ j ⊗ S₂ j) s
          (fun j => nestCorner (κ₁ j) (κ₂ j)) n i (nestCorner cl₂ cl₁) (nestEval ev₂ ev₁) ψ ≫
        listMap (fun j => (flatten (P₂ j) (P₁ j) (A j) (S₁ j) (S₂ j)).inv)
          (List.iterate s i n) := by
  rw [← dressWord_stack, Category.assoc, ← listMap_comp]
  have h : (fun j => (flatten (P₂ j) (P₁ j) (A j) (S₁ j) (S₂ j)).hom ≫
      (flatten (P₂ j) (P₁ j) (A j) (S₁ j) (S₂ j)).inv) =
      fun j => 𝟙 ((P₂ j ⊗ ((P₁ j ⊗ A j) ⊗ S₁ j)) ⊗ S₂ j) :=
    funext fun j => Iso.hom_inv_id _
  rw [h, listMap_id, Category.comp_id]

end StringNet
