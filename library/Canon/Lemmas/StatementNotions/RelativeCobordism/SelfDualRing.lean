/-
A circle of a self-dual strand round a bundle.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.Curl
import Canon.Lemmas.StatementNotions.RelativeCobordism.SurgeryStrand

/-!
# Circles of a self-dual strand

Let `X` be an object of a braided category paired with itself, whose curls on the two sides
agree.  A circle of `X` round a bundle can be drawn on its left or on its right, passes through
everything that the bundle passes, and slides round a maximum of the bundle.

## Main definitions

* `CategoryTheory.LinkedFamily.ringLeft`: the circle drawn on the left.

## Main results

* `CategoryTheory.LinkedFamily.ring_eq_ringLeft`: the two circles agree.
* `CategoryTheory.LinkedFamily.ringLeft_turn`: the circle slides round a maximum.
-/

universe v u

open CategoryTheory MonoidalCategory Pivotal

namespace CategoryTheory.LinkedFamily

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section SelfDual

variable {X : C} [ExactPairing X X]

/-- The two crossings at a minimum and a maximum of a loop through `F` cancel. -/
theorem loop_crossed (hX : Curl.curlRight X = Curl.curlLeft X) {B : C} (F : X ⊗ B ⟶ X ⊗ B)
    (hF : Curl.curlRight X ▷ B ≫ F = F ≫ Curl.curlRight X ▷ B) :
    𝟙 B ⊗≫ (η_ X X ≫ (β_ X X).inv) ▷ B ⊗≫ X ◁ F ⊗≫ ((β_ X X).hom ≫ ε_ X X) ▷ B ⊗≫ 𝟙 B =
      𝟙 B ⊗≫ η_ X X ▷ B ⊗≫ X ◁ F ⊗≫ ε_ X X ▷ B ⊗≫ 𝟙 B := by
  have h₁ : η_ X X ≫ (β_ X X).inv = η_ X X ≫ X ◁ Curl.curlRight X := by
    rw [← Curl.coevaluation_curlLeft, ← hX]
    exact ExactPairing.coevaluation_turn _ _ (Curl.curl_turn hX)
  have h₂ : X ◁ Curl.curlRight X ≫ (β_ X X).hom ≫ ε_ X X = ε_ X X := by
    rw [BraidedCategory.braiding_naturality_right_assoc, Curl.braiding_curl_evaluation hX]
  rw [h₁]
  calc _ = 𝟙 B ⊗≫ η_ X X ▷ B ⊗≫ X ◁ (Curl.curlRight X ▷ B ≫ F) ⊗≫
        ((β_ X X).hom ≫ ε_ X X) ▷ B ⊗≫ 𝟙 B := by monoidal
    _ = 𝟙 B ⊗≫ η_ X X ▷ B ⊗≫ X ◁ F ⊗≫
        (X ◁ Curl.curlRight X ≫ (β_ X X).hom ≫ ε_ X X) ▷ B ⊗≫ 𝟙 B := by
        rw [hF]
        monoidal
    _ = _ := by rw [h₂]

/-- A circle round a bundle, drawn on its left. -/
def ringLeft (X : C) [ExactPairing X X] (A : C) : A ⟶ A :=
  𝟙 A ⊗≫ η_ X X ▷ A ⊗≫ X ◁ clasp X A ⊗≫ ε_ X X ▷ A ⊗≫ 𝟙 A

theorem ring_eq_ringLeft (hX : Curl.curlRight X = Curl.curlLeft X) (A : C) :
    ring X X A = ringLeft X A := by
  have h : clasp A X = (β_ X A).inv ≫ clasp X A ≫ (β_ X A).hom := by simp [clasp]
  rw [ring, h, rightPartialTrace_conj, loop_crossed hX _ (clasp_naturality_left _ _), ringLeft]

theorem clasp_naturality_right (A : C) {B B' : C} (f : B ⟶ B') :
    A ◁ f ≫ clasp A B' = clasp A B ≫ A ◁ f := by
  rw [clasp, clasp, BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left, Category.assoc]

theorem ringLeft_naturality {A B : C} (f : A ⟶ B) : ringLeft X A ≫ f = f ≫ ringLeft X B := by
  simp only [ringLeft]
  calc _ = 𝟙 A ⊗≫ η_ X X ▷ A ⊗≫ X ◁ clasp X A ⊗≫ (ε_ X X ▷ A ≫ 𝟙_ C ◁ f) ⊗≫ 𝟙 B := by monoidal
    _ = 𝟙 A ⊗≫ η_ X X ▷ A ⊗≫ X ◁ (clasp X A ≫ X ◁ f) ⊗≫ ε_ X X ▷ B ⊗≫ 𝟙 B := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 A ⊗≫ (η_ X X ▷ A ≫ (X ⊗ X) ◁ f) ⊗≫ X ◁ clasp X B ⊗≫ ε_ X X ▷ B ⊗≫ 𝟙 B := by
        rw [← clasp_naturality_right]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

theorem clasp_unit_right (A : C) : clasp A (𝟙_ C) = 𝟙 _ := by
  rw [clasp, braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

/-- A circle with the opposite crossings. -/
theorem ringLeft_eq_inv (hX : Curl.curlRight X = Curl.curlLeft X) (A : C) :
    ringLeft X A = 𝟙 A ⊗≫ η_ X X ▷ A ⊗≫ X ◁ ((β_ A X).inv ≫ (β_ X A).inv) ⊗≫ ε_ X X ▷ A ⊗≫
      𝟙 A := by
  have hF : Curl.curlRight X ▷ A ≫ (β_ A X).inv ≫ (β_ X A).inv =
      ((β_ A X).inv ≫ (β_ X A).inv) ≫ Curl.curlRight X ▷ A := by
    rw [BraidedCategory.braiding_inv_naturality_left_assoc,
      BraidedCategory.braiding_inv_naturality_right, Category.assoc]
  have e := clasp_evaluation (A := X) (D := X) A
  rw [← loop_crossed hX _ hF, ringLeft]
  calc _ = 𝟙 A ⊗≫ η_ X X ▷ A ⊗≫ (𝟙 ((X ⊗ X) ⊗ A) ⊗≫ X ◁ clasp X A ⊗≫ ε_ X X ▷ A) ⊗≫ 𝟙 A := by
        monoidal
    _ = 𝟙 A ⊗≫ η_ X X ▷ A ⊗≫ (𝟙 ((X ⊗ X) ⊗ A) ⊗≫ X ◁ (β_ X A).hom ⊗≫
        ((β_ A X).inv ≫ (β_ X A).inv) ▷ X ⊗≫ X ◁ (β_ X A).inv ⊗≫ 𝟙 ((X ⊗ X) ⊗ A)) ⊗≫
          ε_ X X ▷ A ⊗≫ 𝟙 A := by
        rw [e]
        monoidal
    _ = _ := by
        rw [braiding_conj]
        monoidal

/-- A circle slides round a maximum. -/
theorem ringLeft_turn (hX : Curl.curlRight X = Curl.curlLeft X) {A B : C} (p : A ⊗ B ⟶ 𝟙_ C) :
    ringLeft X A ▷ B ≫ p = A ◁ ringLeft X B ≫ p := by
  have hη : A ◁ η_ X X = (β_ A (𝟙_ C)).hom ≫ η_ X X ▷ A ≫ (β_ A (X ⊗ X)).inv := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  have hε : A ◁ ε_ X X = (β_ A (X ⊗ X)).hom ≫ ε_ X X ▷ A ≫ (β_ A (𝟙_ C)).inv := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  have hc : clasp X (A ⊗ B) = 𝟙 _ ⊗≫ (β_ X A).hom ▷ B ⊗≫ A ◁ clasp X B ⊗≫ (β_ A X).hom ▷ B ⊗≫
      𝟙 _ := by
    simp only [clasp, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom]
    monoidal
  have hp : X ◁ p = clasp X (A ⊗ B) ≫ X ◁ p := by
    rw [← clasp_naturality_right, clasp_unit_right, Category.comp_id]
  have hi : (β_ A X).inv ▷ B ⊗≫ A ◁ clasp X B ⊗≫ (β_ A X).hom ▷ B =
      ((β_ A X).inv ≫ (β_ X A).inv) ▷ B ⊗≫ clasp X (A ⊗ B) ⊗≫ 𝟙 _ := by
    rw [hc]
    calc _ = (β_ A X).inv ▷ B ⊗≫ ((β_ X A).inv ≫ (β_ X A).hom) ▷ B ⊗≫ A ◁ clasp X B ⊗≫
          (β_ A X).hom ▷ B := by
          rw [Iso.inv_hom_id]
          monoidal
      _ = _ := by monoidal
  rw [ringLeft_eq_inv hX A, ringLeft]
  symm
  calc _ = 𝟙 _ ⊗≫ (A ◁ η_ X X) ▷ B ⊗≫ (A ⊗ X) ◁ clasp X B ⊗≫ (A ◁ ε_ X X) ▷ B ⊗≫ p := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X ▷ A) ▷ B ⊗≫ X ◁ (β_ A X).inv ▷ B ⊗≫
        ((β_ A X).inv ▷ (X ⊗ B) ≫ (A ⊗ X) ◁ clasp X B) ⊗≫ (β_ A X).hom ▷ (X ⊗ B) ⊗≫
        X ◁ (β_ A X).hom ▷ B ⊗≫ (ε_ X X ▷ A) ▷ B ⊗≫ p := by
        rw [hη, hε, BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_inv, braiding_tensorUnit_right,
          braiding_inv_tensorUnit_right]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X ▷ A) ▷ B ⊗≫ X ◁ ((β_ A X).inv ▷ B ⊗≫ A ◁ clasp X B ⊗≫
        (β_ A X).hom ▷ B) ⊗≫ (ε_ X X ▷ (A ⊗ B) ≫ 𝟙_ C ◁ p) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        calc _ = 𝟙 _ ⊗≫ (η_ X X ▷ A) ▷ B ⊗≫ X ◁ (β_ A X).inv ▷ B ⊗≫
              (X ⊗ A) ◁ clasp X B ⊗≫ ((β_ A X).inv ≫ (β_ A X).hom) ▷ (X ⊗ B) ⊗≫
              X ◁ (β_ A X).hom ▷ B ⊗≫ (ε_ X X ▷ A) ▷ B ⊗≫ p := by monoidal
          _ = _ := by
              rw [Iso.inv_hom_id]
              monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X ▷ A) ▷ B ⊗≫ X ◁ ((β_ A X).inv ≫ (β_ X A).inv) ▷ B ⊗≫
        X ◁ (clasp X (A ⊗ B) ≫ X ◁ p) ⊗≫ ε_ X X := by
        rw [hi, ← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X ▷ A) ▷ B ⊗≫ X ◁ ((β_ A X).inv ≫ (β_ X A).inv) ▷ B ⊗≫
        ((X ⊗ X) ◁ p ≫ ε_ X X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [← hp]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

omit [BraidedCategory C] in
/-- A coupon on a closed strand moves to its return strand. -/
theorem rightPartialTrace_comp_whiskerLeft {L M : C} (F : L ⊗ X ⟶ M ⊗ X)
    (r : X ⟶ X) (hr : r ▷ X ≫ ε_ X X = X ◁ r ≫ ε_ X X) :
    rightPartialTrace X X (F ≫ M ◁ r) = 𝟙 L ⊗≫ L ◁ η_ X X ⊗≫ (F ⊗ₘ r) ⊗≫ M ◁ ε_ X X ⊗≫ 𝟙 M := by
  simp only [rightPartialTrace]
  calc _ = 𝟙 L ⊗≫ L ◁ η_ X X ⊗≫ F ▷ X ⊗≫ M ◁ (r ▷ X ≫ ε_ X X) ⊗≫ 𝟙 M := by monoidal
    _ = _ := by
        rw [hr, tensorHom_def]
        monoidal

omit [BraidedCategory C] in
/-- The band sum of a strand with a parallel of a closed strand, drawn with nested minima and
maxima. -/
theorem rightPartialTrace_two {L M : C} (F : L ⊗ (X ⊗ X) ⟶ M ⊗ (X ⊗ X)) :
    rightPartialTrace X X ((α_ L X X).hom ≫ F ≫ (α_ M X X).inv) =
      𝟙 (L ⊗ X) ⊗≫ L ◁ (η_ X X ⊗≫ X ◁ η_ X X ▷ X ⊗≫ 𝟙 ((X ⊗ X) ⊗ (X ⊗ X))) ▷ X ⊗≫
        (F ⊗ₘ X ◁ (ε_ X X ≫ η_ X X)) ⊗≫
          M ◁ (𝟙 ((X ⊗ X) ⊗ (X ⊗ X)) ⊗≫ X ◁ ε_ X X ▷ X ⊗≫ ε_ X X) ▷ X ⊗≫ 𝟙 (M ⊗ X) := by
  rw [rightPartialTrace, tensorHom_def]
  refine Eq.trans ?_ ((LoopTurn.slid_eq F).symm.trans ?_)
  · monoidal
  · monoidal

end SelfDual

end CategoryTheory.LinkedFamily
