import Canon.Other.Proofs.Lemmas.Category.Monoidal.PairContexts

/-!
# Closing two foldings of three strands

In a symmetric monoidal category with zigzag elbows, three strands folded on the left or on the
right, after unfolding and closing by the turned elbows, give two circles when both foldings are
the same and one circle when they differ.

## Main results

* `MonoidalElbows.IsZigzag.turn`: the turned elbows satisfy the zigzag equations.
* `MonoidalElbows.close_left_left`, `MonoidalElbows.close_right_right`,
  `MonoidalElbows.IsZigzag.close_left_right`, `MonoidalElbows.IsZigzag.close_right_left`.
-/

namespace Canon.MonoidalElbows

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A B : C}
  {e : A ⊗ B ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ B}

/-- The turned elbows satisfy the zigzag equations. -/
theorem IsZigzag.turn (h : IsZigzag e c) :
    IsZigzag ((β_ B A).hom ≫ e) (c ≫ (β_ A B).hom) := by
  let : ExactPairing B A := h.exactPairing
  let : ExactPairing A B := BraidedCategory.exactPairing_swap B A
  have hη : η_ A B = c := by
    change (c ≫ (β_ A B).hom) ≫ (β_ A B).inv = c
    simp
  have hε : ε_ A B = (β_ B A).hom ≫ e := rfl
  constructor
  · have h := ExactPairing.coevaluation_evaluation A B
    rw [hη, hε] at h
    rw [turn_turn c, reassoc_of% h]
    simp
  · have h := ExactPairing.evaluation_coevaluation A B
    rw [hη, hε] at h
    rw [turn_turn c, reassoc_of% h]
    simp

/-- A closed scalar slides past a factor. -/
theorem scalar_slide (X : C) (s : 𝟙_ C ⟶ 𝟙_ C) :
    (ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom = (λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom := by
  have h := BraidedCategory.braiding_naturality_right X s
  rw [braiding_tensorUnit_right] at h
  rw [← cancel_epi (ρ_ X).hom]
  simp only [Iso.hom_inv_id_assoc]
  simpa using ((reassoc_of% h) (λ_ X).hom)

/-- A closed scalar beside one of two strands of a closed composite is a further factor. -/
theorem close_scalar {X Y : C} (k : 𝟙_ C ⟶ X ⊗ Y) (l : X ⊗ Y ⟶ 𝟙_ C) (s : 𝟙_ C ⟶ 𝟙_ C) :
    k ≫ X ◁ ((λ_ Y).inv ≫ s ▷ Y ≫ (λ_ Y).hom) ≫ l = (k ≫ l) ≫ s := by
  have h : X ◁ ((λ_ Y).inv ≫ s ▷ Y ≫ (λ_ Y).hom) =
      (λ_ (X ⊗ Y)).inv ≫ s ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom := by
    calc _ = 𝟙 _ ⊗≫ ((ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom) ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [scalar_slide]; monoidal
  rw [h]
  calc _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ k ≫ s ▷ (X ⊗ Y)) ≫ 𝟙_ C ◁ l ≫ (λ_ (𝟙_ C)).hom := by
        simp
    _ = (λ_ (𝟙_ C)).inv ≫ s ▷ 𝟙_ C ≫ 𝟙_ C ◁ (k ≫ l) ≫ (λ_ (𝟙_ C)).hom := by
        rw [whisker_exchange, whiskerLeft_comp]; simp only [Category.assoc]
    _ = _ := by
        rw [← whisker_exchange_assoc]
        simp [unitors_inv_equal, unitors_equal]

variable (e c)

/-- Both foldings on the left: two circles. -/
theorem close_left_left :
    ((c ≫ (β_ A B).hom) ≫ B ◁ ((λ_ A).inv ≫ c ▷ A)) ≫
        B ◁ (e ▷ A ≫ (λ_ A).hom) ≫ (β_ B A).hom ≫ e = (c ≫ e) ≫ c ≫ e := by
  calc _ = (c ≫ (β_ A B).hom) ≫ B ◁ ((λ_ A).inv ≫ (c ≫ e) ▷ A ≫ (λ_ A).hom) ≫
        (β_ B A).hom ≫ e := by
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, comp_whiskerRight]
    _ = _ := by rw [close_scalar]; simp

/-- Both foldings on the right: two circles. -/
theorem close_right_right :
    ((c ≫ (β_ A B).hom) ≫
          B ◁ (((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom)) ≫ (α_ A B A).inv)) ≫
        B ◁ ((α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom) ≫ (β_ B A).hom ≫ e =
      (c ≫ e) ≫ c ≫ e := by
  calc _ = (c ≫ (β_ A B).hom) ≫ B ◁ ((ρ_ A).inv ≫ A ◁ (c ≫ e) ≫ (ρ_ A).hom) ≫
        (β_ B A).hom ≫ e := by
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          Iso.inv_hom_id_assoc, SymmetricCategory.symmetry_assoc]
    _ = _ := by rw [scalar_slide, close_scalar]; simp

variable {e c}

/-- Folded on the left, then on the right: one circle. -/
theorem IsZigzag.close_left_right (h : IsZigzag e c) :
    ((c ≫ (β_ A B).hom) ≫ B ◁ ((λ_ A).inv ≫ c ▷ A)) ≫
        B ◁ ((α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom) ≫ (β_ B A).hom ≫ e =
      c ≫ e := by
  have h' := h.turn.snd
  rw [turn_turn c] at h'
  calc _ = (c ≫ (β_ A B).hom) ≫ B ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A B A).hom ≫
        A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom) ≫ (β_ B A).hom ≫ e := by
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = _ := by rw [h', whiskerLeft_id, Category.id_comp]; simp

/-- Folded on the right, then on the left: one circle. -/
theorem IsZigzag.close_right_left (h : IsZigzag e c) :
    ((c ≫ (β_ A B).hom) ≫
          B ◁ (((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom)) ≫ (α_ A B A).inv)) ≫
        B ◁ (e ▷ A ≫ (λ_ A).hom) ≫ (β_ B A).hom ≫ e = c ≫ e := by
  calc _ = (c ≫ (β_ A B).hom) ≫ B ◁ ((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫
        (α_ A B A).inv ≫ e ▷ A ≫ (λ_ A).hom) ≫ (β_ B A).hom ≫ e := by
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = _ := by rw [h.fst, whiskerLeft_id, Category.id_comp]; simp

end Canon.MonoidalElbows
