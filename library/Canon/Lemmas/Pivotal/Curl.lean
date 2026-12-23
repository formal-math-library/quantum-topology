import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.Pivotal.Twist
import Canon.Lemmas.Pivotal.BraidedMate

/-!
# Curls of a strand in a braided monoidal category

Let `A` be an object of a braided monoidal category with a two-sided dual `B`: pairings `(A, B)`
and `(B, A)`. The right curl of `A` is the partial trace of the braiding of `A` with itself over
its right factor, the left curl the partial trace over its left factor. The right curl carries
the evaluation of `(A, B)` after the braiding to the evaluation of `(B, A)`, and the left curl
carries the coevaluation of `(A, B)` before the braiding to the coevaluation of `(B, A)`; the
same holds for the inverse braiding.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (A B : C) [ExactPairing A B] [ExactPairing B A]

omit [BraidedCategory C] in
/-- If a morphism `b` of `A ⊗ A` slides through the cup of `(A, B)` to a morphism `c` from
`B ⊗ A` to `A ⊗ B`, then the evaluation of `(A, B)` after the partial trace of `b` over its
right factor is `c` followed by the evaluation of `(B, A)`. -/
private theorem whiskerLeft_rightPartialTrace_comp_evaluation (b : A ⊗ A ⟶ A ⊗ A)
    (c : B ⊗ A ⟶ A ⊗ B)
    (h : A ◁ η_ A B ≫ (α_ A A B).inv ≫ b ▷ B ≫ (α_ A A B).hom =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ η_ A B ▷ A ≫ (α_ A B A).hom ≫ A ◁ c) :
    B ◁ rightPartialTrace A B b ≫ ε_ A B = c ≫ ε_ B A := by
  have h1 : rightPartialTrace A B b =
      (λ_ A).inv ≫ η_ A B ▷ A ≫ (α_ A B A).hom ≫ A ◁ (c ≫ ε_ B A) ≫ (ρ_ A).hom := by
    dsimp only [rightPartialTrace]
    calc
      _ = (ρ_ A).inv ≫ (A ◁ η_ A B ≫ (α_ A A B).inv ≫ b ▷ B ≫ (α_ A A B).hom) ≫
            A ◁ ε_ B A ≫ (ρ_ A).hom := by
        simp only [Category.assoc]
      _ = _ := by
        rw [h]; simp
  rw [h1]
  calc
    _ = 𝟙 _ ⊗≫ B ◁ η_ A B ▷ A ⊗≫ ((B ⊗ A) ◁ (c ≫ ε_ B A) ≫ ε_ A B ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ B ◁ η_ A B ▷ A ⊗≫ (ε_ A B ▷ (B ⊗ A) ≫ 𝟙_ C ◁ (c ≫ ε_ B A)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (B ◁ η_ A B ⊗≫ ε_ A B ▷ B) ▷ A ⊗≫ (c ≫ ε_ B A) := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

omit [BraidedCategory C] in
/-- If a morphism `b` of `A ⊗ A` slides through the cap of `(A, B)` to a morphism `c` from
`B ⊗ A` to `A ⊗ B`, then the coevaluation of `(A, B)` before the partial trace of `b` over its
left factor is the coevaluation of `(B, A)` followed by `c`. -/
private theorem coevaluation_comp_leftPartialTrace_whiskerRight (b : A ⊗ A ⟶ A ⊗ A)
    (c : B ⊗ A ⟶ A ⊗ B)
    (h : B ◁ b ≫ (α_ B A A).inv ≫ ε_ A B ▷ A ≫ (λ_ A).hom =
      (α_ B A A).inv ≫ c ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε_ A B ≫ (ρ_ A).hom) :
    η_ A B ≫ leftPartialTrace A B b ▷ B = η_ B A ≫ c := by
  have h1 : leftPartialTrace A B b =
      (λ_ A).inv ≫ (η_ B A ≫ c) ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε_ A B ≫ (ρ_ A).hom := by
    dsimp only [leftPartialTrace]
    rw [h]; simp
  rw [h1]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ A B ≫ (η_ B A ≫ c) ▷ (A ⊗ B)) ⊗≫ A ◁ ε_ A B ▷ B ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((η_ B A ≫ c) ▷ 𝟙_ C ≫ (A ⊗ B) ◁ η_ A B) ⊗≫ A ◁ ε_ A B ▷ B ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = (η_ B A ≫ c) ⊗≫ A ◁ (B ◁ η_ A B ⊗≫ ε_ A B ▷ B) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The evaluation of `(B, A)` is the right curl of `A`, the braiding and the evaluation of
`(A, B)`. -/
theorem rightPartialTrace_braiding_hom_comp_evaluation :
    rightPartialTrace A B (β_ A A).hom ▷ B ≫ (β_ A B).hom ≫ ε_ A B = ε_ B A := by
  have h0 := braiding_naturality_right A (η_ A B)
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h0
  have h : A ◁ η_ A B ≫ (α_ A A B).inv ≫ (β_ A A).hom ▷ B ≫ (α_ A A B).hom =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ η_ A B ▷ A ≫ (α_ A B A).hom ≫ A ◁ (β_ A B).inv := by
    have h2 := congrArg (· ≫ (α_ A B A).hom ≫ A ◁ (β_ A B).inv) h0
    simpa using h2
  rw [braiding_naturality_left_assoc,
    whiskerLeft_rightPartialTrace_comp_evaluation A B (β_ A A).hom (β_ A B).inv h,
    Iso.hom_inv_id_assoc]

/-- The evaluation of `(B, A)` is the right curl of `A` for the inverse braiding, the inverse
braiding and the evaluation of `(A, B)`. -/
theorem rightPartialTrace_braiding_inv_comp_evaluation :
    rightPartialTrace A B (β_ A A).inv ▷ B ≫ (β_ B A).inv ≫ ε_ A B = ε_ B A := by
  have h0 := braiding_inv_naturality_right A (η_ A B)
  rw [braiding_tensor_left_inv, braiding_inv_tensorUnit_left] at h0
  have h : A ◁ η_ A B ≫ (α_ A A B).inv ≫ (β_ A A).inv ▷ B ≫ (α_ A A B).hom =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ η_ A B ▷ A ≫ (α_ A B A).hom ≫ A ◁ (β_ B A).hom := by
    have h2 := congrArg (· ≫ (α_ A B A).hom ≫ A ◁ (β_ B A).hom) h0
    simpa using h2
  rw [braiding_inv_naturality_left_assoc,
    whiskerLeft_rightPartialTrace_comp_evaluation A B (β_ A A).inv (β_ B A).hom h,
    Iso.inv_hom_id_assoc]

/-- The coevaluation of `(B, A)` is the coevaluation of `(A, B)`, the left curl of `A` and the
braiding. -/
theorem coevaluation_comp_leftPartialTrace_braiding_hom :
    η_ A B ≫ leftPartialTrace A B (β_ A A).hom ▷ B ≫ (β_ A B).hom = η_ B A := by
  have h := whiskerLeft_braiding_comp_cap B A A (ε_ A B)
  rw [← Category.assoc,
    coevaluation_comp_leftPartialTrace_whiskerRight A B (β_ A A).hom (β_ A B).inv h,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The coevaluation of `(B, A)` is the coevaluation of `(A, B)`, the left curl of `A` for the
inverse braiding and the inverse braiding. -/
theorem coevaluation_comp_leftPartialTrace_braiding_inv :
    η_ A B ≫ leftPartialTrace A B (β_ A A).inv ▷ B ≫ (β_ B A).inv = η_ B A := by
  have h0 := braiding_whiskerRight_comp_cap B A A (ε_ A B)
  have h : B ◁ (β_ A A).inv ≫ (α_ B A A).inv ≫ ε_ A B ▷ A ≫ (λ_ A).hom =
      (α_ B A A).inv ≫ (β_ B A).hom ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε_ A B ≫ (ρ_ A).hom := by
    rw [h0]; simp
  rw [← Category.assoc,
    coevaluation_comp_leftPartialTrace_whiskerRight A B (β_ A A).inv (β_ B A).hom h,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Pivotal
