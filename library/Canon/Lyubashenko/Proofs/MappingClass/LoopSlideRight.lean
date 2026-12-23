/-
A loop round a second strand slides over another.
-/
import Canon.Lyubashenko.Proofs.MappingClass.LoopSlide

/-!
# The slide of a loop, on the other side

The mirror image of the slide for objects to the right of a leg.

## Main results

* `Lyubashenko.MappingClass.loop_slide_right`: the slide.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {m : F ⊗ F ⟶ F}

omit [RigidCategory C] in
/-- A crossing moved along the strand of the first leg. -/
theorem skip_core_right {P A W : C} (f : P ⊗ W ⟶ P ⊗ W) :
    𝟙 ((P ⊗ A) ⊗ W) ⊗≫ P ◁ (β_ A W).hom ⊗≫ f ▷ A ⊗≫ P ◁ (β_ A W).inv ⊗≫
        (β_ A P).inv ▷ W ⊗≫ 𝟙 (A ⊗ (P ⊗ W)) =
      𝟙 ((P ⊗ A) ⊗ W) ⊗≫ (β_ A P).inv ▷ W ⊗≫ A ◁ f := by
  have h : f ▷ A ⊗≫ P ◁ (β_ A W).inv ⊗≫ (β_ A P).inv ▷ W ⊗≫ 𝟙 (A ⊗ (P ⊗ W)) =
      (β_ A (P ⊗ W)).inv ≫ A ◁ f := by
    rw [← braiding_inv_naturality_left, braiding_tensor_right_inv]
    monoidal
  calc _ = 𝟙 ((P ⊗ A) ⊗ W) ⊗≫ P ◁ (β_ A W).hom ⊗≫ (f ▷ A ⊗≫ P ◁ (β_ A W).inv ⊗≫
        (β_ A P).inv ▷ W ⊗≫ 𝟙 (A ⊗ (P ⊗ W))) := by monoidal
    _ = 𝟙 ((P ⊗ A) ⊗ W) ⊗≫ P ◁ ((β_ A W).hom ≫ (β_ A W).inv) ⊗≫
        (β_ A P).inv ▷ W ⊗≫ A ◁ f := by
        rw [h, braiding_tensor_right_inv]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

section

variable (hi : IsLegFamily i) (hm : IsLegMul i m)
include hm

/-- The reversed product of two legs, second form. -/
theorem leg_revMul' (B A : C) :
    (i B ⊗ₘ i A) ≫ (β_ F F).inv ≫ m =
      𝟙 _ ⊗≫ (β_ A (B ⊗ (ᘁB : C))).inv ▷ (ᘁA : C) ⊗≫
        (A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B) := by
  rw [braiding_inv_naturality_assoc, hm.left, dualCoendBraidLM, braiding_tensor_left_inv]
  simp only [Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (β_ A (B ⊗ (ᘁB : C))).inv ▷ (ᘁA : C) ⊗≫
        A ◁ ((β_ (ᘁA : C) (B ⊗ (ᘁB : C))).inv ≫ (β_ (ᘁA : C) (B ⊗ (ᘁB : C))).hom) ⊗≫
        (A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B) := by
        simp only [monoidalComp]
        monoidal
    _ = _ := by
        rw [Iso.inv_hom_id]
        simp only [monoidalComp]
        monoidal

include hi

/-- The monodromy of a product with an object on the right. -/
theorem monodromy_revMul_right {W : C} {R : F ⊗ W ⟶ F ⊗ W}
    (hM : ∀ X : C, i X ▷ W ≫ R =
      𝟙 _ ⊗≫ X ◁ ((β_ (ᘁX : C) W).hom ≫ (β_ W (ᘁX : C)).hom) ⊗≫ i X ▷ W) :
    ((α_ F F W).hom ≫ F ◁ (β_ F W).hom ≫ (α_ F W F).inv ≫ R ▷ F ≫ (α_ F W F).hom ≫
        F ◁ (β_ F W).inv) ≫ F ◁ R ≫ (α_ F F W).inv ≫ ((β_ F F).inv ≫ m) ▷ W =
      ((β_ F F).inv ≫ m) ▷ W ≫ R := by
  rw [← cancel_epi (α_ F F W).inv]
  refine hi.right_hom_ext fun B => ?_
  rw [← cancel_epi (α_ (B ⊗ (ᘁB : C)) F W).hom]
  refine hi.middle_hom_ext fun A => ?_
  obtain ⟨MA, hMA⟩ : ∃ MA : (ᘁA : C) ⊗ W ⟶ (ᘁA : C) ⊗ W,
      MA = (β_ (ᘁA : C) W).hom ≫ (β_ W (ᘁA : C)).hom := ⟨_, rfl⟩
  obtain ⟨MB, hMB⟩ : ∃ MB : (ᘁB : C) ⊗ W ⟶ (ᘁB : C) ⊗ W,
      MB = (β_ (ᘁB : C) W).hom ≫ (β_ W (ᘁB : C)).hom := ⟨_, rfl⟩
  have hMA' : i A ▷ W ≫ R = 𝟙 _ ⊗≫ A ◁ MA ⊗≫ i A ▷ W := by rw [hM, hMA]
  have hMB' : i B ▷ W ≫ R = 𝟙 _ ⊗≫ B ◁ MB ⊗≫ i B ▷ W := by rw [hM, hMB]
  calc _ = 𝟙 _ ⊗≫ (B ⊗ (ᘁB : C)) ◁ (i A ▷ W ≫ (β_ F W).hom) ⊗≫
        ((i B ▷ W ≫ R) ▷ F) ⊗≫ F ◁ (β_ F W).inv ⊗≫ F ◁ R ⊗≫ ((β_ F F).inv ≫ m) ▷ W := by
        calc _ = 𝟙 _ ⊗≫ ((B ⊗ (ᘁB : C)) ◁ i A ▷ W ≫ i B ▷ (F ⊗ W)) ≫ F ◁ (β_ F W).hom ⊗≫ R ▷ F ⊗≫
              F ◁ (β_ F W).inv ⊗≫ F ◁ R ⊗≫ ((β_ F F).inv ≫ m) ▷ W := by
              simp only [monoidalComp]; monoidal
          _ = 𝟙 _ ⊗≫ (B ⊗ (ᘁB : C)) ◁ i A ▷ W ≫ (i B ▷ (F ⊗ W) ≫ F ◁ (β_ F W).hom) ⊗≫ R ▷ F ⊗≫
              F ◁ (β_ F W).inv ⊗≫ F ◁ R ⊗≫ ((β_ F F).inv ≫ m) ▷ W := by monoidal
          _ = _ := by
              rw [← whisker_exchange]
              simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ (B ⊗ (ᘁB : C)) ◁ (β_ (A ⊗ (ᘁA : C)) W).hom ⊗≫
          ((((B ⊗ (ᘁB : C)) ⊗ W) ◁ i A) ≫ (𝟙 (((B ⊗ (ᘁB : C)) ⊗ W)) ⊗≫ B ◁ MB ⊗≫
            𝟙 ((B ⊗ (ᘁB : C)) ⊗ W)) ▷ F) ⊗≫ (i B ▷ (W ⊗ F) ≫ F ◁ (β_ F W).inv) ⊗≫
          F ◁ R ⊗≫ ((β_ F F).inv ≫ m) ▷ W := by
        rw [braiding_naturality_left, hMB']
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ (B ⊗ (ᘁB : C)) ◁ (β_ (A ⊗ (ᘁA : C)) W).hom ⊗≫
          (𝟙 (((B ⊗ (ᘁB : C)) ⊗ W)) ⊗≫ B ◁ MB ⊗≫
            𝟙 ((B ⊗ (ᘁB : C)) ⊗ W)) ▷ (A ⊗ (ᘁA : C)) ⊗≫
          (B ⊗ (ᘁB : C)) ◁ (W ◁ i A ≫ (β_ F W).inv) ⊗≫ (i B ▷ (F ⊗ W) ≫ F ◁ R) ⊗≫
          ((β_ F F).inv ≫ m) ▷ W := by
        rw [whisker_exchange, ← whisker_exchange (i B)]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ (B ⊗ (ᘁB : C)) ◁ (β_ (A ⊗ (ᘁA : C)) W).hom ⊗≫
          (𝟙 (((B ⊗ (ᘁB : C)) ⊗ W)) ⊗≫ B ◁ MB ⊗≫
            𝟙 ((B ⊗ (ᘁB : C)) ⊗ W)) ▷ (A ⊗ (ᘁA : C)) ⊗≫
          (B ⊗ (ᘁB : C)) ◁ (β_ (A ⊗ (ᘁA : C)) W).inv ⊗≫
          (B ⊗ (ᘁB : C)) ◁ (i A ▷ W ≫ R) ⊗≫ i B ▷ (F ⊗ W) ⊗≫
          ((β_ F F).inv ≫ m) ▷ W := by
        rw [braiding_inv_naturality_right, ← whisker_exchange]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ (𝟙 (((ᘁB : C) ⊗ A) ⊗ ((ᘁA : C) ⊗ W)) ⊗≫ ((ᘁB : C) ⊗ A) ◁ (β_ (ᘁA : C) W).hom ⊗≫
          (𝟙 (((ᘁB : C) ⊗ A) ⊗ W) ⊗≫ (ᘁB : C) ◁ (β_ A W).hom ⊗≫ MB ▷ A ⊗≫ (ᘁB : C) ◁ (β_ A W).inv ⊗≫
            𝟙 (((ᘁB : C) ⊗ A) ⊗ W)) ▷ (ᘁA : C) ⊗≫
          ((ᘁB : C) ⊗ A) ◁ (β_ (ᘁA : C) W).inv ⊗≫ ((ᘁB : C) ⊗ A) ◁ MA) ⊗≫
          ((i B ⊗ₘ i A) ≫ (β_ F F).inv ≫ m) ▷ W := by
        rw [hMA', MonoidalCategory.tensorHom_def']
        simp only [monoidalComp, braiding_tensor_left_hom, braiding_tensor_left_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ B ◁ (𝟙 (((ᘁB : C) ⊗ A) ⊗ ((ᘁA : C) ⊗ W)) ⊗≫ ((ᘁB : C) ⊗ A) ◁ (β_ (ᘁA : C) W).hom ⊗≫
          (𝟙 (((ᘁB : C) ⊗ A) ⊗ W) ⊗≫ (ᘁB : C) ◁ (β_ A W).hom ⊗≫ MB ▷ A ⊗≫ (ᘁB : C) ◁ (β_ A W).inv ⊗≫
            𝟙 (((ᘁB : C) ⊗ A) ⊗ W)) ▷ (ᘁA : C) ⊗≫ 𝟙 ((((ᘁB : C) ⊗ A) ⊗ W) ⊗ (ᘁA : C))) ⊗≫
          (((B ⊗ (ᘁB : C)) ⊗ A) ◁ ((β_ (ᘁA : C) W).inv ≫ MA) ≫
            (β_ A (B ⊗ (ᘁB : C))).inv ▷ ((ᘁA : C) ⊗ W)) ⊗≫
          ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) ▷ W := by
        rw [leg_revMul' hm]
        simp only [monoidalComp]
        monoidal
    _ = 𝟙 _ ⊗≫ B ◁ (𝟙 (((ᘁB : C) ⊗ A) ⊗ ((ᘁA : C) ⊗ W)) ⊗≫ ((ᘁB : C) ⊗ A) ◁ (β_ (ᘁA : C) W).hom ⊗≫
          (𝟙 (((ᘁB : C) ⊗ A) ⊗ W) ⊗≫ (ᘁB : C) ◁ (β_ A W).hom ⊗≫ MB ▷ A ⊗≫ (ᘁB : C) ◁ (β_ A W).inv ⊗≫
            (β_ A (ᘁB : C)).inv ▷ W ⊗≫ 𝟙 (A ⊗ ((ᘁB : C) ⊗ W))) ▷ (ᘁA : C) ⊗≫
          𝟙 (((A ⊗ (ᘁB : C)) ⊗ W) ⊗ (ᘁA : C))) ⊗≫
          ((β_ A B).inv ▷ (((ᘁB : C) ⊗ W) ⊗ (ᘁA : C))) ⊗≫
          (A ⊗ (B ⊗ (ᘁB : C))) ◁ ((β_ (ᘁA : C) W).inv ≫ MA) ⊗≫
          ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) ▷ W := by
        rw [whisker_exchange, braiding_tensor_right_inv]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ (((ᘁB : C) ⊗ A) ◁ (β_ (ᘁA : C) W).hom ⊗≫ (β_ A (ᘁB : C)).inv ▷ (W ⊗ (ᘁA : C))) ⊗≫
          ((B ⊗ A) ◁ (MB ▷ (ᘁA : C)) ≫ (β_ A B).inv ▷ (((ᘁB : C) ⊗ W) ⊗ (ᘁA : C))) ⊗≫
          (A ⊗ (B ⊗ (ᘁB : C))) ◁ ((β_ (ᘁA : C) W).inv ≫ MA) ⊗≫
          ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) ▷ W := by
        rw [skip_core_right]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ ((B ⊗ ((ᘁB : C) ⊗ A)) ◁ (β_ (ᘁA : C) W).hom ≫
            (B ◁ (β_ A (ᘁB : C)).inv) ▷ (W ⊗ (ᘁA : C))) ⊗≫
          (β_ A B).inv ▷ (((ᘁB : C) ⊗ W) ⊗ (ᘁA : C)) ⊗≫ A ◁ B ◁ (MB ▷ (ᘁA : C)) ⊗≫
          (A ⊗ (B ⊗ (ᘁB : C))) ◁ ((β_ (ᘁA : C) W).inv ≫ MA) ⊗≫
          ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) ▷ W := by
        rw [whisker_exchange]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ (β_ A (ᘁB : C)).inv ▷ ((ᘁA : C) ⊗ W) ⊗≫
          (((B ⊗ A) ⊗ (ᘁB : C)) ◁ (β_ (ᘁA : C) W).hom ≫
            ((β_ A B).inv ▷ (ᘁB : C)) ▷ (W ⊗ (ᘁA : C))) ⊗≫
          A ◁ B ◁ (MB ▷ (ᘁA : C)) ⊗≫
          (A ⊗ (B ⊗ (ᘁB : C))) ◁ ((β_ (ᘁA : C) W).inv ≫ MA) ⊗≫
          ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) ▷ W := by
        rw [whisker_exchange]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ A (B ⊗ (ᘁB : C))).inv ▷ ((ᘁA : C) ⊗ W) ⊗≫
          A ◁ B ◁ (((ᘁB : C) ◁ (β_ (ᘁA : C) W).hom) ⊗≫ (β_ (ᘁB : C) W).hom ▷ (ᘁA : C) ⊗≫
            ((β_ W (ᘁB : C)).hom ▷ (ᘁA : C)) ⊗≫ (ᘁB : C) ◁ ((β_ W (ᘁA : C)).hom)) ⊗≫
          ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) ▷ W := by
        rw [whisker_exchange, hMA, hMB, Iso.inv_hom_id_assoc, braiding_tensor_right_inv]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ A (B ⊗ (ᘁB : C))).inv ▷ ((ᘁA : C) ⊗ W) ⊗≫
          (A ⊗ B) ◁ ((((β_ ((ᘁB : C) ⊗ (ᘁA : C)) W).hom ≫ (β_ W ((ᘁB : C) ⊗ (ᘁA : C))).hom)) ≫
            (leftDualTensorIso A B).inv ▷ W) ⊗≫ i (A ⊗ B) ▷ W := by
        rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ A (B ⊗ (ᘁB : C))).inv ▷ ((ᘁA : C) ⊗ W) ⊗≫
          ((A ⊗ B) ◁ (leftDualTensorIso A B).inv) ▷ W ⊗≫
          (A ⊗ B) ◁ ((β_ (ᘁ(A ⊗ B) : C) W).hom ≫ (β_ W (ᘁ(A ⊗ B) : C)).hom) ⊗≫
            i (A ⊗ B) ▷ W := by
        rw [Category.assoc, ← braiding_naturality_right, ← braiding_naturality_left_assoc]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ A (B ⊗ (ᘁB : C))).inv ▷ (ᘁA : C) ⊗≫
            (A ⊗ B) ◁ (leftDualTensorIso A B).inv) ▷ W ⊗≫
          (i (A ⊗ B) ▷ W ≫ R) := by
        rw [hM]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ ((i B ⊗ₘ i A) ≫ (β_ F F).inv ≫ m) ▷ W ⊗≫ R := by
        rw [leg_revMul' hm]
        simp only [monoidalComp]; monoidal
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def']
        simp only [monoidalComp]; monoidal

/-- **The slide on the right.** -/
theorem loop_slide_right {W : C} {R : F ⊗ W ≅ F ⊗ W}
    (hR : ∀ X : C, i X ▷ W ≫ R.hom =
      𝟙 _ ⊗≫ X ◁ ((β_ (ᘁX : C) W).hom ≫ (β_ W (ᘁX : C)).hom) ⊗≫ i X ▷ W)
    {e : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F} (hΛ : (λ_ F).inv ≫ Λ ▷ F ≫ m = e ≫ Λ) (u : 𝟙_ C ⟶ F) :
    ((λ_ W).inv ≫ Λ ▷ W ≫ R.hom) ≫ insert m u ▷ W =
      ((λ_ W).inv ≫ u ▷ W ≫ R.inv ≫ e ▷ W ≫ (λ_ W).hom) ≫ (λ_ W).inv ≫ Λ ▷ W ≫ R.hom := by
  have hrev : (λ_ F).inv ≫ u ▷ F ≫ (β_ F F).inv ≫ m = insert m u := by
    rw [insert, braiding_inv_naturality_left_assoc, braiding_inv_tensorUnit_right]
    simp
  have hint : (ρ_ F).inv ≫ F ◁ Λ ≫ (β_ F F).inv ≫ m = e ≫ Λ := by
    rw [← hΛ, braiding_inv_naturality_right_assoc, braiding_inv_tensorUnit_left]
    simp
  have hmove : F ◁ R.hom ≫ (α_ F F W).inv ≫ ((β_ F F).inv ≫ m) ▷ W =
      (F ◁ (β_ F W).hom ≫ (α_ F W F).inv ≫ R.inv ▷ F ≫ (α_ F W F).hom ≫ F ◁ (β_ F W).inv) ≫
        (α_ F F W).inv ≫ ((β_ F F).inv ≫ m) ▷ W ≫ R.hom := by
    rw [← monodromy_revMul_right hi hm hR]
    simp
  calc ((λ_ W).inv ≫ Λ ▷ W ≫ R.hom) ≫ insert m u ▷ W
      = 𝟙 _ ⊗≫ Λ ▷ W ⊗≫ (𝟙_ C ◁ R.hom ≫ u ▷ (F ⊗ W)) ≫ (α_ F F W).inv ≫
          ((β_ F F).inv ≫ m) ▷ W := by
        rw [← hrev]; simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (Λ ▷ W) ≫ u ▷ (F ⊗ W)) ≫ (F ◁ R.hom ≫ (α_ F F W).inv ≫
          ((β_ F F).inv ≫ m) ▷ W) := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ u ▷ W ⊗≫ (F ◁ (Λ ▷ W ≫ (β_ F W).hom)) ≫ (α_ F W F).inv ≫ R.inv ▷ F ≫
          (α_ F W F).hom ≫ F ◁ (β_ F W).inv ≫ (α_ F F W).inv ≫
          ((β_ F F).inv ≫ m) ▷ W ≫ R.hom := by
        rw [hmove, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ u ▷ W ⊗≫ (((F ⊗ W) ◁ Λ) ≫ R.inv ▷ F) ≫
          (α_ F W F).hom ≫ F ◁ (β_ F W).inv ≫ (α_ F F W).inv ≫
          ((β_ F F).inv ≫ m) ▷ W ≫ R.hom := by
        rw [braiding_naturality_left, braiding_tensorUnit_left]; monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ W ≫ R.inv) ⊗≫ F ◁ (W ◁ Λ ≫ (β_ F W).inv) ≫ (α_ F F W).inv ≫
          ((β_ F F).inv ≫ m) ▷ W ≫ R.hom := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ W ≫ R.inv) ⊗≫ ((ρ_ F).inv ≫ F ◁ Λ ≫ (β_ F F).inv ≫ m) ▷ W ≫ R.hom := by
        rw [braiding_inv_naturality_right, braiding_inv_tensorUnit_left]; monoidal
    _ = _ := by
        rw [hint]; simp only [monoidalComp]; monoidal

end

end Lyubashenko.MappingClass
