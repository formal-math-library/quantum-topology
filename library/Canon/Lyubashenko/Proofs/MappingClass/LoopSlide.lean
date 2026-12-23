/-
A loop coloured by the integral slides over another.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Insertion
import Canon.TensorCat.Ribbon

/-!
# The slide of a loop

For an object `W` the monodromy of `W` with the first strand of a product of two legs is the
monodromy with the first, after that with the second carried past the first. So a loop round `W`,
inserted into a second loop round `W`, leaves a loop round `W` alone, whose value is a kink of `W`
when it carries the integral with framing `-1`.

## Main results

* `Lyubashenko.MappingClass.loop_slide`: the slide.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {m : F ⊗ F ⟶ F}

omit [RigidCategory C] in
/-- A crossing moved along the strand of the second leg. -/
theorem skip_core {W P V : C} (f : W ⊗ P ⟶ W ⊗ P) :
    𝟙 _ ⊗≫ (β_ W V).hom ▷ P ⊗≫ V ◁ f ⊗≫ (β_ W V).inv ▷ P ⊗≫ W ◁ (β_ P V).inv ⊗≫
        𝟙 ((W ⊗ P) ⊗ V) =
      𝟙 ((W ⊗ V) ⊗ P) ⊗≫ W ◁ (β_ P V).inv ⊗≫ f ▷ V := by
  have h : V ◁ f ⊗≫ (β_ W V).inv ▷ P ⊗≫ W ◁ (β_ P V).inv ⊗≫ 𝟙 ((W ⊗ P) ⊗ V) =
      (β_ (W ⊗ P) V).inv ≫ f ▷ V := by
    rw [← braiding_inv_naturality_right, braiding_tensor_left_inv]
    monoidal
  calc _ = 𝟙 _ ⊗≫ (β_ W V).hom ▷ P ⊗≫ (V ◁ f ⊗≫ (β_ W V).inv ▷ P ⊗≫ W ◁ (β_ P V).inv ⊗≫
        𝟙 ((W ⊗ P) ⊗ V)) := by monoidal
    _ = 𝟙 _ ⊗≫ ((β_ W V).hom ≫ (β_ W V).inv) ▷ P ⊗≫ W ◁ (β_ P V).inv ⊗≫ f ▷ V := by
        rw [h, braiding_tensor_left_inv]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

section

variable (hi : IsLegFamily i) (hm : IsLegMul i m)
include hm

/-- The reversed product of two legs. -/
theorem leg_revMul (A B : C) :
    (i A ⊗ₘ i B) ≫ (β_ F F).inv ≫ m =
      𝟙 _ ⊗≫ A ◁ (β_ (B ⊗ (ᘁB : C)) (ᘁA : C)).inv ⊗≫
        (A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B) := by
  rw [braiding_inv_naturality_assoc, hm.right, dualCoendBraidML, braiding_tensor_right_inv]
  simp only [Category.assoc]
  calc _ = 𝟙 _ ⊗≫ A ◁ (β_ (B ⊗ (ᘁB : C)) (ᘁA : C)).inv ⊗≫
        ((β_ (B ⊗ (ᘁB : C)) A).inv ≫ (β_ (B ⊗ (ᘁB : C)) A).hom) ▷ (ᘁA : C) ⊗≫
        (A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B) := by
        simp only [monoidalComp]
        monoidal
    _ = _ := by
        rw [Iso.inv_hom_id]
        simp only [monoidalComp]
        monoidal

include hi

/-- The monodromy with a product is that with the second factor carried past the first, followed
by that with the first. -/
theorem monodromy_revMul {W : C} {L : W ⊗ F ⟶ W ⊗ F}
    (hM : ∀ X : C, W ◁ i X ≫ L =
      𝟙 _ ⊗≫ ((β_ W X).hom ≫ (β_ X W).hom) ▷ (ᘁX : C) ⊗≫ W ◁ i X) :
    ((β_ W F).hom ▷ F ≫ (α_ F W F).hom ≫ F ◁ L ≫ (α_ F W F).inv ≫ (β_ W F).inv ▷ F) ≫ L ▷ F ≫
        (α_ W F F).hom ≫ W ◁ ((β_ F F).inv ≫ m) =
      (α_ W F F).hom ≫ W ◁ ((β_ F F).inv ≫ m) ≫ L := by
  refine hi.middle_hom_ext fun A => hi.left_hom_ext fun B => ?_
  set P := B ⊗ (ᘁB : C)
  set MA := (β_ W A).hom ≫ (β_ A W).hom with hMA
  set MB := ((β_ W B).hom ≫ (β_ B W).hom) ▷ (ᘁB : C) with hMB
  calc _ = 𝟙 _ ⊗≫ (β_ W (A ⊗ (ᘁA : C))).hom ▷ P ⊗≫
        ((A ⊗ (ᘁA : C)) ◁ (W ◁ i B ≫ L)) ⊗≫
        (β_ W (A ⊗ (ᘁA : C))).inv ▷ F ⊗≫
        (W ◁ i A ≫ L) ▷ F ⊗≫ W ◁ ((β_ F F).inv ≫ m) := by
        have e : (W ⊗ (A ⊗ (ᘁA : C))) ◁ i B ≫ (W ◁ i A) ▷ F ≫ (β_ W F).hom ▷ F ≫
            (α_ F W F).hom ≫ F ◁ L ≫ (α_ F W F).inv ≫
            (β_ W F).inv ▷ F =
          𝟙 _ ⊗≫ (β_ W (A ⊗ (ᘁA : C))).hom ▷ P ⊗≫
            ((A ⊗ (ᘁA : C)) ◁ (W ◁ i B ≫ L)) ⊗≫
            (β_ W (A ⊗ (ᘁA : C))).inv ▷ F ≫ (W ◁ i A) ▷ F := by
          rw [← comp_whiskerRight_assoc (W ◁ i A), braiding_naturality_right,
            comp_whiskerRight_assoc, associator_naturality_left_assoc,
            ← whisker_exchange_assoc (i A), associator_inv_naturality_left_assoc,
            ← comp_whiskerRight, braiding_inv_naturality_left, comp_whiskerRight,
            whisker_exchange_assoc]
          monoidal
        simp only [Category.assoc] at e ⊢
        rw [reassoc_of% e]
        simp only [monoidalComp, Category.assoc, comp_whiskerRight]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ W A).hom ▷ ((ᘁA : C) ⊗ P)) ⊗≫
          A ◁ (𝟙 ((W ⊗ (ᘁA : C)) ⊗ P) ⊗≫ (β_ W (ᘁA : C)).hom ▷ P ⊗≫
            (ᘁA : C) ◁ (𝟙 (W ⊗ P) ⊗≫ MB ⊗≫ 𝟙 (W ⊗ P)) ⊗≫
            (β_ W (ᘁA : C)).inv ▷ P ⊗≫ 𝟙 ((W ⊗ (ᘁA : C)) ⊗ P)) ⊗≫
          (β_ W A).inv ▷ ((ᘁA : C) ⊗ P) ⊗≫ MA ▷ ((ᘁA : C) ⊗ P) ⊗≫
          W ◁ ((i A ⊗ₘ i B) ≫ (β_ F F).inv ≫ m) := by
        rw [hM, hM, braiding_tensor_right_hom, braiding_tensor_right_inv]
        simp only [monoidalComp, MonoidalCategory.tensorHom_def, hMA, hMB]
        calc _ = 𝟙 _ ⊗≫ ((β_ W A).hom ▷ ((ᘁA : C) ⊗ P)) ⊗≫
              A ◁ ((β_ W (ᘁA : C)).hom ▷ P) ⊗≫ (A ⊗ (ᘁA : C)) ◁ MB ⊗≫
              ((A ⊗ (ᘁA : C)) ⊗ W) ◁ i B ⊗≫
              A ◁ ((β_ W (ᘁA : C)).inv ▷ F) ⊗≫ (β_ W A).inv ▷ ((ᘁA : C) ⊗ F) ⊗≫
              (MA ▷ (ᘁA : C)) ▷ F ⊗≫ (W ◁ i A) ▷ F ⊗≫ W ◁ ((β_ F F).inv ≫ m) := by
              simp only [monoidalComp, hMA, hMB]
              monoidal
          _ = 𝟙 _ ⊗≫ ((β_ W A).hom ▷ ((ᘁA : C) ⊗ P)) ⊗≫
              A ◁ ((β_ W (ᘁA : C)).hom ▷ P) ⊗≫ (A ⊗ (ᘁA : C)) ◁ MB ⊗≫
              ((A ⊗ ((ᘁA : C) ⊗ W)) ◁ i B ≫
                (A ◁ (β_ W (ᘁA : C)).inv) ▷ F) ⊗≫ (β_ W A).inv ▷ ((ᘁA : C) ⊗ F) ⊗≫
              (MA ▷ (ᘁA : C)) ▷ F ⊗≫ (W ◁ i A) ▷ F ⊗≫ W ◁ ((β_ F F).inv ≫ m) := by
              monoidal
          _ = 𝟙 _ ⊗≫ ((β_ W A).hom ▷ ((ᘁA : C) ⊗ P)) ⊗≫
              A ◁ ((β_ W (ᘁA : C)).hom ▷ P) ⊗≫ (A ⊗ (ᘁA : C)) ◁ MB ⊗≫
              A ◁ ((β_ W (ᘁA : C)).inv ▷ P) ⊗≫
              (((A ⊗ W) ⊗ (ᘁA : C)) ◁ i B ≫ ((β_ W A).inv ▷ (ᘁA : C)) ▷ F) ⊗≫
              (MA ▷ (ᘁA : C)) ▷ F ⊗≫ (W ◁ i A) ▷ F ⊗≫ W ◁ ((β_ F F).inv ≫ m) := by
              rw [whisker_exchange]; monoidal
          _ = 𝟙 _ ⊗≫ ((β_ W A).hom ▷ ((ᘁA : C) ⊗ P)) ⊗≫
              A ◁ ((β_ W (ᘁA : C)).hom ▷ P) ⊗≫ (A ⊗ (ᘁA : C)) ◁ MB ⊗≫
              A ◁ ((β_ W (ᘁA : C)).inv ▷ P) ⊗≫
              ((β_ W A).inv ▷ (ᘁA : C)) ▷ P ⊗≫
              (((W ⊗ A) ⊗ (ᘁA : C)) ◁ i B ≫ (MA ▷ (ᘁA : C)) ▷ F) ⊗≫ (W ◁ i A) ▷ F ⊗≫
              W ◁ ((β_ F F).inv ≫ m) := by
              rw [whisker_exchange]; monoidal
          _ = 𝟙 _ ⊗≫ ((β_ W A).hom ▷ ((ᘁA : C) ⊗ P)) ⊗≫
              A ◁ ((β_ W (ᘁA : C)).hom ▷ P) ⊗≫ (A ⊗ (ᘁA : C)) ◁ MB ⊗≫
              A ◁ ((β_ W (ᘁA : C)).inv ▷ P) ⊗≫
              ((β_ W A).inv ▷ (ᘁA : C)) ▷ P ⊗≫ (MA ▷ (ᘁA : C)) ▷ P ⊗≫
              ((W ⊗ (A ⊗ (ᘁA : C))) ◁ i B ≫ (W ◁ i A) ▷ F) ⊗≫
              W ◁ ((β_ F F).inv ≫ m) := by
              rw [whisker_exchange]; monoidal
          _ = _ := by
              rw [whisker_exchange]
              simp only [monoidalComp, hMA, hMB]
              monoidal
    _ = 𝟙 _ ⊗≫ ((β_ W A).hom ▷ ((ᘁA : C) ⊗ P)) ⊗≫
          A ◁ (𝟙 ((W ⊗ (ᘁA : C)) ⊗ P) ⊗≫ (β_ W (ᘁA : C)).hom ▷ P ⊗≫
            (ᘁA : C) ◁ (𝟙 (W ⊗ P) ⊗≫ MB ⊗≫ 𝟙 (W ⊗ P)) ⊗≫
            (β_ W (ᘁA : C)).inv ▷ P ⊗≫ 𝟙 ((W ⊗ (ᘁA : C)) ⊗ P)) ⊗≫
          (β_ W A).inv ▷ ((ᘁA : C) ⊗ P) ⊗≫
          (MA ▷ ((ᘁA : C) ⊗ P) ≫ (W ⊗ A) ◁ (β_ P (ᘁA : C)).inv) ⊗≫
          W ◁ ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) := by
        rw [leg_revMul hm]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ W A).hom ▷ ((ᘁA : C) ⊗ P)) ⊗≫
          A ◁ (𝟙 ((W ⊗ (ᘁA : C)) ⊗ P) ⊗≫ (β_ W (ᘁA : C)).hom ▷ P ⊗≫
            (ᘁA : C) ◁ (𝟙 (W ⊗ P) ⊗≫ MB ⊗≫ 𝟙 (W ⊗ P)) ⊗≫
            (β_ W (ᘁA : C)).inv ▷ P ⊗≫ 𝟙 ((W ⊗ (ᘁA : C)) ⊗ P)) ⊗≫
          ((β_ W A).inv ▷ ((ᘁA : C) ⊗ P) ≫ (W ⊗ A) ◁ (β_ P (ᘁA : C)).inv) ⊗≫
          MA ▷ (P ⊗ (ᘁA : C)) ⊗≫
          W ◁ ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ W A).hom ▷ ((ᘁA : C) ⊗ P)) ⊗≫
          A ◁ (𝟙 ((W ⊗ (ᘁA : C)) ⊗ P) ⊗≫ (β_ W (ᘁA : C)).hom ▷ P ⊗≫
            (ᘁA : C) ◁ (𝟙 (W ⊗ P) ⊗≫ MB ⊗≫ 𝟙 (W ⊗ P)) ⊗≫
            (β_ W (ᘁA : C)).inv ▷ P ⊗≫ W ◁ (β_ P (ᘁA : C)).inv ⊗≫ 𝟙 ((W ⊗ P) ⊗ (ᘁA : C))) ⊗≫
          (β_ W A).inv ▷ (P ⊗ (ᘁA : C)) ⊗≫ MA ▷ (P ⊗ (ᘁA : C)) ⊗≫
          W ◁ ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ W A).hom ▷ ((ᘁA : C) ⊗ P) ≫ (A ⊗ W) ◁ (β_ P (ᘁA : C)).inv) ⊗≫
          A ◁ ((β_ W B).hom ≫ (β_ B W).hom) ▷ (ᘁB : C) ▷ (ᘁA : C) ⊗≫
          ((β_ W A).inv ≫ MA) ▷ (P ⊗ (ᘁA : C)) ⊗≫
          W ◁ ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) := by
        rw [skip_core]
        simp only [monoidalComp, hMB]
        monoidal
    _ = 𝟙 _ ⊗≫ W ◁ A ◁ (β_ P (ᘁA : C)).inv ⊗≫
          ((β_ W A).hom ▷ B ⊗≫ A ◁ ((β_ W B).hom ≫ (β_ B W).hom) ⊗≫
            (β_ A W).hom ▷ B) ▷ ((ᘁB : C) ⊗ (ᘁA : C)) ⊗≫
          W ◁ ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B)) := by
        rw [← whisker_exchange, hMA, Iso.inv_hom_id_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ W ◁ A ◁ (β_ P (ᘁA : C)).inv ⊗≫
          (((β_ W (A ⊗ B)).hom ≫ (β_ (A ⊗ B) W).hom) ▷ ((ᘁB : C) ⊗ (ᘁA : C)) ≫
            ((W ⊗ (A ⊗ B))) ◁ (leftDualTensorIso A B).inv) ⊗≫ W ◁ i (A ⊗ B) := by
        rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (𝟙 ((A ⊗ (ᘁA : C)) ⊗ P) ⊗≫ A ◁ (β_ P (ᘁA : C)).inv ⊗≫
          (A ⊗ B) ◁ (leftDualTensorIso A B).inv) ⊗≫
          (((β_ W (A ⊗ B)).hom ≫ (β_ (A ⊗ B) W).hom) ▷ (ᘁ(A ⊗ B) : C)) ⊗≫ W ◁ i (A ⊗ B) := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (𝟙 ((A ⊗ (ᘁA : C)) ⊗ P) ⊗≫ A ◁ (β_ P (ᘁA : C)).inv ⊗≫
          (A ⊗ B) ◁ (leftDualTensorIso A B).inv) ≫
          (W ◁ i (A ⊗ B) ≫ L) := by
        rw [hM]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ ((i A ⊗ₘ i B) ≫ (β_ F F).inv ≫ m) ≫
          L := by
        rw [leg_revMul hm]
        simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
    _ = _ := by
        simp only [monoidalComp, MonoidalCategory.tensorHom_def']
        monoidal

/-- **The slide.** A loop round `W` inserted into an integral loop round `W` becomes a kink of
`W`. -/
theorem loop_slide {W : C} {L : W ⊗ F ≅ W ⊗ F}
    (hL : ∀ X : C, W ◁ i X ≫ L.hom =
      𝟙 _ ⊗≫ ((β_ W X).hom ≫ (β_ X W).hom) ▷ (ᘁX : C) ⊗≫ W ◁ i X)
    {e : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F} (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) (u : 𝟙_ C ⟶ F) :
    ((ρ_ W).inv ≫ W ◁ Λ ≫ L.hom) ≫ W ◁ insert m u =
      ((ρ_ W).inv ≫ W ◁ u ≫ L.inv ≫ W ◁ e ≫ (ρ_ W).hom) ≫ (ρ_ W).inv ≫ W ◁ Λ ≫ L.hom := by
  have hrev : (ρ_ F).inv ≫ F ◁ u ≫ (β_ F F).inv ≫ m = insert m u := by
    rw [insert_eq_left hi hm, braiding_inv_naturality_right_assoc, braiding_inv_tensorUnit_left]
    simp
  have hint : (λ_ F).inv ≫ Λ ▷ F ≫ (β_ F F).inv ≫ m = e ≫ Λ := by
    rw [← hΛ, braiding_inv_naturality_left_assoc, braiding_inv_tensorUnit_right]
    simp
  have hmove : L.hom ▷ F ≫ (α_ W F F).hom ≫ W ◁ ((β_ F F).inv ≫ m) =
      ((β_ W F).hom ▷ F ≫ (α_ F W F).hom ≫ F ◁ L.inv ≫ (α_ F W F).inv ≫ (β_ W F).inv ▷ F) ≫
        (α_ W F F).hom ≫ W ◁ ((β_ F F).inv ≫ m) ≫ L.hom := by
    rw [← monodromy_revMul hi hm hL]
    simp
  calc ((ρ_ W).inv ≫ W ◁ Λ ≫ L.hom) ≫ W ◁ insert m u
      = 𝟙 _ ⊗≫ W ◁ Λ ⊗≫ ((L.hom ▷ 𝟙_ C) ≫ (W ⊗ F) ◁ u) ≫ (α_ W F F).hom ≫
          W ◁ ((β_ F F).inv ≫ m) := by
        rw [← hrev]; simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ (W ◁ Λ) ▷ 𝟙_ C ≫ (W ⊗ F) ◁ u ≫ (L.hom ▷ F ≫ (α_ W F F).hom ≫
          W ◁ ((β_ F F).inv ≫ m)) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ u ⊗≫ ((W ◁ Λ ≫ (β_ W F).hom) ▷ F) ≫ (α_ F W F).hom ≫ F ◁ L.inv ≫
          (α_ F W F).inv ≫ (β_ W F).inv ▷ F ≫ (α_ W F F).hom ≫
          W ◁ ((β_ F F).inv ≫ m) ≫ L.hom := by
        rw [hmove, ← whisker_exchange_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ u ⊗≫ ((Λ ▷ (W ⊗ F)) ≫ F ◁ L.inv) ≫
          (α_ F W F).inv ≫ (β_ W F).inv ▷ F ≫ (α_ W F F).hom ≫
          W ◁ ((β_ F F).inv ≫ m) ≫ L.hom := by
        rw [braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = 𝟙 _ ⊗≫ (W ◁ u ≫ L.inv) ⊗≫ ((Λ ▷ W ≫ (β_ W F).inv) ▷ F) ≫ (α_ W F F).hom ≫
          W ◁ ((β_ F F).inv ≫ m) ≫ L.hom := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (W ◁ u ≫ L.inv) ⊗≫ W ◁ ((λ_ F).inv ≫ Λ ▷ F ≫ (β_ F F).inv ≫ m) ≫ L.hom := by
        rw [braiding_inv_naturality_left, braiding_inv_tensorUnit_right]; monoidal
    _ = _ := by
        rw [hint]; simp only [monoidalComp]; monoidal

end

end Lyubashenko.MappingClass
