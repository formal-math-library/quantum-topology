/-
The coend of `X* ⊗ X` obtained from the coend of `X ⊗ X*`.
-/
import Canon.Lemmas.TensorCat.CoendPairing
import Canon.Lemmas.TensorCat.DualCoend
import Canon.TensorCat.CoendPairing

/-!
# From the coend of `X ⊗ ᘁX` to the coend of `Xᘁ ⊗ X`

In a category with both duals the substitution `X ↦ Xᘁ` turns the coend of `X ⊗ ᘁX`, with
legs `i`, into the coend of `Xᘁ ⊗ X`, and the pairing of the one into that of the other.  The
chosen duals are spelled out below: Mathlib would otherwise read `ᘁ(Xᘁ)` as `X` itself.

* `TensorCat.toLeftDualRightDual X`, `TensorCat.toRightDualLeftDual X`: the comparisons
  `X ⟶ ᘁ(Xᘁ)` and `X ⟶ (ᘁX)ᘁ`.
* `TensorCat.IsDualCoend.rightCoendLeg_universal`: the legs `rightCoendLeg i` are dinatural and
  universal.
* `TensorCat.rightLinkedEvaluation_eq`: the evaluations of `X* ⊗ X` and `Y* ⊗ Y` linked by the
  double braiding correspond to those of `TensorCat.coendPairingTangle`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory
open CategoryTheory.LeftRigidCategory (leftDual)
open CategoryTheory.RightRigidCategory (rightDual)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism into a left dual is determined by the evaluation. -/
theorem eq_of_whiskerLeft_comp_evaluation {A W Y : C} [ExactPairing W Y] {h h' : A ⟶ W}
    (e : Y ◁ h ≫ ε_ W Y = Y ◁ h' ≫ ε_ W Y) : h = h' := by
  let : HasLeftDual Y := ⟨W⟩
  have h₁ := tensorLeftHomEquiv_whiskerLeft_comp_evaluation (C := C) (Z := Y) h
  have h₂ := tensorLeftHomEquiv_whiskerLeft_comp_evaluation (C := C) (Z := Y) h'
  exact (cancel_mono _).1
    (h₁.symm.trans ((congrArg (tensorLeftHomEquiv A W Y (𝟙_ C)) e).trans h₂))

/-- A morphism into a right dual is determined by the evaluation. -/
theorem eq_of_whiskerRight_comp_evaluation {A X Y : C} [ExactPairing X Y] {h h' : A ⟶ Y}
    (e : h ▷ X ≫ ε_ X Y = h' ▷ X ≫ ε_ X Y) : h = h' := by
  let : HasRightDual X := ⟨Y⟩
  have h₁ := tensorRightHomEquiv_whiskerRight_comp_evaluation (C := C) (X := X) h
  have h₂ := tensorRightHomEquiv_whiskerRight_comp_evaluation (C := C) (X := X) h'
  exact (cancel_mono _).1
    (h₁.symm.trans ((congrArg (tensorRightHomEquiv A X Y (𝟙_ C)) e).trans h₂))

variable [RightRigidCategory C] [LeftRigidCategory C]

/-- The comparison `X ⟶ ᘁ(Xᘁ)` of two left duals of `Xᘁ`. -/
def toLeftDualRightDual (X : C) : X ⟶ (leftDual (rightDual X).rightDual).leftDual :=
  @leftAdjointMate C _ _ (rightDual X).rightDual (rightDual X).rightDual (leftDual _) ⟨X⟩ (𝟙 _)

/-- The comparison `X ⟶ (ᘁX)ᘁ` of two right duals of `ᘁX`. -/
def toRightDualLeftDual (X : C) : X ⟶ (rightDual (leftDual X).leftDual).rightDual :=
  @rightAdjointMate C _ _ (leftDual X).leftDual (leftDual X).leftDual (rightDual _) ⟨X⟩ (𝟙 _)

/-- The comparison `X ⟶ ᘁ(Xᘁ)` carries one evaluation to the other. -/
@[reassoc]
theorem whiskerLeft_toLeftDualRightDual_comp_evaluation (X : C) :
    (rightDual X).rightDual ◁ toLeftDualRightDual X ≫
        @ExactPairing.evaluation C _ _ _ _ (leftDual (rightDual X).rightDual).exact =
      @ExactPairing.evaluation C _ _ X _ (rightDual X).exact :=
  (@leftAdjointMate_comp_evaluation C _ _ (rightDual X).rightDual (rightDual X).rightDual
    (leftDual _) ⟨X⟩ (𝟙 _)).trans (by rw [id_whiskerRight, Category.id_comp]; rfl)

/-- The comparison `X ⟶ (ᘁX)ᘁ` carries one evaluation to the other. -/
@[reassoc]
theorem toRightDualLeftDual_whiskerRight_comp_evaluation (X : C) :
    toRightDualLeftDual X ▷ (leftDual X).leftDual ≫
        @ExactPairing.evaluation C _ _ _ _ (rightDual (leftDual X).leftDual).exact =
      @ExactPairing.evaluation C _ _ _ X (leftDual X).exact :=
  (@rightAdjointMate_comp_evaluation C _ _ (leftDual X).leftDual (leftDual X).leftDual
    (rightDual _) ⟨X⟩ (𝟙 _)).trans
      (by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; rfl)

/-- The comparison `X ⟶ ᘁ(Xᘁ)` is natural. -/
theorem comp_toLeftDualRightDual {X Y : C} (f : X ⟶ Y) :
    toLeftDualRightDual X ≫ @leftAdjointMate C _ _ _ _ (leftDual _) (leftDual _)
        (@rightAdjointMate C _ _ X Y (rightDual _) (rightDual _) f) =
      f ≫ toLeftDualRightDual Y := by
  refine @eq_of_whiskerLeft_comp_evaluation C _ _ _ _ (rightDual Y).rightDual (leftDual _).exact
    _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    @leftAdjointMate_comp_evaluation C _ _ (rightDual Y).rightDual (rightDual X).rightDual
      (leftDual _) (leftDual _) _,
    whisker_exchange_assoc, whiskerLeft_toLeftDualRightDual_comp_evaluation,
    rightAdjointMate_comp_evaluation, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_toLeftDualRightDual_comp_evaluation]

/-- The comparison `X ⟶ (ᘁX)ᘁ` is natural. -/
theorem comp_toRightDualLeftDual {X Y : C} (f : X ⟶ Y) :
    toRightDualLeftDual X ≫ @rightAdjointMate C _ _ _ _ (rightDual _) (rightDual _)
        (@leftAdjointMate C _ _ X Y (leftDual _) (leftDual _) f) =
      f ≫ toRightDualLeftDual Y := by
  refine @eq_of_whiskerRight_comp_evaluation C _ _ _ (leftDual Y).leftDual _ (rightDual _).exact
    _ _ ?_
  rw [comp_whiskerRight, Category.assoc,
    @rightAdjointMate_comp_evaluation C _ _ (leftDual Y).leftDual (leftDual X).leftDual
      (rightDual _) (rightDual _) _,
    ← whisker_exchange_assoc, toRightDualLeftDual_whiskerRight_comp_evaluation,
    leftAdjointMate_comp_evaluation, comp_whiskerRight, Category.assoc,
    toRightDualLeftDual_whiskerRight_comp_evaluation]

/-- On a right dual the two comparisons are inverse: first triangle. -/
theorem toRightDualLeftDual_rightDual (X : C) :
    toRightDualLeftDual (rightDual X).rightDual ≫ @rightAdjointMate C _ _ X _ (rightDual _)
        (rightDual (leftDual (rightDual X).rightDual).leftDual) (toLeftDualRightDual X) =
      𝟙 _ := by
  refine @eq_of_whiskerRight_comp_evaluation C _ _ _ X _ (rightDual _).exact _ _ ?_
  rw [comp_whiskerRight, Category.assoc,
    @rightAdjointMate_comp_evaluation C _ _ X (leftDual (rightDual X).rightDual).leftDual
      (rightDual _) (rightDual _) _,
    ← whisker_exchange_assoc, toRightDualLeftDual_whiskerRight_comp_evaluation,
    whiskerLeft_toLeftDualRightDual_comp_evaluation, id_whiskerRight, Category.id_comp]

/-- On a left dual the two comparisons are inverse: second triangle. -/
theorem toLeftDualRightDual_leftDual (L : C) :
    toLeftDualRightDual (leftDual L).leftDual ≫ @leftAdjointMate C _ _ L _ (leftDual _)
        (leftDual (rightDual (leftDual L).leftDual).rightDual) (toRightDualLeftDual L) =
      𝟙 _ := by
  refine @eq_of_whiskerLeft_comp_evaluation C _ _ _ _ L (leftDual _).exact _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    @leftAdjointMate_comp_evaluation C _ _ L (rightDual (leftDual L).leftDual).rightDual
      (leftDual _) (leftDual _) _,
    whisker_exchange_assoc, whiskerLeft_toLeftDualRightDual_comp_evaluation,
    toRightDualLeftDual_whiskerRight_comp_evaluation, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The legs `Xᘁ ⊗ X ≅ Xᘁ ⊗ ᘁ(Xᘁ) ⟶ F`. -/
def rightCoendLeg {F : C} (i : ∀ X : C, X ⊗ (leftDual X).leftDual ⟶ F) (X : C) :
    (rightDual X).rightDual ⊗ X ⟶ F :=
  (rightDual X).rightDual ◁ toLeftDualRightDual X ≫ i (rightDual X).rightDual

/-- The substitution `X ↦ Xᘁ` turns the coend of `X ⊗ ᘁX` into that of `Xᘁ ⊗ X`. -/
theorem IsDualCoend.rightCoendLeg_universal {F : C}
    {i : ∀ X : C, X ⊗ (leftDual X).leftDual ⟶ F} (h : IsDualCoend (𝟭 C) F i) :
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y),
        @rightAdjointMate C _ _ X Y (rightDual _) (rightDual _) f ▷ X ≫ rightCoendLeg i X =
          (rightDual Y).rightDual ◁ f ≫ rightCoendLeg i Y) ∧
      ∀ ⦃Z : C⦄ (g : ∀ X : C, (rightDual X).rightDual ⊗ X ⟶ Z),
        (∀ ⦃X Y : C⦄ (f : X ⟶ Y),
          @rightAdjointMate C _ _ X Y (rightDual _) (rightDual _) f ▷ X ≫ g X =
            (rightDual Y).rightDual ◁ f ≫ g Y) →
          ∃! t : F ⟶ Z, ∀ X : C, rightCoendLeg i X ≫ t = g X := by
  have hi : ∀ {A B : C} (f : A ⟶ B), f ▷ (leftDual B).leftDual ≫ i B =
      A ◁ @leftAdjointMate C _ _ A B (leftDual _) (leftDual _) f ≫ i A := fun f => h.1 f
  refine ⟨fun X Y f => ?_, fun Z g hg => ?_⟩
  · rw [rightCoendLeg, rightCoendLeg, ← whisker_exchange_assoc, hi,
      ← MonoidalCategory.whiskerLeft_comp_assoc, comp_toLeftDualRightDual,
      MonoidalCategory.whiskerLeft_comp_assoc]
  · have hd : IsDinaturalDual (𝟭 C)
        (fun L => toRightDualLeftDual L ▷ (leftDual L).leftDual ≫ g (leftDual L).leftDual) := by
      intro A B f
      change f ▷ (leftDual B).leftDual ≫ toRightDualLeftDual B ▷ _ ≫ g _ =
        A ◁ @leftAdjointMate C _ _ A B (leftDual _) (leftDual _) f ≫
          toRightDualLeftDual A ▷ _ ≫ g _
      rw [← comp_whiskerRight_assoc, ← comp_toRightDualLeftDual, comp_whiskerRight_assoc,
        hg (@leftAdjointMate C _ _ A B (leftDual _) (leftDual _) f), whisker_exchange_assoc]
    obtain ⟨t, ht, hu⟩ := h.2 _ hd
    refine ⟨t, fun X => ?_, fun t' ht' => hu t' fun L => ?_⟩
    · have h' : i (rightDual X).rightDual ≫ t =
          toRightDualLeftDual (rightDual X).rightDual ▷ _ ≫ g _ := ht (rightDual X).rightDual
      rw [rightCoendLeg, Category.assoc, h', whisker_exchange_assoc,
        ← hg (toLeftDualRightDual X), ← comp_whiskerRight_assoc,
        toRightDualLeftDual_rightDual, id_whiskerRight, Category.id_comp]
    · change i L ≫ t' = _
      rw [← ht' (leftDual L).leftDual, rightCoendLeg]
      simp only [← Category.assoc]
      congr 1
      rw [← whisker_exchange, Category.assoc, hi, ← MonoidalCategory.whiskerLeft_comp_assoc,
        toLeftDualRightDual_leftDual, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [BraidedCategory C]

omit [RightRigidCategory C] [LeftRigidCategory C] in
/-- The linking of two middle factors is natural in the outer ones of each pair. -/
theorem linkMiddle_naturality {A X X' Z Y Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    ((α_ A X (Z ⊗ Y)).hom ≫ A ◁ ((α_ X Z Y).inv ≫
        ((β_ X Z).hom ≫ (β_ Z X).hom) ▷ Y ≫ (α_ X Z Y).hom) ≫ (α_ A X (Z ⊗ Y)).inv) ≫
        (A ◁ a ⊗ₘ Z ◁ b) =
      (A ◁ a ⊗ₘ Z ◁ b) ≫ (α_ A X' (Z ⊗ Y')).hom ≫ A ◁ ((α_ X' Z Y').inv ≫
        ((β_ X' Z).hom ≫ (β_ Z X').hom) ▷ Y' ≫ (α_ X' Z Y').hom) ≫
          (α_ A X' (Z ⊗ Y')).inv := by
  have key : ((β_ X Z).hom ≫ (β_ Z X).hom) ≫ a ▷ Z =
      a ▷ Z ≫ (β_ X' Z).hom ≫ (β_ Z X').hom := by simp
  have h1 : (A ◁ a ⊗ₘ Z ◁ b) ≫ (α_ A X' (Z ⊗ Y')).hom =
      (α_ A X (Z ⊗ Y)).hom ≫ A ◁ (a ⊗ₘ Z ◁ b) := by
    rw [← id_tensorHom A a, associator_naturality, id_tensorHom]
  have h2 : (α_ A X (Z ⊗ Y)).inv ≫ (A ◁ a ⊗ₘ Z ◁ b) =
      A ◁ (a ⊗ₘ Z ◁ b) ≫ (α_ A X' (Z ⊗ Y')).inv := by
    rw [← id_tensorHom A a, ← associator_inv_naturality, id_tensorHom]
  have h3 : (α_ X Z Y).hom ≫ (a ⊗ₘ Z ◁ b) = ((a ▷ Z) ⊗ₘ b) ≫ (α_ X' Z Y').hom := by
    rw [← id_tensorHom Z b, ← associator_naturality, tensorHom_id]
  have h4 : (a ⊗ₘ Z ◁ b) ≫ (α_ X' Z Y').inv = (α_ X Z Y).inv ≫ ((a ▷ Z) ⊗ₘ b) := by
    rw [← id_tensorHom Z b, associator_inv_naturality, tensorHom_id]
  simp only [Category.assoc]
  rw [reassoc_of% h1, h2, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  congr 3
  simp only [Category.assoc]
  rw [h3, reassoc_of% h4]
  simp only [key, whiskerRight_comp_tensorHom_assoc, ← Category.assoc (α_ X Z Y).inv,
    tensorHom_comp_whiskerRight_assoc]

/-- The two evaluations of `X* ⊗ X` and `Y* ⊗ Y` linked by the double braiding correspond to
those of `coendPairingTangle`. -/
theorem rightLinkedEvaluation_eq (X Y : C) :
    (α_ (rightDual X).rightDual X ((rightDual Y).rightDual ⊗ Y)).hom ≫
      (rightDual X).rightDual ◁ ((α_ X (rightDual Y).rightDual Y).inv ≫
        ((β_ X (rightDual Y).rightDual).hom ≫ (β_ (rightDual Y).rightDual X).hom) ▷ Y ≫
          (α_ X (rightDual Y).rightDual Y).hom) ≫
      (α_ (rightDual X).rightDual X ((rightDual Y).rightDual ⊗ Y)).inv ≫
        (@ExactPairing.evaluation C _ _ X _ (rightDual X).exact ⊗ₘ
          @ExactPairing.evaluation C _ _ Y _ (rightDual Y).exact) ≫ (λ_ (𝟙_ C)).hom =
      ((rightDual X).rightDual ◁ toLeftDualRightDual X ⊗ₘ
          (rightDual Y).rightDual ◁ toLeftDualRightDual Y) ≫
        coendPairingTangle (rightDual X).rightDual (rightDual Y).rightDual := by
  have h := congrArg (fun t => t ≫
      (@ExactPairing.evaluation C _ _ _ _ (leftDual (rightDual X).rightDual).exact ⊗ₘ
        @ExactPairing.evaluation C _ _ _ _ (leftDual (rightDual Y).rightDual).exact) ≫
      (λ_ (𝟙_ C)).hom)
    (linkMiddle_naturality (A := (rightDual X).rightDual) (Z := (rightDual Y).rightDual)
      (toLeftDualRightDual X) (toLeftDualRightDual Y))
  rw [coendPairingTangle, ← whiskerLeft_toLeftDualRightDual_comp_evaluation X,
    ← whiskerLeft_toLeftDualRightDual_comp_evaluation Y,
    ← MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h ⊢
  exact h

end TensorCat
