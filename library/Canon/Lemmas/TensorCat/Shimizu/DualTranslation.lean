/-
Passing between the coend of `X* ⊗ X` and the coend of `X ⊗ X*`.
-/
import Canon.Lemmas.TensorCat.CoendPairing
import Canon.TensorCat.CoendHopfPairing
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The coend of `Xᘁ ⊗ X` and the coend of `X ⊗ ᘁX`

In a category with chosen right and left duals the substitution `X = ᘁY` identifies the coend
`∫ Xᘁ ⊗ X` with the coend `∫ Y ⊗ ᘁY`, as `(ᘁY)ᘁ` is isomorphic to `Y` compatibly with the
evaluations.  In a braided category this identifies the pairings of the two coends: the same
morphism `ω : F ⊗ F ⟶ 𝟙` is the pairing of one and of the other.  So properties of `ω` alone,
like non-degeneracy and weak factorizability, do not depend on the form of the coend.

## Main results

* `TensorCat.IsRightDualCoend.isDualCoend_toLeftCoendLeg`,
  `TensorCat.isRightDualCoend_toRightCoendLeg`: a coend of one form gives one of the other form
  on the same object.
* `TensorCat.isRightCoendPairing_iff_isLeftCoendPairing`: the pairings agree.
* `TensorCat.IsLeftCoendPairing.isRightCoendPairing_toRightCoendLeg`: the converse direction.
* `TensorCat.existsUnique_isLeftCoendPairing`, `TensorCat.existsUnique_isRightCoendPairing`:
  a coend of either form has exactly one pairing.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

section Iso

variable [RightRigidCategory C] [LeftRigidCategory C]

/-- The chosen right dual of the chosen left dual of `Y` is isomorphic to `Y`. -/
def rightDualOfLeftDualIso (Y : C) : ((ᘁY : C)ᘁ : C) ≅ Y :=
  rightDualIso (RightRigidCategory.rightDual (ᘁY : C)).exact (LeftRigidCategory.leftDual Y).exact

/-- The chosen left dual of the chosen right dual of `X` is isomorphic to `X`. -/
def leftDualOfRightDualIso (X : C) : (ᘁ(Xᘁ : C) : C) ≅ X :=
  leftDualIso (LeftRigidCategory.leftDual (Xᘁ : C)).exact (RightRigidCategory.rightDual X).exact

/-- The isomorphism `(ᘁY)ᘁ ≅ Y` carries one evaluation to the other. -/
@[reassoc]
theorem rightDualOfLeftDualIso_hom_whiskerRight_comp_evaluation (Y : C) :
    (rightDualOfLeftDualIso Y).hom ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y =
      ε_ (ᘁY : C) ((ᘁY : C)ᘁ) := by
  have h := @rightAdjointMate_comp_evaluation C _ _ (ᘁY : C) (ᘁY : C)
    ⟨Y⟩ ⟨((ᘁY : C)ᘁ : C)⟩ (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

/-- The isomorphism `ᘁ(Xᘁ) ≅ X` carries one evaluation to the other. -/
@[reassoc]
theorem whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation (X : C) :
    (Xᘁ : C) ◁ (leftDualOfRightDualIso X).hom ≫ ε_ X (Xᘁ : C) =
      ε_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) := by
  have h := @leftAdjointMate_comp_evaluation C _ _ (Xᘁ : C) (Xᘁ : C)
    ⟨X⟩ ⟨(ᘁ(Xᘁ : C) : C)⟩ (𝟙 _)
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp] at h
  exact h

omit [RightRigidCategory C] in
/-- A morphism into `Y` is determined by its composite with the evaluation of `Y` and its
chosen left dual. -/
theorem eq_of_whiskerRight_evaluation_leftDual {W Y : C} (g g' : W ⟶ Y)
    (h : g ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y = g' ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y) : g = g' := by
  have h' := congrArg (tensorRightHomEquiv W (ᘁY : C) Y (𝟙_ C)) h
  have e := fun a : W ⟶ Y =>
    @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ (ᘁY : C) W hasRightDualLeftDual a
  exact (cancel_mono (λ_ Y).inv).mp ((e g).symm.trans (h'.trans (e g')))

/-- The isomorphisms `(ᘁY)ᘁ ≅ Y` are natural. -/
@[reassoc]
theorem rightDualOfLeftDualIso_hom_naturality {X Y : C} (f : X ⟶ Y) :
    ((ᘁf)ᘁ) ≫ (rightDualOfLeftDualIso Y).hom = (rightDualOfLeftDualIso X).hom ≫ f := by
  apply eq_of_whiskerRight_evaluation_leftDual
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightDualOfLeftDualIso_hom_whiskerRight_comp_evaluation, ← leftAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualOfLeftDualIso_hom_whiskerRight_comp_evaluation,
    rightAdjointMate_comp_evaluation]

omit [LeftRigidCategory C] in
/-- A morphism into `X` is determined by its composite with the evaluation of `X` and its
chosen right dual. -/
theorem eq_of_whiskerLeft_evaluation_rightDual {W X : C} (g g' : W ⟶ X)
    (h : (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) = (Xᘁ : C) ◁ g' ≫ ε_ X (Xᘁ : C)) : g = g' := by
  have h' := congrArg (tensorLeftHomEquiv W X (Xᘁ : C) (𝟙_ C)) h
  have e := fun a : W ⟶ X =>
    @tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ W (Xᘁ : C) hasLeftDualRightDual a
  exact (cancel_mono (ρ_ X).inv).mp ((e g).symm.trans (h'.trans (e g')))

/-- The isomorphisms `ᘁ(Xᘁ) ≅ X` are natural. -/
@[reassoc]
theorem leftDualOfRightDualIso_hom_naturality {X Y : C} (f : X ⟶ Y) :
    (ᘁ(fᘁ)) ≫ (leftDualOfRightDualIso Y).hom = (leftDualOfRightDualIso X).hom ≫ f := by
  apply eq_of_whiskerLeft_evaluation_rightDual
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
    ← rightAdjointMate_comp_evaluation, whisker_exchange_assoc,
    whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation, leftAdjointMate_comp_evaluation]

/-- The left mate of the isomorphism of `(ᘁY)ᘁ` with `Y` inverts that of `ᘁ((ᘁY)ᘁ)` with `ᘁY`. -/
theorem leftAdjointMate_rightDualOfLeftDualIso (Y : C) :
    (ᘁ(rightDualOfLeftDualIso Y).hom) = (leftDualOfRightDualIso (ᘁY : C)).inv := by
  rw [← cancel_mono (leftDualOfRightDualIso (ᘁY : C)).hom, Iso.inv_hom_id]
  apply eq_of_whiskerLeft_evaluation_rightDual
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation, leftAdjointMate_comp_evaluation,
    rightDualOfLeftDualIso_hom_whiskerRight_comp_evaluation, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The right mate of the isomorphism of `ᘁ(Xᘁ)` with `X` inverts that of `(ᘁ(Xᘁ))ᘁ` with
`Xᘁ`. -/
theorem rightAdjointMate_leftDualOfRightDualIso (X : C) :
    ((leftDualOfRightDualIso X).hom)ᘁ = (rightDualOfLeftDualIso (Xᘁ : C)).inv := by
  rw [← cancel_mono (rightDualOfLeftDualIso (Xᘁ : C)).hom, Iso.inv_hom_id]
  apply eq_of_whiskerRight_evaluation_leftDual
  rw [comp_whiskerRight, Category.assoc,
    rightDualOfLeftDualIso_hom_whiskerRight_comp_evaluation, rightAdjointMate_comp_evaluation,
    whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

/-- A family on the objects `Xᘁ ⊗ X` as a family on the objects `Y ⊗ ᘁY`, by `X = ᘁY`. -/
def toLeftCoendLeg {F : C} (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (Y : C) : Y ⊗ (ᘁY : C) ⟶ F :=
  (rightDualOfLeftDualIso Y).inv ▷ (ᘁY : C) ≫ i (ᘁY : C)

/-- A family on the objects `Y ⊗ ᘁY` as a family on the objects `Xᘁ ⊗ X`, by `Y = Xᘁ`. -/
def toRightCoendLeg {F : C} (j : ∀ Y : C, Y ⊗ (ᘁY : C) ⟶ F) (X : C) : (Xᘁ : C) ⊗ X ⟶ F :=
  (Xᘁ : C) ◁ (leftDualOfRightDualIso X).inv ≫ j (Xᘁ : C)

/-- The family on `Y ⊗ ᘁY` of a dinatural family on `Xᘁ ⊗ X` is dinatural. -/
theorem isDinaturalDual_toLeftCoendLeg {F : C} {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}
    (hi : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (fᘁ) ▷ X ≫ i X = (Yᘁ : C) ◁ f ≫ i Y) :
    IsDinaturalDual (𝟭 C) (toLeftCoendLeg i) := by
  intro A B f
  change f ▷ (ᘁB : C) ≫ toLeftCoendLeg i B = A ◁ (ᘁf) ≫ toLeftCoendLeg i A
  have h : f ≫ (rightDualOfLeftDualIso B).inv = (rightDualOfLeftDualIso A).inv ≫ ((ᘁf)ᘁ) := by
    rw [Iso.comp_inv_eq, Category.assoc, rightDualOfLeftDualIso_hom_naturality,
      Iso.inv_hom_id_assoc]
  unfold toLeftCoendLeg
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, hi, whisker_exchange_assoc]

/-- The family on `Xᘁ ⊗ X` of a dinatural family on `Y ⊗ ᘁY` is dinatural. -/
theorem dinatural_toRightCoendLeg {F : C} {j : ∀ Y : C, Y ⊗ (ᘁY : C) ⟶ F}
    (hj : IsDinaturalDual (𝟭 C) j) ⦃X Y : C⦄ (f : X ⟶ Y) :
    (fᘁ) ▷ X ≫ toRightCoendLeg j X = (Yᘁ : C) ◁ f ≫ toRightCoendLeg j Y := by
  have h : f ≫ (leftDualOfRightDualIso Y).inv = (leftDualOfRightDualIso X).inv ≫ (ᘁ(fᘁ)) := by
    rw [Iso.comp_inv_eq, Category.assoc, leftDualOfRightDualIso_hom_naturality,
      Iso.inv_hom_id_assoc]
  have hj' : (fᘁ) ▷ (ᘁ(Xᘁ : C) : C) ≫ j (Xᘁ : C) = (Yᘁ : C) ◁ (ᘁ(fᘁ)) ≫ j (Yᘁ : C) :=
    hj (fᘁ)
  unfold toRightCoendLeg
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    ← hj', ← whisker_exchange_assoc]

/-- Passing to `Xᘁ ⊗ X` and back gives the dinatural family on `Y ⊗ ᘁY`. -/
theorem toLeftCoendLeg_toRightCoendLeg {F : C} {j : ∀ Y : C, Y ⊗ (ᘁY : C) ⟶ F}
    (hj : IsDinaturalDual (𝟭 C) j) : toLeftCoendLeg (toRightCoendLeg j) = j := by
  funext Y
  have hj' : (rightDualOfLeftDualIso Y).hom ▷ (ᘁY : C) ≫ j Y =
      (((ᘁY : C)ᘁ : C)) ◁ (ᘁ(rightDualOfLeftDualIso Y).hom) ≫ j ((ᘁY : C)ᘁ : C) :=
    hj (rightDualOfLeftDualIso Y).hom
  unfold toLeftCoendLeg toRightCoendLeg
  rw [← leftAdjointMate_rightDualOfLeftDualIso, ← hj', ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Passing to `Y ⊗ ᘁY` and back gives the dinatural family on `Xᘁ ⊗ X`. -/
theorem toRightCoendLeg_toLeftCoendLeg {F : C} {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}
    (hi : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (fᘁ) ▷ X ≫ i X = (Yᘁ : C) ◁ f ≫ i Y) :
    toRightCoendLeg (toLeftCoendLeg i) = i := by
  funext X
  change (Xᘁ : C) ◁ (leftDualOfRightDualIso X).inv ≫
    (rightDualOfLeftDualIso (Xᘁ : C)).inv ▷ (ᘁ(Xᘁ : C) : C) ≫ i (ᘁ(Xᘁ : C) : C) = i X
  rw [← rightAdjointMate_leftDualOfRightDualIso, hi, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A coend of `Xᘁ ⊗ X` gives a coend of `Y ⊗ ᘁY` on the same object. -/
theorem IsRightDualCoend.isDualCoend_toLeftCoendLeg {F : C}
    {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (h : IsRightDualCoend F i) :
    IsDualCoend (𝟭 C) F (toLeftCoendLeg i) := by
  refine ⟨isDinaturalDual_toLeftCoendLeg h.dinatural, fun Z g hg => ?_⟩
  obtain ⟨a, ha, huniq⟩ := h.universal _ (dinatural_toRightCoendLeg hg)
  refine ⟨a, fun L => ?_, fun b hb => huniq b fun X => ?_⟩
  · calc toLeftCoendLeg i L ≫ a = toLeftCoendLeg (toRightCoendLeg g) L := by
          simp only [toLeftCoendLeg, Category.assoc, ha]
      _ = g L := by rw [toLeftCoendLeg_toRightCoendLeg hg]
  · calc i X ≫ b = toRightCoendLeg (toLeftCoendLeg i) X ≫ b := by
          rw [toRightCoendLeg_toLeftCoendLeg h.dinatural]
      _ = toRightCoendLeg g X := by
          rw [toRightCoendLeg, Category.assoc]
          exact congrArg (_ ≫ ·) (hb _)

/-- A coend of `Y ⊗ ᘁY` gives a coend of `Xᘁ ⊗ X` on the same object. -/
theorem isRightDualCoend_toRightCoendLeg {F : C} {j : ∀ Y : C, Y ⊗ (ᘁY : C) ⟶ F}
    (h : IsDualCoend (𝟭 C) F j) : IsRightDualCoend F (toRightCoendLeg j) := by
  refine ⟨dinatural_toRightCoendLeg h.1, fun Z g hg => ?_⟩
  obtain ⟨a, ha, huniq⟩ := h.2 _ (isDinaturalDual_toLeftCoendLeg hg)
  refine ⟨a, fun X => ?_, fun b hb => huniq b fun L => ?_⟩
  · calc toRightCoendLeg j X ≫ a = toRightCoendLeg (toLeftCoendLeg g) X := by
          rw [toRightCoendLeg, Category.assoc]
          exact congrArg (_ ≫ ·) (ha _)
      _ = g X := by rw [toRightCoendLeg_toLeftCoendLeg hg]
  · calc j L ≫ b = toLeftCoendLeg (toRightCoendLeg j) L ≫ b := by
          rw [toLeftCoendLeg_toRightCoendLeg h.1]
      _ = toLeftCoendLeg g L := by simp only [toLeftCoendLeg, Category.assoc, hb]

end Iso

section Pairing

variable [BraidedCategory C]

/-- The morphism that links `a : P ⊗ A ⟶ 𝟙` and `b : Q ⊗ B ⟶ 𝟙` by the double braiding of `A`
and `Q`. -/
def linkedPairing {P A Q B : C} (a : P ⊗ A ⟶ 𝟙_ C) (b : Q ⊗ B ⟶ 𝟙_ C) :
    (P ⊗ A) ⊗ (Q ⊗ B) ⟶ 𝟙_ C :=
  (α_ P A (Q ⊗ B)).hom ≫ P ◁ doubleBraidingLink A Q B ≫ (α_ P A (Q ⊗ B)).inv ≫ (a ⊗ₘ b) ≫
    (λ_ (𝟙_ C)).hom

/-- The linked pairing is natural in the objects before the two linked strands. -/
theorem tensorHom_whiskerRight_comp_linkedPairing {P P' A Q Q' B : C} (p : P' ⟶ P)
    (a : P ⊗ A ⟶ 𝟙_ C) (q : Q' ⟶ Q) (b : Q ⊗ B ⟶ 𝟙_ C) :
    (p ▷ A ⊗ₘ q ▷ B) ≫ linkedPairing a b = linkedPairing (p ▷ A ≫ a) (q ▷ B ≫ b) := by
  unfold linkedPairing
  rw [MonoidalCategory.tensorHom_def, ← tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_def
    (p ▷ A)]
  simp only [Category.assoc]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_whiskerRight_comp_doubleBraidingLink, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]

/-- The tangle of the coend of `Y ⊗ ᘁY` is the linked pairing of the two evaluations. -/
theorem coendPairingTangle_eq_linkedPairing [LeftRigidCategory C] (X Y : C) :
    coendPairingTangle X Y = linkedPairing (ε_ (ᘁX : C) X) (ε_ (ᘁY : C) Y) :=
  coendPairingTangle_eq X Y

/-- The tangle of the coend of `Xᘁ ⊗ X` is the linked pairing of the two evaluations. -/
theorem rightCoendPairingTangle_eq_linkedPairing [RightRigidCategory C] (X Y : C) :
    rightCoendPairingTangle X Y = linkedPairing (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : C)) :=
  rfl

variable [RightRigidCategory C] [LeftRigidCategory C]

/-- The pairing equation of the coend of `Xᘁ ⊗ X` gives that of the coend of `Y ⊗ ᘁY`. -/
theorem toLeftCoendLeg_tensorHom_comp {F : C} {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}
    {ω : F ⊗ F ⟶ 𝟙_ C} (h : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = rightCoendPairingTangle X Y)
    (X Y : C) : (toLeftCoendLeg i X ⊗ₘ toLeftCoendLeg i Y) ≫ ω = coendPairingTangle X Y := by
  have hev : ∀ Z : C, (rightDualOfLeftDualIso Z).inv ▷ (ᘁZ : C) ≫ ε_ (ᘁZ : C) ((ᘁZ : C)ᘁ) =
      ε_ (ᘁZ : C) Z := fun Z => by
    rw [← rightDualOfLeftDualIso_hom_whiskerRight_comp_evaluation, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  unfold toLeftCoendLeg
  rw [← tensorHom_comp_tensorHom, Category.assoc, h, rightCoendPairingTangle_eq_linkedPairing,
    tensorHom_whiskerRight_comp_linkedPairing, hev, hev, coendPairingTangle_eq_linkedPairing]

/-- The coend of `Xᘁ ⊗ X` and the coend of `Y ⊗ ᘁY` on the same object have the same pairings. -/
theorem isRightCoendPairing_iff_isLeftCoendPairing {F : C} {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}
    (h : IsRightDualCoend F i) (ω : F ⊗ F ⟶ 𝟙_ C) :
    IsRightCoendPairing F i ω ↔ IsLeftCoendPairing F (toLeftCoendLeg i) ω := by
  refine ⟨fun hω => ⟨h.isDualCoend_toLeftCoendLeg, toLeftCoendLeg_tensorHom_comp hω.2⟩,
    fun hω => ⟨h, fun X Y => ?_⟩⟩
  have hev : ∀ Z : C, (Zᘁ : C) ◁ (leftDualOfRightDualIso Z).hom ≫ ε_ Z (Zᘁ : C) =
      ε_ (ᘁ(Zᘁ : C) : C) (Zᘁ : C) := whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation
  rw [← cancel_epi ((Xᘁ : C) ◁ (leftDualOfRightDualIso X).hom ⊗ₘ
      (Yᘁ : C) ◁ (leftDualOfRightDualIso Y).hom)]
  have hleg : ∀ Z : C, (Zᘁ : C) ◁ (leftDualOfRightDualIso Z).hom ≫ i Z =
      toLeftCoendLeg i (Zᘁ : C) := fun Z => by
    conv_lhs => rw [← toRightCoendLeg_toLeftCoendLeg h.dinatural]
    rw [toRightCoendLeg, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← Category.assoc, tensorHom_comp_tensorHom, hleg, hleg, hω.2,
    rightCoendPairingTangle_eq_linkedPairing, coendPairingTangle_eq_linkedPairing, ← hev, ← hev]
  unfold linkedPairing
  rw [← tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_def
    ((Xᘁ : C) ◁ (leftDualOfRightDualIso X).hom)]
  simp only [Category.assoc]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_whiskerLeft_comp_doubleBraidingLink, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerRight_comp_doubleBraidingLink,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc]

/-- The pairing of a coend of `Y ⊗ ᘁY` is that of the coend of `Xᘁ ⊗ X` on the same object. -/
theorem IsLeftCoendPairing.isRightCoendPairing_toRightCoendLeg {F : C}
    {j : ∀ Y : C, Y ⊗ (ᘁY : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C} (h : IsLeftCoendPairing F j ω) :
    IsRightCoendPairing F (toRightCoendLeg j) ω := by
  rw [isRightCoendPairing_iff_isLeftCoendPairing (isRightDualCoend_toRightCoendLeg h.1),
    toLeftCoendLeg_toRightCoendLeg h.1.1]
  exact h

/-- A coend of `Y ⊗ ᘁY` has exactly one pairing. -/
theorem existsUnique_isLeftCoendPairing {F : C} {j : ∀ Y : C, Y ⊗ (ᘁY : C) ⟶ F}
    (h : IsDualCoend (𝟭 C) F j) : ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsLeftCoendPairing F j ω := by
  have heq : ∀ ω : F ⊗ F ⟶ 𝟙_ C,
      IsPairingOfCoend (𝟭 C) F j ω ↔ IsLeftCoendPairing F j ω := fun ω =>
    and_congr Iff.rfl (forall₂_congr fun X Y => by
      simp only [Functor.LaxMonoidal.id_μ, Functor.OplaxMonoidal.id_η, Functor.id_map,
        Category.id_comp, Category.comp_id])
  obtain ⟨ω, hω, huniq⟩ := h.existsUnique_isPairingOfCoend
  exact ⟨ω, (heq ω).mp hω, fun ω' hω' => huniq ω' ((heq ω').mpr hω')⟩

end Pairing

section Existence

variable [BraidedCategory C] [RightRigidCategory C]

/-- A coend of `Xᘁ ⊗ X` in a braided category has exactly one pairing. -/
theorem existsUnique_isRightCoendPairing {F : C} {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}
    (h : IsRightDualCoend F i) : ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsRightCoendPairing F i ω := by
  let _ : LeftRigidCategory C :=
    { leftDual := fun X => BraidedCategory.hasLeftDualOfHasRightDual (X := X) }
  obtain ⟨ω, hω, huniq⟩ := existsUnique_isLeftCoendPairing h.isDualCoend_toLeftCoendLeg
  exact ⟨ω, (isRightCoendPairing_iff_isLeftCoendPairing h ω).mpr hω,
    fun ω' hω' => huniq ω' ((isRightCoendPairing_iff_isLeftCoendPairing h ω').mp hω')⟩

end Existence

end TensorCat
