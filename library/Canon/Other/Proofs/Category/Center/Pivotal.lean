import Canon.Other.Proofs.Category.Center.Rigid
import Canon.Other.Proofs.Category.Pivotal

/-!
# The pivotal structure of the Drinfeld centre

A pivotal structure on `C` commutes with the half-braidings, so it is a pivotal structure on the
centre, and the traces of the centre are those of `C`.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

open PivotalCategory (pivotalIso)

namespace DrinfeldCenter

theorem whiskerRight_comp_pivotalEvaluation {X Y : C} (f : X ⟶ Y) :
    f ▷ Yᘁ ≫ (pivotalIso Y).hom ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ =
      X ◁ fᘁ ≫ (pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ := by
  rw [← comp_whiskerRight_assoc, PivotalCategory.pivotalIso_naturality, comp_whiskerRight,
    Category.assoc, rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

theorem pivotalEvaluation_tensor (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ (pivotalIso (X ⊗ Y)).hom ▷ (X ⊗ Y)ᘁ ≫
        ε_ (X ⊗ Y)ᘁ ((X ⊗ Y)ᘁ)ᘁ =
      𝟙 _ ⊗≫ X ◁ ((pivotalIso Y).hom ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ) ▷ Xᘁ ⊗≫
        ((pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ) := by
  have hom_eval : (rightDualTensorIso Yᘁ Xᘁ).hom ▷ (Yᘁ ⊗ Xᘁ) ≫
      ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) = ε_ (Yᘁ ⊗ Xᘁ) (Yᘁ ⊗ Xᘁ)ᘁ :=
    rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact ExactPairing.tensor
  rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation, ← hom_eval,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  have hd : (doubleDualTensorIso X Y).hom =
      (rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom := rfl
  rw [Category.assoc, ← hd, PivotalCategory.pivotalIso_tensor, ExactPairing.tensor_evaluation,
    tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ ((pivotalIso X).hom ▷ (Y ⊗ Yᘁ ⊗ Xᘁ) ≫ (Xᘁ)ᘁ ◁
          ((pivotalIso Y).hom ▷ (Yᘁ ⊗ Xᘁ) ⊗≫ ε_ Yᘁ (Yᘁ)ᘁ ▷ Xᘁ)) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

section

variable {X : C} (b : HalfBraiding X)

omit [PivotalCategory C] in
theorem inv_whiskerRight_comp_evaluation (U : C) :
    (b.β (Uᘁ : C)).inv ▷ U ⊗≫ X ◁ ε_ U (Uᘁ : C) =
      𝟙 _ ⊗≫ (Uᘁ : C) ◁ (b.β U).hom ⊗≫ ε_ U (Uᘁ : C) ▷ X ⊗≫ 𝟙 _ := by
  have h : (b.β (Uᘁ : C)).hom ▷ U ⊗≫ (Uᘁ : C) ◁ (b.β U).hom ⊗≫ ε_ U (Uᘁ : C) ▷ X =
      𝟙 _ ⊗≫ X ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ ((b.β ((Uᘁ : C) ⊗ U)).hom ≫ ε_ U (Uᘁ : C) ▷ X) ⊗≫ 𝟙 _ := by
        rw [b.monoidal]; monoidal
      _ = _ := by rw [← b.naturality, halfBraiding_unit b]; monoidal
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((b.β (Uᘁ : C)).inv ≫ (b.β (Uᘁ : C)).hom) ▷ U ⊗≫ (Uᘁ : C) ◁ (b.β U).hom ⊗≫
        ε_ U (Uᘁ : C) ▷ X ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ (b.β (Uᘁ : C)).inv ▷ U ⊗≫
        ((b.β (Uᘁ : C)).hom ▷ U ⊗≫ (Uᘁ : C) ◁ (b.β U).hom ⊗≫ ε_ U (Uᘁ : C) ▷ X) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [h]; monoidal

omit [PivotalCategory C] in
/-- The mate of a half-braiding, between the tensor products of duals, is the dual crossing at a
dual object. -/
theorem rightAdjointMate_halfBraiding (U : C) :
    (rightDualTensorIso U X).inv ≫ ((b.β U).homᘁ) ≫ (rightDualTensorIso X U).hom =
      dualCrossing b (Uᘁ : C) := by
  refine whiskerRight_comp_evaluation_injective (X := X ⊗ U) (Y := (Uᘁ : C) ⊗ (Xᘁ : C)) ?_
  have hom_eval : (rightDualTensorIso X U).hom ▷ (X ⊗ U) ≫ ε_ (X ⊗ U) ((Uᘁ : C) ⊗ (Xᘁ : C)) =
      ε_ (X ⊗ U) (X ⊗ U)ᘁ :=
    rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact ExactPairing.tensor
  have inv_eval : (rightDualTensorIso U X).inv ▷ (U ⊗ X) ≫ ε_ (U ⊗ X) (U ⊗ X)ᘁ =
      ε_ (U ⊗ X) ((Xᘁ : C) ⊗ (Uᘁ : C)) :=
    rightDualIso_hom_whiskerRight_comp_evaluation ExactPairing.tensor HasRightDual.exact
  simp only [comp_whiskerRight, Category.assoc]
  rw [hom_eval, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, inv_eval,
    ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (dualCrossing b (Uᘁ : C) ▷ X ⊗≫ (Uᘁ : C) ◁ ε_ X (Xᘁ : C)) ▷ U ⊗≫
          ε_ U (Uᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (b.β (Uᘁ : C)).inv ▷ U ⊗≫
        (ε_ X (Xᘁ : C) ▷ ((Uᘁ : C) ⊗ U) ≫ 𝟙_ C ◁ ε_ U (Uᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [dualCrossing_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ ((b.β (Uᘁ : C)).inv ▷ U ⊗≫ X ◁ ε_ U (Uᘁ : C)) ⊗≫
          ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [inv_whiskerRight_comp_evaluation b]; monoidal

theorem dualCrossing_pivotalEvaluation (U : C) :
    X ◁ dualCrossing b U ⊗≫ (b.β U).hom ▷ Xᘁ ⊗≫
        U ◁ ((pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ) =
      𝟙 _ ⊗≫ ((pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ) ▷ U ⊗≫ 𝟙 _ := by
  let := exactPairingCongrRight (X := (Uᘁ : C)) (pivotalIso U)
  set E := fun Z : C => (pivotalIso Z).hom ▷ Zᘁ ≫ ε_ Zᘁ (Zᘁ)ᘁ with hE
  have hev : ε_ (Uᘁ : C) U = E U := rfl
  have key : (b.β U).hom ▷ (Xᘁ ⊗ (Uᘁ : C)) ⊗≫ U ◁ E X ▷ (Uᘁ : C) ⊗≫ E U =
      (X ⊗ U) ◁ dualCrossing b (Uᘁ : C) ⊗≫ X ◁ E U ▷ Xᘁ ⊗≫ E X := by
    calc
      _ = (b.β U).hom ▷ (Xᘁ ⊗ (Uᘁ : C)) ≫ (U ⊗ X) ◁ (rightDualTensorIso U X).inv ≫ E (U ⊗ X) := by
        simp only [hE]; rw [pivotalEvaluation_tensor]; monoidal
      _ = (X ⊗ U) ◁ (rightDualTensorIso U X).inv ≫ (X ⊗ U) ◁ (b.β U).homᘁ ≫
          (X ⊗ U) ◁ (rightDualTensorIso X U).hom ≫
          (X ⊗ U) ◁ (rightDualTensorIso X U).inv ≫ E (X ⊗ U) := by
        simp only [hE]
        rw [← whisker_exchange_assoc, whiskerRight_comp_pivotalEvaluation,
          whiskerLeft_hom_inv_assoc]
      _ = _ := by
        simp only [hE]
        rw [pivotalEvaluation_tensor, ← rightAdjointMate_halfBraiding b]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ X ◁ dualCrossing b U ⊗≫
        ((b.β U).hom ▷ Xᘁ ⊗≫ U ◁ E X ⊗≫ 𝟙 U) ⊗≫ 𝟙 _ := by
      simp only [hE]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ dualCrossing b U ⊗≫
        ((b.β U).hom ▷ Xᘁ ⊗≫ U ◁ E X ⊗≫ (U ◁ η_ (Uᘁ : C) U ⊗≫ ε_ (Uᘁ : C) U ▷ U)) ⊗≫ 𝟙 _ := by
      rw [coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ dualCrossing b U ⊗≫
        (((b.β U).hom ▷ Xᘁ ⊗≫ U ◁ E X ⊗≫ 𝟙 U) ▷ 𝟙_ C ≫ U ◁ η_ (Uᘁ : C) U) ⊗≫
        ε_ (Uᘁ : C) U ▷ U ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ dualCrossing b U ⊗≫ (X ⊗ U ⊗ Xᘁ) ◁ η_ (Uᘁ : C) U ⊗≫
        ((b.β U).hom ▷ (Xᘁ ⊗ (Uᘁ : C)) ⊗≫ U ◁ E X ▷ (Uᘁ : C) ⊗≫ E U) ▷ U ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, hev]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (dualCrossing b U ≫ dualCrossingInv b (Uᘁ : C) U) ⊗≫ E X ▷ U ⊗≫ 𝟙 _ := by
      rw [key]; dsimp only [dualCrossingInv]; rw [hev]; monoidal
    _ = _ := by rw [dualCrossing_comp_inv]; simp only [hE]; monoidal

theorem pivotalEvaluation_comm (U : C) :
    ((pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ) ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((α_ _ _ _).hom ≫ X ◁ dualCrossing b U ≫ (α_ _ _ _).inv ≫
        (b.β U).hom ▷ Xᘁ ≫ (α_ _ _ _).hom) ≫
        U ◁ ((pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((X ◁ dualCrossing b U) ⊗≫ (b.β U).hom ▷ Xᘁ ⊗≫
        U ◁ ((pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [dualCrossing_pivotalEvaluation]; monoidal

end

/-- The pairing of an object of the centre with its dual through the pivotal structure of `C`. -/
noncomputable def dualPivotalEv (X : DrinfeldCenter C) :
    X ⊗ dualObj X ⟶ 𝟙_ (DrinfeldCenter C) :=
  ⟨(pivotalIso X.1).hom ▷ (X.1)ᘁ ≫ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ, fun U => pivotalEvaluation_comm X.2 U⟩

/-- The pivotal isomorphism of `C` at an object of the centre commutes with the half-braidings. -/
theorem pivotalIso_comm (X : DrinfeldCenter C) (U : C) :
    (pivotalIso X.1).hom ▷ U ≫ ((dualHalfBraiding (dualHalfBraiding X.2)).β U).hom =
      (X.2.β U).hom ≫ U ◁ (pivotalIso X.1).hom := by
  let g : X ⟶ dualObj (dualObj X) := (ρ_ X).inv ≫ X ◁ dualCoev (dualObj X) ≫
    (α_ X (dualObj X) (dualObj (dualObj X))).inv ≫ dualPivotalEv X ▷ dualObj (dualObj X) ≫
    (λ_ (dualObj (dualObj X))).hom
  suffices h : g.f = (pivotalIso X.1).hom by rw [← h]; exact g.comm U
  simp only [g, dualPivotalEv, comp_f, whiskerLeft_f, associator_inv_f,
    dualCoev_f, rightUnitor_inv_f, leftUnitor_hom_f]
  change (ρ_ X.1).inv ≫ X.1 ◁ η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ≫ (α_ X.1 (X.1)ᘁ ((X.1)ᘁ)ᘁ).inv ≫
    ((pivotalIso X.1).hom ▷ (X.1)ᘁ ≫ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ) ▷ ((X.1)ᘁ)ᘁ ≫
    (λ_ ((X.1)ᘁ)ᘁ).hom = _
  calc
    _ = 𝟙 _ ⊗≫ (X.1 ◁ η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ≫
        (pivotalIso X.1).hom ▷ ((X.1)ᘁ ⊗ ((X.1)ᘁ)ᘁ)) ⊗≫
        ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ▷ ((X.1)ᘁ)ᘁ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (pivotalIso X.1).hom ⊗≫ (((X.1)ᘁ)ᘁ ◁ η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ⊗≫
        ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ▷ ((X.1)ᘁ)ᘁ) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

omit [RigidCategory C] [PivotalCategory C] in
/-- An isomorphism of `C` whose forward direction commutes with two half-braidings has an inverse
that does. -/
theorem inv_comm {A B : C} (b : HalfBraiding A) (b' : HalfBraiding B) (e : A ≅ B)
    (h : ∀ U, e.hom ▷ U ≫ (b'.β U).hom = (b.β U).hom ≫ U ◁ e.hom) (U : C) :
    e.inv ▷ U ≫ (b.β U).hom = (b'.β U).hom ≫ U ◁ e.inv := by
  rw [← cancel_epi (e.hom ▷ U), reassoc_of% (h U)]
  simp

omit [PivotalCategory C] in
theorem rightDualTensorIso_inv_f (X Y : DrinfeldCenter C) :
    (rightDualTensorIso X Y).inv.f = (rightDualTensorIso X.1 Y.1).inv := by
  have h := congrArg (fun g => g.f) (rightDualTensorIso X Y).hom_inv_id
  simp only [comp_f, rightDualTensorIso_hom_f] at h
  exact (Iso.hom_comp_eq_id (rightDualTensorIso X.1 Y.1)).1 h

omit [PivotalCategory C] in
/-- The monoidal structure of the double dual of the centre is that of `C`. -/
theorem doubleDualTensorIso_hom_f (X Y : DrinfeldCenter C) :
    (doubleDualTensorIso X Y).hom.f = (doubleDualTensorIso X.1 Y.1).hom := by
  change (rightAdjointMate (rightDualTensorIso X Y).inv).f ≫
    (rightDualTensorIso Yᘁ Xᘁ).hom.f = _
  rw [rightAdjointMate_f, rightDualTensorIso_inv_f, rightDualTensorIso_hom_f]
  rfl

/-- The pivotal structure of the Drinfeld centre of a pivotal category `C`: at an object it is
the pivotal isomorphism of `C`.


-/
noncomputable instance pivotalCategory : PivotalCategory (DrinfeldCenter C) where
  pivotalIso X :=
    { hom := ⟨(pivotalIso X.1).hom, pivotalIso_comm X⟩
      inv := ⟨(pivotalIso X.1).inv, inv_comm X.2 (dualHalfBraiding (dualHalfBraiding X.2))
        (pivotalIso X.1) (pivotalIso_comm X)⟩
      hom_inv_id := hom_ext (pivotalIso X.1).hom_inv_id
      inv_hom_id := hom_ext (pivotalIso X.1).inv_hom_id }
  pivotalIso_naturality f := by
    apply hom_ext
    rw [comp_f, comp_f, rightAdjointMate_f, rightAdjointMate_f]
    exact PivotalCategory.pivotalIso_naturality f.f
  pivotalIso_tensor X Y := by
    apply hom_ext
    rw [comp_f, tensor_f, doubleDualTensorIso_hom_f]
    exact PivotalCategory.pivotalIso_tensor X.1 Y.1

@[simp]
theorem pivotalIso_hom_f (X : DrinfeldCenter C) :
    (pivotalIso X).hom.f = (pivotalIso X.1).hom :=
  rfl

@[simp]
theorem pivotalIso_inv_f (X : DrinfeldCenter C) :
    (pivotalIso X).inv.f = (pivotalIso X.1).inv :=
  rfl

/-- The trace of the centre is the trace of `C`. -/
theorem catTrace_f {X : DrinfeldCenter C} (f : X ⟶ X) : (catTrace f).f = catTrace f.f :=
  rfl

/-- The right trace of the centre is the right trace of `C`. -/
theorem rightCatTrace_f {X : DrinfeldCenter C} (f : X ⟶ X) :
    (rightCatTrace f).f = rightCatTrace f.f :=
  rfl

/-- The dimension of an object of the centre is its dimension in `C`. -/
theorem catDim_f (X : DrinfeldCenter C) : (catDim X).f = catDim X.1 :=
  rfl

end DrinfeldCenter

end Canon
