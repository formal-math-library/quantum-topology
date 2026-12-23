import Canon.TensorCat.Pivotal
import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.TensorCat.ExactPairing
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.Lemmas.TensorCat.PivotalOfDuals

/-!
# Trace calculus in a pivotal category

In a pivotal category the pivotal isomorphism `X ≅ Xᘁᘁ` makes the right dual `Xᘁ` a left dual
of `X` as well (`PivotalCategoryB.leftDualPairing`), so that `Xᘁ` is a two-sided dual and the
trace calculus of `Canon.Lemmas.Pivotal` applies: the left and right trace of the pivotal
category are the traces of that library for these pairings. Naturality of the pivotal
isomorphism says that the two mates of every morphism agree, which gives cyclicity of the right
trace (for the left trace see `Canon.Lemmas.TensorCat.PivotalCyclic`); its compatibility with
the tensor product says that the left-duality pairing of a tensor product is the tensor product
of the left-duality pairings, which reduces a trace over a tensor product to a trace of a
partial trace. The dimension of the unit object is invertible.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The pivotal isomorphism makes the right dual `Xᘁ` a left dual of `X` as well. -/
@[instance_reducible]
def leftDualPairing (X : C) : ExactPairing (Xᘁ : C) X :=
  exactPairingCongrRight (pivotalIso X)

theorem leftDualPairing_coevaluation (X : C) :
    @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (leftDualPairing X) =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv :=
  rfl

theorem leftDualPairing_evaluation (X : C) :
    @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (leftDualPairing X) =
      (pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) :=
  rfl

theorem leftTrace_eq {X : C} (f : X ⟶ X) :
    leftTrace f = @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (leftDualPairing X) f := by
  dsimp only [leftTrace, Pivotal.leftTrace]
  rw [leftDualPairing_coevaluation]
  simp

theorem rightTrace_eq {X : C} (f : X ⟶ X) :
    rightTrace f = @Pivotal.rightTrace C _ _ X (Xᘁ : C) _ (leftDualPairing X) f := by
  dsimp only [rightTrace, Pivotal.rightTrace]
  rw [leftDualPairing_evaluation]
  simp

theorem pivotalIso_inv_comp_comp {X Y : C} (f : X ⟶ Y) :
    (pivotalIso X).inv ≫ f ≫ (pivotalIso Y).hom = rightAdjointMate (rightAdjointMate f) := by
  rw [pivotalIso_naturality, Iso.inv_hom_id_assoc]

/-- In a pivotal category the two mates of every morphism agree. -/
theorem matesAgree {X Y : C} (f : X ⟶ Y) :
    @Pivotal.MatesAgree C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (leftDualPairing X) _ (leftDualPairing Y)
      f := by
  dsimp only [Pivotal.MatesAgree]
  symm
  dsimp only [Pivotal.leftMate]
  rw [leftDualPairing_coevaluation, leftDualPairing_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Yᘁ : C) ⊗≫
          ((Xᘁ : C) ◁ ((pivotalIso X).inv ≫ f ≫ (pivotalIso Y).hom)) ▷ (Yᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
          (Xᘁ : C) ◁ rightAdjointMate (rightAdjointMate f)) ▷ (Yᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      rw [pivotalIso_inv_comp_comp]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Yᘁ : C) ⊗≫
          (rightAdjointMate f ▷ (((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ≫
            (Xᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [coevaluation_comp_rightAdjointMate]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Yᘁ : C) ⊗≫
          (Yᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ⊗≫ rightAdjointMate f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = rightAdjointMate f := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Cyclicity of the right trace. -/
theorem rightTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    rightTrace (f ≫ g) = rightTrace (g ≫ f) := by
  rw [rightTrace_eq, rightTrace_eq]
  exact @Pivotal.rightTrace_cyclic C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (leftDualPairing X) _
    (leftDualPairing Y) f (matesAgree f) g

/-- The evaluation of the tensor product of the left-duality pairings of `Y` and `X`, in terms
of the pivotal isomorphisms and the tensor product of the chosen pairings of `Yᘁ` and `Xᘁ`. -/
theorem tensor_leftDualPairing_evaluation (X Y : C) :
    @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (leftDualPairing Y)
          (leftDualPairing X)) =
      ((pivotalIso X).hom ⊗ₘ (pivotalIso Y).hom) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) := by
  let _ := leftDualPairing X
  let _ := leftDualPairing Y
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation, tensorHom_def']
  rw [leftDualPairing_evaluation, leftDualPairing_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (((pivotalIso Y).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          (X ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C)) ≫
            (pivotalIso X).hom ▷ (𝟙_ C ⊗ (Xᘁ : C))) ⊗≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (((pivotalIso Y).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          ((pivotalIso X).hom ▷ ((((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ⊗ (Xᘁ : C)) ≫
            ((Xᘁ : C)ᘁ : C) ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C))) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, the left-duality pairing of a tensor
product is the tensor product of the left-duality pairings: the evaluations agree. -/
theorem leftDualPairing_tensor_evaluation (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
        @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (leftDualPairing (X ⊗ Y)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (leftDualPairing Y)
          (leftDualPairing X)) := by
  rw [tensor_leftDualPairing_evaluation, ← pivotalIso_tensor, leftDualPairing_evaluation]
  dsimp only [doubleDualTensorHom, rightDualTensorIso]
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightDualIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation,
    ← Category.assoc, ← Category.assoc, whisker_exchange]

/-- Under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, the left-duality pairing of a tensor
product is the tensor product of the left-duality pairings: the coevaluations agree. -/
theorem leftDualPairing_tensor_coevaluation (X Y : C) :
    @ExactPairing.coevaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (leftDualPairing (X ⊗ Y)) ≫
        (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) =
      @ExactPairing.coevaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (leftDualPairing Y)
          (leftDualPairing X)) :=
  ExactPairing.coevaluation_eq_of_evaluation_eq
    (@exactPairingCongrLeft C _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
      (leftDualPairing (X ⊗ Y)) (rightDualTensorIso X Y).symm) _
    (leftDualPairing_tensor_evaluation X Y)

/-- The right trace of an endomorphism of `X ⊗ Y` is the right trace of its partial trace over
the right factor `Y`. -/
theorem rightTrace_tensor {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    rightTrace h =
      rightTrace (@Pivotal.rightPartialTrace C _ _ Y (Yᘁ : C) _ (leftDualPairing Y) X X h) := by
  rw [rightTrace_eq, rightTrace_eq,
    ← @Pivotal.rightTrace_tensor C _ _ Y (Yᘁ : C) _ (leftDualPairing Y) X (Xᘁ : C) _
      (leftDualPairing X) h]
  dsimp only [Pivotal.rightTrace]
  rw [← leftDualPairing_tensor_evaluation,
    ← coevaluation_comp_whiskerLeft_rightDualIso_inv (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  rfl

/-- The left trace of an endomorphism of `X ⊗ Y` is the left trace of its partial trace over
the left factor `X`. -/
theorem leftTrace_tensor {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    leftTrace h =
      leftTrace (@Pivotal.leftPartialTrace C _ _ X (Xᘁ : C) _ (leftDualPairing X) Y Y h) := by
  rw [leftTrace_eq, leftTrace_eq,
    ← @Pivotal.leftTrace_tensor C _ _ X (Xᘁ : C) _ (leftDualPairing X) Y (Yᘁ : C) _
      (leftDualPairing Y) h]
  dsimp only [Pivotal.leftTrace]
  rw [← leftDualPairing_tensor_coevaluation,
    ← rightDualIso_hom_whiskerRight_evaluation (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  rfl

/-- The right trace of `α ▷ Z ≫ h` is the right trace of `α` composed with the partial trace of
`h` over `Z`. -/
theorem rightTrace_whiskerRight_comp {X Y Z : C} (α : X ⟶ Y) (h : Y ⊗ Z ⟶ X ⊗ Z) :
    rightTrace (α ▷ Z ≫ h) =
      rightTrace (α ≫ @Pivotal.rightPartialTrace C _ _ Z (Zᘁ : C) _ (leftDualPairing Z) Y X h) := by
  rw [rightTrace_tensor, @Pivotal.rightPartialTrace_comp_left C _ _ Z (Zᘁ : C) _
    (leftDualPairing Z)]

/-- The left trace of `Z ◁ α ≫ h` is the left trace of `α` composed with the partial trace of
`h` over `Z`. -/
theorem leftTrace_whiskerLeft_comp {X Y Z : C} (α : X ⟶ Y) (h : Z ⊗ Y ⟶ Z ⊗ X) :
    leftTrace (Z ◁ α ≫ h) =
      leftTrace (α ≫ @Pivotal.leftPartialTrace C _ _ Z (Zᘁ : C) _ (leftDualPairing Z) Y X h) := by
  rw [leftTrace_tensor, @Pivotal.leftPartialTrace_comp_left C _ _ Z (Zᘁ : C) _
    (leftDualPairing Z)]

/-- The dimension of an object is the coevaluation of its left-duality pairing followed by the
evaluation of its right dual. -/
theorem dim_eq (X : C) :
    dim X = @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (leftDualPairing X) ≫ ε_ X (Xᘁ : C) := by
  dsimp only [dim]
  rw [leftTrace_eq]
  simp [Pivotal.leftTrace]

/-- The dimension of the unit object is an isomorphism. -/
theorem isIso_dim_unit : IsIso (dim (𝟙_ C)) := by
  rw [dim_eq]
  have h₁ := @ExactPairing.isIso_coevaluation_unit_right C _ _ _ (leftDualPairing (𝟙_ C))
  have h₂ := @ExactPairing.isIso_evaluation_unit_left C _ _ _
    (@HasRightDual.exact C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)))
  exact IsIso.comp_isIso

end PivotalCategoryB

end CategoryTheory
