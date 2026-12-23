import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.TensorCat.ExactPairing

/-!
# Two-sided duals in a right rigid category

Let `C` be a right rigid monoidal category, with its chosen right duals `Xᘁ`, and let every
`Xᘁ` be a left dual of `X` as well (a family of exact pairings `ExactPairing Xᘁ X`). The
traces of `Canon.Lemmas.Pivotal.Trace` are then defined for all objects. Two hypotheses are
used:

* `hN`: the two mates of every morphism agree (`Pivotal.MatesAgree`);
* `hT`: under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, the left-duality pairing of
  `X ⊗ Y` is the tensor product of the left-duality pairings of `Y` and `X`.

Under these hypotheses: a trace over a tensor product is an iterated trace
(`leftTrace_tensor`, `rightTrace_tensor`, `leftTrace_tensorHom`, `rightTrace_tensorHom`), the
left trace of the identity of the unit object is the identity (`leftTrace_unit`), the left
trace of the mate of an endomorphism is the right trace of the endomorphism
(`leftTrace_rightAdjointMate`), and the left-duality pairing of a dual object `Xᘁ` is determined
by the two pairings of `X` (`coevaluation_rightDual`).

Without any left-duality pairing, `loop_tensor` computes the loop
`𝟙 ⟶ (X ⊗ Y) ⊗ (X ⊗ Y)ᘁ ⟶ (X ⊗ Y)ᘁᘁ ⊗ (X ⊗ Y)ᘁ ⟶ 𝟙` of a morphism which the canonical
comparison `(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` turns into a tensor product.

The last section specialises to the pairings given by a family of isomorphisms
`a X : X ≅ Xᘁᘁ` which is natural (`hn`) and compatible with the tensor product (`ht`), that
is, to the data of a pivotal structure. The statements there are about the two loops
`𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙` and `𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙`, written out, and the last one,
`inv_rightDual`, is Exercise 4.7.9 of Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*:
`a Xᘁ` is the inverse of the mate of `a X`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

namespace RigidDuals

section TwoSided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left trace of an endomorphism followed by an endomorphism `s` of the unit object acting
on the right is the trace followed by `s`. -/
theorem leftTrace_comp_rightUnitor_conj (X X' : C) [ExactPairing X X'] [ExactPairing X' X]
    (f : X ⟶ X) (s : 𝟙_ C ⟶ 𝟙_ C) :
    leftTrace X X' (f ≫ (ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom) = leftTrace X X' f ≫ s := by
  dsimp only [leftTrace]
  calc
    _ = η_ X' X ≫ X' ◁ f ⊗≫ ((X' ⊗ X) ◁ s ≫ ε_ X X' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- The partial trace of a tensor product `f ⊗ g` over the first factor is the trace of `f`,
an endomorphism of the unit object acting on the left, followed by `g`. -/
theorem leftPartialTrace_tensorHom (X X' : C) [ExactPairing X X'] [ExactPairing X' X]
    {V W : C} (f : X ⟶ X) (g : V ⟶ W) :
    leftPartialTrace X X' (f ⊗ₘ g) =
      (λ_ V).inv ≫ leftTrace X X' f ▷ V ≫ (λ_ V).hom ≫ g := by
  dsimp only [leftPartialTrace, leftTrace]
  rw [tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ η_ X' X ▷ V ⊗≫ X' ◁ f ▷ V ⊗≫ ((X' ⊗ X) ◁ g ≫ ε_ X X' ▷ W) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- An endomorphism of the unit object acts on the unit object, on the left, as itself. -/
theorem leftUnitor_conj_unit (s : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ s ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = s := by
  rw [whiskerRight_id, unitors_equal, unitors_inv_equal]
  simp

/-- An endomorphism of the unit object acts on the unit object, on the right, as itself. -/
theorem rightUnitor_conj_unit (s : 𝟙_ C ⟶ 𝟙_ C) :
    (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ s ≫ (ρ_ (𝟙_ C)).hom = s := by
  rw [id_whiskerLeft, unitors_equal, unitors_inv_equal]
  simp

/-- The comparison isomorphism between two right duals of one object turns the evaluation of
the second pairing into that of the first. -/
theorem rightDualIso_hom_whiskerRight_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ @ExactPairing.evaluation _ _ _ X Y₂ p₂ =
      @ExactPairing.evaluation _ _ _ X Y₁ p₁ := by
  have := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simpa [rightDualIso] using this

/-- The comparison isomorphism between two right duals of one object turns the coevaluation
of the second pairing into that of the first. -/
theorem coevaluation_comp_whiskerLeft_rightDualIso_inv {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    @ExactPairing.coevaluation _ _ _ X Y₂ p₂ ≫ X ◁ (rightDualIso p₁ p₂).inv =
      @ExactPairing.coevaluation _ _ _ X Y₁ p₁ := by
  have := @coevaluation_comp_rightAdjointMate C _ _ X X ⟨Y₁⟩ ⟨Y₂⟩ (𝟙 X)
  simpa [rightDualIso] using this

/-- A morphism into a right dual `B'` of `B` is determined by its composite with the
evaluation `B' ⊗ B ⟶ 𝟙`. -/
theorem eq_of_whiskerRight_comp_evaluation_eq {A B B' : C} [ExactPairing B B'] {g g' : A ⟶ B'}
    (h : g ▷ B ≫ ε_ B B' = g' ▷ B ≫ ε_ B B') : g = g' := by
  have key : ∀ t : A ⟶ B', t = 𝟙 _ ⊗≫ A ◁ η_ B B' ⊗≫ (t ▷ B ≫ ε_ B B') ▷ B' ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ η_ B B' ≫ t ▷ (B ⊗ B')) ⊗≫ ε_ B B' ▷ B' ⊗≫ 𝟙 _ := by monoidal
      _ = t ⊗≫ (B' ◁ η_ B B' ⊗≫ ε_ B B' ▷ B') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = t := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [key g, key g', h]

/-- A morphism into a left dual `B'` of `B` is determined by its composite with the
evaluation `B ⊗ B' ⟶ 𝟙`. -/
theorem eq_of_whiskerLeft_comp_evaluation_eq {A B B' : C} [ExactPairing B' B] {g g' : A ⟶ B'}
    (h : B ◁ g ≫ ε_ B' B = B ◁ g' ≫ ε_ B' B) : g = g' := by
  have key : ∀ t : A ⟶ B', t = 𝟙 _ ⊗≫ η_ B' B ▷ A ⊗≫ B' ◁ (B ◁ t ≫ ε_ B' B) ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc
      _ = 𝟙 _ ⊗≫ (η_ B' B ▷ A ≫ (B' ⊗ B) ◁ t) ⊗≫ B' ◁ ε_ B' B ⊗≫ 𝟙 _ := by monoidal
      _ = t ⊗≫ (η_ B' B ▷ B' ⊗≫ B' ◁ ε_ B' B) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = t := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [key g, key g', h]

/-- The right mate with respect to other right duals, isomorphic to the first ones compatibly
with the evaluations. -/
theorem rightMate_congr (X X₁ X₂ Y Y₁ Y₂ : C) [ExactPairing X X₁] [ExactPairing X X₂]
    [ExactPairing Y Y₁] [ExactPairing Y Y₂] (i : X₁ ≅ X₂) (j : Y₁ ≅ Y₂)
    (hi : i.hom ▷ X ≫ ε_ X X₂ = ε_ X X₁) (hj : j.hom ▷ Y ≫ ε_ Y Y₂ = ε_ Y Y₁) (f : X ⟶ Y) :
    rightMate X X₂ Y Y₂ f = j.inv ≫ rightMate X X₁ Y Y₁ f ≫ i.hom := by
  apply eq_of_whiskerRight_comp_evaluation_eq (B := X) (B' := X₂)
  rw [rightMate_evaluation]
  simp only [comp_whiskerRight, Category.assoc]
  rw [hi, rightMate_evaluation, ← hj, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The left mate with respect to other left duals, isomorphic to the first ones compatibly
with the evaluations. -/
theorem leftMate_congr (X X₁ X₂ Y Y₁ Y₂ : C) [ExactPairing X₁ X] [ExactPairing X₂ X]
    [ExactPairing Y₁ Y] [ExactPairing Y₂ Y] (i : X₁ ≅ X₂) (j : Y₁ ≅ Y₂)
    (hi : X ◁ i.hom ≫ ε_ X₂ X = ε_ X₁ X) (hj : Y ◁ j.hom ≫ ε_ Y₂ Y = ε_ Y₁ Y) (f : X ⟶ Y) :
    leftMate X X₂ Y Y₂ f = j.inv ≫ leftMate X X₁ Y Y₁ f ≫ i.hom := by
  apply eq_of_whiskerLeft_comp_evaluation_eq (B := X) (B' := X₂)
  rw [leftMate_evaluation]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hi, leftMate_evaluation, ← hj, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- Agreement of the two mates of a morphism does not depend on the two-sided duals, up to
isomorphisms compatible with the evaluations. -/
theorem matesAgree_congr (X X₁ X₂ Y Y₁ Y₂ : C) [ExactPairing X X₁] [ExactPairing X₁ X]
    [ExactPairing X X₂] [ExactPairing X₂ X] [ExactPairing Y Y₁] [ExactPairing Y₁ Y]
    [ExactPairing Y Y₂] [ExactPairing Y₂ Y] (i : X₁ ≅ X₂) (j : Y₁ ≅ Y₂)
    (hi : i.hom ▷ X ≫ ε_ X X₂ = ε_ X X₁) (hi' : X ◁ i.hom ≫ ε_ X₂ X = ε_ X₁ X)
    (hj : j.hom ▷ Y ≫ ε_ Y Y₂ = ε_ Y Y₁) (hj' : Y ◁ j.hom ≫ ε_ Y₂ Y = ε_ Y₁ Y)
    {f : X ⟶ Y} (h : MatesAgree X X₁ Y Y₁ f) : MatesAgree X X₂ Y Y₂ f := by
  unfold MatesAgree at h ⊢
  rw [rightMate_congr X X₁ X₂ Y Y₁ Y₂ i j hi hj, leftMate_congr X X₁ X₂ Y Y₁ Y₂ i j hi' hj', h]

end TwoSided

section Loop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The canonical comparison `(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` of double duals turns the evaluation of
the tensor product pairing of `Yᘁ ⊗ Xᘁ` into the evaluation of the chosen dual of
`(X ⊗ Y)ᘁ`. -/
theorem doubleDual_comparison_evaluation (X Y : C) :
    ((rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom) ▷
          ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) =
      (((X ⊗ Y)ᘁ : C)ᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫
        ε_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) := by
  dsimp only [rightDualTensorIso]
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightDualIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation]

/-- The loop of a morphism `c : X ⊗ Y ⟶ (X ⊗ Y)ᘁᘁ` which the canonical comparison of double
duals turns into a tensor product `a ⊗ b` is the loop of `a` followed by the loop of `b`
acting on the right. -/
theorem loop_tensor {X Y : C} (a : X ⟶ ((Xᘁ : C)ᘁ : C)) (b : Y ⟶ ((Yᘁ : C)ᘁ : C))
    (c : X ⊗ Y ⟶ (((X ⊗ Y)ᘁ : C)ᘁ : C))
    (h : c ≫ (rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom =
      a ⊗ₘ b) :
    η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) ≫ c ▷ ((X ⊗ Y)ᘁ : C) ≫
        ε_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) =
      η_ X (Xᘁ : C) ≫ (a ≫ (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫
          ((Xᘁ : C)ᘁ : C) ◁ (η_ Y (Yᘁ : C) ≫ b ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ≫
          (ρ_ ((Xᘁ : C)ᘁ : C)).hom) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  have h1 : η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv =
      η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) :=
    coevaluation_comp_whiskerLeft_rightDualIso_inv (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))
  have h2 := doubleDual_comparison_evaluation X Y
  calc
    _ = η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ (c ≫ (rightDualTensorIso X Y).invᘁ ≫
            (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
          ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) := by
      rw [comp_whiskerRight, Category.assoc, h2, ← whisker_exchange_assoc, reassoc_of% h1]
    _ = _ := by
      rw [h, ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation, tensorHom_def]
      calc
        _ = η_ X (Xᘁ : C) ⊗≫ (X ◁ η_ Y (Yᘁ : C) ≫ a ▷ (Y ⊗ (Yᘁ : C))) ▷ (Xᘁ : C) ⊗≫
              (((Xᘁ : C)ᘁ : C) ◁ (b ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C))) ▷ (Xᘁ : C) ⊗≫
              ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
          monoidal
        _ = η_ X (Xᘁ : C) ≫ a ▷ (Xᘁ : C) ⊗≫
              ((Xᘁ : C)ᘁ : C) ◁ (η_ Y (Yᘁ : C) ≫ b ▷ (Yᘁ : C) ≫
                ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ▷ (Xᘁ : C) ⊗≫
              ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
          rw [whisker_exchange]
          monoidal
        _ = _ := by
          monoidal

end Loop

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [L : ∀ X : C, ExactPairing (Xᘁ : C) X]

/- The right dual `(𝟙_ C)ᘁ` of the unit object is the one chosen by the rigid structure, as for
every other object, and not the unit object itself (Mathlib's `hasRightDualUnit`). -/
attribute [local instance 2000] RightRigidCategory.rightDual

/-- The coevaluation form of the compatibility of the left-duality pairings with the tensor
product. -/
theorem tensor_coevaluation
    (hT : ∀ X Y : C, (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) =
      ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)) (X Y : C) :
    η_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ≫ (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) =
      η_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y) :=
  ExactPairing.coevaluation_eq_of_evaluation_eq
    (@exactPairingCongrLeft C _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
      (L (X ⊗ Y)) (rightDualTensorIso X Y).symm) _ (hT X Y)

/-- The left trace of an endomorphism of `X ⊗ Y` is the left trace of its partial trace over
the left factor `X`. -/
theorem leftTrace_tensor
    (hT : ∀ X Y : C, (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) =
      ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)) {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    leftTrace (X ⊗ Y) ((X ⊗ Y)ᘁ : C) h =
      leftTrace Y (Yᘁ : C) (leftPartialTrace X (Xᘁ : C) h) := by
  rw [← Pivotal.leftTrace_tensor X (Xᘁ : C) (V := Y) (V' := (Yᘁ : C)) h]
  dsimp only [leftTrace]
  rw [← tensor_coevaluation hT,
    ← rightDualIso_hom_whiskerRight_evaluation (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  rfl

/-- The right trace of an endomorphism of `X ⊗ Y` is the right trace of its partial trace over
the right factor `Y`. -/
theorem rightTrace_tensor
    (hT : ∀ X Y : C, (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) =
      ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)) {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    rightTrace (X ⊗ Y) ((X ⊗ Y)ᘁ : C) h =
      rightTrace X (Xᘁ : C) (rightPartialTrace Y (Yᘁ : C) h) := by
  rw [← Pivotal.rightTrace_tensor Y (Yᘁ : C) (V := X) (V' := (Xᘁ : C)) h]
  dsimp only [rightTrace]
  rw [← hT,
    ← coevaluation_comp_whiskerLeft_rightDualIso_inv (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  rfl

/-- The left trace of the identity of the unit object is an isomorphism. -/
theorem isIso_leftTrace_unit : IsIso (leftTrace (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C))) := by
  have h₁ := ExactPairing.isIso_coevaluation_unit_right (C := C) ((𝟙_ C)ᘁ : C)
  have h₂ := ExactPairing.isIso_evaluation_unit_left (C := C) ((𝟙_ C)ᘁ : C)
  have h : leftTrace (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C)) =
      η_ ((𝟙_ C)ᘁ : C) (𝟙_ C) ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) := by
    simp [leftTrace]
  rw [h]
  infer_instance

/-- The left trace of an endomorphism `s` of the unit object is `s` followed by the left trace
of the identity of the unit object. -/
theorem leftTrace_unit_eq (s : 𝟙_ C ⟶ 𝟙_ C) :
    leftTrace (𝟙_ C) ((𝟙_ C)ᘁ : C) s = leftTrace (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C)) ≫ s := by
  rw [← leftTrace_comp_rightUnitor_conj, Category.id_comp, rightUnitor_conj_unit]

/-- The left trace of the identity of the unit object is the identity. -/
theorem leftTrace_unit
    (hN : ∀ {X Y : C} (f : X ⟶ Y), MatesAgree X (Xᘁ : C) Y (Yᘁ : C) f)
    (hT : ∀ X Y : C, (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) =
      ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)) :
    leftTrace (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := by
  have h1 : leftTrace (𝟙_ C ⊗ 𝟙_ C) ((𝟙_ C ⊗ 𝟙_ C)ᘁ : C) (𝟙 _) =
      leftTrace (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C)) := by
    have := leftTrace_cyclic (𝟙_ C ⊗ 𝟙_ C) ((𝟙_ C ⊗ 𝟙_ C)ᘁ : C) (𝟙_ C) ((𝟙_ C)ᘁ : C)
      (λ_ (𝟙_ C)).hom (hN _) (λ_ (𝟙_ C)).inv
    simpa using this
  have h2 : leftTrace (𝟙_ C ⊗ 𝟙_ C) ((𝟙_ C ⊗ 𝟙_ C)ᘁ : C) (𝟙 _) =
      leftTrace (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C)) ≫ leftTrace (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C)) := by
    rw [leftTrace_tensor hT, ← id_tensorHom_id, leftPartialTrace_tensorHom, Category.comp_id,
      leftUnitor_conj_unit, ← leftTrace_unit_eq]
  have := isIso_leftTrace_unit (C := C)
  exact (cancel_epi (leftTrace (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C)))).1
    (by rw [← h2, h1, Category.comp_id])

/-- The left trace of a tensor product `f ⊗ g` is the left trace of `g` preceded by the left
trace of `f` acting on the left. -/
theorem leftTrace_tensorHom
    (hT : ∀ X Y : C, (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) =
      ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)) {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    leftTrace (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (f ⊗ₘ g) =
      leftTrace Y (Yᘁ : C) ((λ_ Y).inv ≫ leftTrace X (Xᘁ : C) f ▷ Y ≫ (λ_ Y).hom ≫ g) := by
  rw [leftTrace_tensor hT, leftPartialTrace_tensorHom]

/-- The right trace of a tensor product `f ⊗ g` is the right trace of `f` followed by the
right trace of `g` acting on the right. -/
theorem rightTrace_tensorHom
    (hT : ∀ X Y : C, (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) =
      ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)) {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    rightTrace (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (f ⊗ₘ g) =
      rightTrace X (Xᘁ : C) (f ≫ (ρ_ X).inv ≫ X ◁ rightTrace Y (Yᘁ : C) g ≫ (ρ_ X).hom) := by
  rw [rightTrace_tensor hT, rightPartialTrace_tensorHom]

/-- The left trace of the mate of an endomorphism, on the dual object, is the right trace of
the endomorphism. -/
theorem leftTrace_rightAdjointMate
    (hN : ∀ {X Y : C} (f : X ⟶ Y), MatesAgree X (Xᘁ : C) Y (Yᘁ : C) f)
    (hT : ∀ X Y : C, (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) =
      ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)) {X : C} (f : X ⟶ X) :
    leftTrace (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (fᘁ) = rightTrace X (Xᘁ : C) f := by
  have hb : leftPartialTrace X (Xᘁ : C) (ε_ (Xᘁ : C) X ≫ η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C)) =
      fᘁ := by
    dsimp only [leftPartialTrace, rightAdjointMate]
    calc
      _ = 𝟙 _ ⊗≫ (η_ (Xᘁ : C) X ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ ε_ (Xᘁ : C) X) ⊗≫
            (Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ f ▷ (Xᘁ : C) ⊗≫
            ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hc := leftTrace_cyclic (X ⊗ (Xᘁ : C)) ((X ⊗ (Xᘁ : C))ᘁ : C) (𝟙_ C) ((𝟙_ C)ᘁ : C)
    (ε_ (Xᘁ : C) X) (hN _) (η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C))
  rw [← hb, ← leftTrace_tensor hT, hc, leftTrace_unit_eq, leftTrace_unit hN hT, Category.id_comp]
  simp [rightTrace]

/-- The left-duality evaluation of the unit object is its right-duality evaluation, up to the
unit isomorphisms. -/
theorem evaluation_unit
    (hN : ∀ {X Y : C} (f : X ⟶ Y), MatesAgree X (Xᘁ : C) Y (Yᘁ : C) f)
    (hT : ∀ X Y : C, (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) =
      ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)) :
    ε_ ((𝟙_ C)ᘁ : C) (𝟙_ C) =
      (λ_ ((𝟙_ C)ᘁ : C)).hom ≫ (ρ_ ((𝟙_ C)ᘁ : C)).inv ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) := by
  have h1 : (ExactPairing.unitLeftDualIso ((𝟙_ C)ᘁ : C)).inv ≫
      (ExactPairing.unitRightDualIso ((𝟙_ C)ᘁ : C)).hom = 𝟙 (𝟙_ C) := by
    have h := leftTrace_unit hN hT
    simp only [leftTrace, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    simp [ExactPairing.unitLeftDualIso, ExactPairing.unitRightDualIso, h]
  have h2 : (ExactPairing.unitRightDualIso ((𝟙_ C)ᘁ : C)).hom =
      (ExactPairing.unitLeftDualIso ((𝟙_ C)ᘁ : C)).hom := by
    rw [← Category.comp_id (ExactPairing.unitLeftDualIso ((𝟙_ C)ᘁ : C)).hom, ← h1,
      Iso.hom_inv_id_assoc]
  have h3 : (ρ_ ((𝟙_ C)ᘁ : C)).inv ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) =
      (λ_ ((𝟙_ C)ᘁ : C)).inv ≫ ε_ ((𝟙_ C)ᘁ : C) (𝟙_ C) := h2
  rw [h3, Iso.hom_inv_id_assoc]

/-- The evaluation `X ⊗ Xᘁ ⟶ 𝟙` of the left-duality pairing of `X` has the same two mates with
respect to the tensor product pairings of `X ⊗ Xᘁ` and the standard pairing of the unit
object with itself. -/
theorem matesAgree_evaluation
    (hN : ∀ {X Y : C} (f : X ⟶ Y), MatesAgree X (Xᘁ : C) Y (Yᘁ : C) f)
    (hT : ∀ X Y : C, (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) =
      ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)) (X : C) :
    MatesAgree (X ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) (𝟙_ C) (𝟙_ C) (ε_ (Xᘁ : C) X) := by
  refine matesAgree_congr (X ⊗ (Xᘁ : C)) ((X ⊗ (Xᘁ : C))ᘁ : C) (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C))
    (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙_ C) (rightDualTensorIso X (Xᘁ : C))
    (ExactPairing.unitRightDualIso ((𝟙_ C)ᘁ : C)) ?_ ?_ ?_ ?_ (hN _)
  · exact rightDualIso_hom_whiskerRight_evaluation _ _
  · rw [← hT, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · change ((ρ_ ((𝟙_ C)ᘁ : C)).inv ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C)) ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = _
    simp
  · change 𝟙_ C ◁ ((ρ_ ((𝟙_ C)ᘁ : C)).inv ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C)) ≫ (ρ_ (𝟙_ C)).hom = _
    rw [evaluation_unit hN hT]
    monoidal

/-- The coevaluation of the left-duality pairing of the dual `Xᘁ` is the coevaluation of the
chosen pairing of `X` (in tensor product with that of `Xᘁ`) followed by the evaluation of the
left-duality pairing of `X`. -/
theorem coevaluation_rightDual
    (hN : ∀ {X Y : C} (f : X ⟶ Y), MatesAgree X (Xᘁ : C) Y (Yᘁ : C) f)
    (hT : ∀ X Y : C, (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) =
      ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)) (X : C) :
    η_ (X ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ (Xᘁ : C) X ▷ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫ (λ_ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C))).hom =
      η_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) := by
  have key := matesAgree_evaluation hN hT X
  have hu : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  unfold MatesAgree rightMate leftMate at key
  rw [hu] at key
  calc
    _ = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ (X ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫
          𝟙_ C ◁ ε_ (Xᘁ : C) X ▷ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫
          (α_ (𝟙_ C) (𝟙_ C) (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C))).inv ≫
          (ρ_ (𝟙_ C)).hom ▷ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫
          (λ_ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C))).hom := by
      monoidal
    _ = _ := key
    _ = η_ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ (Xᘁ : C)) ⊗≫
          (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ◁ ε_ (Xᘁ : C) X ⊗≫ 𝟙 _ := by
      monoidal
    _ = η_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) ⊗≫
          ((Xᘁ : C)ᘁ : C) ◁ (η_ (Xᘁ : C) X ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ ε_ (Xᘁ : C) X) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.tensor_coevaluation]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

end Rigid

section DoubleDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (a : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C))

/-- The left trace for the left-duality pairing given by an isomorphism to the double dual. -/
theorem leftTrace_congrRight {X : C} (f : X ⟶ X) :
    @leftTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight (a X)) f =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((a X).inv ≫ f) ≫ ε_ X (Xᘁ : C) := by
  change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (a X).inv) ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) = _
  simp

/-- The right trace for the left-duality pairing given by an isomorphism to the double
dual. -/
theorem rightTrace_congrRight {X : C} (f : X ⟶ X) :
    @rightTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight (a X)) f =
      η_ X (Xᘁ : C) ≫ (f ≫ (a X).hom) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  change η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ (a X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = _
  simp

/-- For a natural family of isomorphisms to the double dual, the two mates of every morphism
agree. -/
theorem matesAgree_congrRight
    (hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (a Y).hom = (a X).hom ≫ (fᘁ)ᘁ) {X Y : C} (f : X ⟶ Y) :
    @MatesAgree C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (exactPairingCongrRight (a X)) _
      (exactPairingCongrRight (a Y)) f := by
  let L : ∀ Z : C, ExactPairing (Zᘁ : C) Z := fun Z => exactPairingCongrRight (a Z)
  have hη : η_ (Xᘁ : C) X = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (a X).inv := rfl
  have hε : ε_ (Yᘁ : C) Y = (a Y).hom ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) := rfl
  have hf : (a X).inv ≫ f ≫ (a Y).hom = (fᘁ)ᘁ := by
    rw [hn, Iso.inv_hom_id_assoc]
  change rightMate X (Xᘁ : C) Y (Yᘁ : C) f = leftMate X (Xᘁ : C) Y (Yᘁ : C) f
  symm
  dsimp only [leftMate]
  rw [hη, hε]
  calc
    _ = 𝟙 _ ⊗≫ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Yᘁ : C) ⊗≫
          ((Xᘁ : C) ◁ ((a X).inv ≫ f ≫ (a Y).hom)) ▷ (Yᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
          (Xᘁ : C) ◁ rightAdjointMate (rightAdjointMate f)) ▷ (Yᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      rw [hf]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Yᘁ : C) ⊗≫
          (rightAdjointMate f ▷ (((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ≫
            (Xᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [coevaluation_comp_rightAdjointMate]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Yᘁ : C) ⊗≫
          (Yᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ⊗≫ rightAdjointMate f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = rightAdjointMate f := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- For a family of isomorphisms to the double dual compatible with the tensor product, the
left-duality pairing of a tensor product is the tensor product of the left-duality pairings,
under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. -/
theorem tensor_evaluation_congrRight
    (ht : ∀ X Y : C, (a (X ⊗ Y)).hom ≫ (rightDualTensorIso X Y).invᘁ ≫
      (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom = (a X).hom ⊗ₘ (a Y).hom) (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
        @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (exactPairingCongrRight (a (X ⊗ Y))) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (exactPairingCongrRight (a Y))
          (exactPairingCongrRight (a X))) := by
  let L : ∀ Z : C, ExactPairing (Zᘁ : C) Z := fun Z => exactPairingCongrRight (a Z)
  have hε : ∀ Z : C, ε_ (Zᘁ : C) Z = (a Z).hom ▷ (Zᘁ : C) ≫ ε_ (Zᘁ : C) ((Zᘁ : C)ᘁ : C) :=
    fun _ => rfl
  have h1 : ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y) =
      ((a X).hom ⊗ₘ (a Y).hom) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) := by
    rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation, tensorHom_def', hε, hε]
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (((a Y).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
            (X ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C)) ≫
              (a X).hom ▷ (𝟙_ C ⊗ (Xᘁ : C))) ⊗≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (((a Y).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
            ((a X).hom ▷ ((((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ⊗ (Xᘁ : C)) ≫
              ((Xᘁ : C)ᘁ : C) ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C))) ⊗≫
            ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        rw [whisker_exchange]
      _ = _ := by
        monoidal
  change _ ≫ ε_ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) = ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
  rw [h1, ← ht, hε]
  dsimp only [rightDualTensorIso]
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightDualIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation,
    ← Category.assoc, ← Category.assoc, whisker_exchange]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The left loop of the identity of the unit object is the identity. -/
theorem loop_left_unit
    (hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (a Y).hom = (a X).hom ≫ (fᘁ)ᘁ)
    (ht : ∀ X Y : C, (a (X ⊗ Y)).hom ≫ (rightDualTensorIso X Y).invᘁ ≫
      (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom = (a X).hom ⊗ₘ (a Y).hom) :
    η_ ((𝟙_ C)ᘁ : C) (((𝟙_ C)ᘁ : C)ᘁ : C) ≫
        ((𝟙_ C)ᘁ : C) ◁ ((a (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C)) ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) =
      𝟙 (𝟙_ C) := by
  rw [← leftTrace_congrRight]
  exact @leftTrace_unit C _ _ _ (fun Z => exactPairingCongrRight (a Z))
    (matesAgree_congrRight a hn) (tensor_evaluation_congrRight a ht)

/-- The left loop of the mate of an endomorphism is the right loop of the endomorphism. -/
theorem loop_left_rightAdjointMate
    (hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (a Y).hom = (a X).hom ≫ (fᘁ)ᘁ)
    (ht : ∀ X Y : C, (a (X ⊗ Y)).hom ≫ (rightDualTensorIso X Y).invᘁ ≫
      (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom = (a X).hom ⊗ₘ (a Y).hom)
    {X : C} (f : X ⟶ X) :
    η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) ≫
        ((Xᘁ : C)ᘁ : C) ◁ ((a (Xᘁ : C)).inv ≫ fᘁ) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      η_ X (Xᘁ : C) ≫ (f ≫ (a X).hom) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  rw [← leftTrace_congrRight, ← rightTrace_congrRight]
  exact @leftTrace_rightAdjointMate C _ _ _ (fun Z => exactPairingCongrRight (a Z))
    (matesAgree_congrRight a hn) (tensor_evaluation_congrRight a ht) X f

/-- The left loop of a tensor product `f ⊗ g` is the left loop of `g` preceded by the left
loop of `f` acting on the left. -/
theorem loop_left_tensorHom
    (ht : ∀ X Y : C, (a (X ⊗ Y)).hom ≫ (rightDualTensorIso X Y).invᘁ ≫
      (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom = (a X).hom ⊗ₘ (a Y).hom)
    {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    η_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) ≫
        ((X ⊗ Y)ᘁ : C) ◁ ((a (X ⊗ Y)).inv ≫ (f ⊗ₘ g)) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) =
      η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫
        (Yᘁ : C) ◁ ((a Y).inv ≫ (λ_ Y).inv ≫
          (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((a X).inv ≫ f) ≫ ε_ X (Xᘁ : C)) ▷ Y ≫
          (λ_ Y).hom ≫ g) ≫ ε_ Y (Yᘁ : C) := by
  rw [← leftTrace_congrRight, ← leftTrace_congrRight, ← leftTrace_congrRight]
  exact @leftTrace_tensorHom C _ _ _ (fun Z => exactPairingCongrRight (a Z))
    (tensor_evaluation_congrRight a ht) X Y f g

/-- The right loop of a tensor product `f ⊗ g` is the right loop of `f` followed by the right
loop of `g` acting on the right. -/
theorem loop_right_tensorHom
    (ht : ∀ X Y : C, (a (X ⊗ Y)).hom ≫ (rightDualTensorIso X Y).invᘁ ≫
      (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom = (a X).hom ⊗ₘ (a Y).hom)
    {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) ≫ ((f ⊗ₘ g) ≫ (a (X ⊗ Y)).hom) ▷ ((X ⊗ Y)ᘁ : C) ≫
        ε_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) =
      η_ X (Xᘁ : C) ≫ ((f ≫ (ρ_ X).inv ≫
          X ◁ (η_ Y (Yᘁ : C) ≫ (g ≫ (a Y).hom) ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ≫
          (ρ_ X).hom) ≫ (a X).hom) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  rw [← rightTrace_congrRight, ← rightTrace_congrRight, ← rightTrace_congrRight]
  exact @rightTrace_tensorHom C _ _ _ (fun Z => exactPairingCongrRight (a Z))
    (tensor_evaluation_congrRight a ht) X Y f g

/-- The left loop of an endomorphism followed by an endomorphism `s` of the unit object acting
on the right is the left loop followed by `s`. -/
theorem loop_left_comp_rightUnitor_conj {X : C} (f : X ⟶ X) (s : 𝟙_ C ⟶ 𝟙_ C) :
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
        (Xᘁ : C) ◁ ((a X).inv ≫ f ≫ (ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom) ≫ ε_ X (Xᘁ : C) =
      (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((a X).inv ≫ f) ≫ ε_ X (Xᘁ : C)) ≫ s := by
  rw [← leftTrace_congrRight, ← leftTrace_congrRight]
  exact @leftTrace_comp_rightUnitor_conj C _ _ X (Xᘁ : C) _ (exactPairingCongrRight (a X)) f s

/-- For a family of isomorphisms to the double dual which is natural and compatible with the
tensor product, the isomorphism of a dual object is the inverse of the mate of the
isomorphism of the object. -/
theorem inv_rightDual
    (hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (a Y).hom = (a X).hom ≫ (fᘁ)ᘁ)
    (ht : ∀ X Y : C, (a (X ⊗ Y)).hom ≫ (rightDualTensorIso X Y).invᘁ ≫
      (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom = (a X).hom ⊗ₘ (a Y).hom) (X : C) :
    (a (Xᘁ : C)).inv = ((a X).hom)ᘁ := by
  let L : ∀ Z : C, ExactPairing (Zᘁ : C) Z := fun Z => exactPairingCongrRight (a Z)
  have h := coevaluation_rightDual (matesAgree_congrRight a hn)
    (tensor_evaluation_congrRight a ht) X
  have hη : η_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) =
      η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) ≫ ((Xᘁ : C)ᘁ : C) ◁ (a (Xᘁ : C)).inv := rfl
  have hε : ε_ (Xᘁ : C) X = (a X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := rfl
  have h1 : η_ (X ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ (Xᘁ : C) X ▷ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫ (λ_ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C))).hom =
      η_ X (Xᘁ : C) ≫ (a X).hom ▷ (Xᘁ : C) := by
    rw [ExactPairing.tensor_coevaluation, hε]
    calc
      _ = η_ X (Xᘁ : C) ⊗≫
            (X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
              (a X).hom ▷ ((Xᘁ : C) ⊗ ((Xᘁ : C)ᘁ : C))) ▷ (Xᘁ : C) ⊗≫
            ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = η_ X (Xᘁ : C) ≫ (a X).hom ▷ (Xᘁ : C) ⊗≫
            (((Xᘁ : C)ᘁ : C) ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ⊗≫
              ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ ((Xᘁ : C)ᘁ : C)) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
  have h2 : η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) ≫ ((Xᘁ : C)ᘁ : C) ◁ ((a X).hom)ᘁ =
      η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) ≫ ((Xᘁ : C)ᘁ : C) ◁ (a (Xᘁ : C)).inv := by
    rw [coevaluation_comp_rightAdjointMate, ← h1, h, hη]
  have h3 := congrArg (tensorLeftHomEquiv _ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) _).symm h2
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h3
  exact ((cancel_epi _).1 h3).symm

end DoubleDual

end RigidDuals

end Pivotal
