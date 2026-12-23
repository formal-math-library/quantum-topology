import Canon.TensorCat.Pivotal

/-!
# Pivotal structures from two-sided duals

In a right rigid monoidal category, a family of exact pairings making every chosen right dual
`Xᘁ` a left dual of `X` as well gives isomorphisms `X ≅ Xᘁᘁ`, because `X` and `Xᘁᘁ` are then
both right duals of `Xᘁ`. When morphisms slide through the new evaluations as their mates and
the pairings are compatible with the tensor product, these isomorphisms form a pivotal
structure: `CategoryTheory.PivotalCategoryB.ofLeftDualPairings`. Its two traces are the loops
closed with the given pairings on one side and the chosen right duals on the other.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The comparison isomorphism between two right duals of one object turns the evaluation of
the second pairing into that of the first. -/
theorem rightDualIso_hom_whiskerRight_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ @ExactPairing.evaluation _ _ _ X Y₂ p₂ =
      @ExactPairing.evaluation _ _ _ X Y₁ p₁ := by
  have := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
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

/-- The comparison isomorphism between two right duals of one object turns the coevaluation
of the second pairing into that of the first. -/
theorem coevaluation_comp_whiskerLeft_rightDualIso_inv {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    @ExactPairing.coevaluation _ _ _ X Y₂ p₂ ≫ X ◁ (rightDualIso p₁ p₂).inv =
      @ExactPairing.coevaluation _ _ _ X Y₁ p₁ := by
  have := @coevaluation_comp_rightAdjointMate C _ _ X X ⟨Y₁⟩ ⟨Y₂⟩ (𝟙 X)
  simpa [rightDualIso] using this

variable [RightRigidCategory C]

/-- The isomorphism `X ≅ Xᘁᘁ` determined by an exact pairing that makes the right dual `Xᘁ` a
left dual of `X` as well: both `X` and `Xᘁᘁ` are right duals of `Xᘁ`. -/
def isoOfLeftDualPairing {X : C} (p : ExactPairing (Xᘁ : C) X) : X ≅ ((Xᘁ : C)ᘁ : C) :=
  rightDualIso p HasRightDual.exact

/-- The isomorphism `X ≅ Xᘁᘁ` of a left-duality pairing carries the evaluation
`Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙` to the evaluation `X ⊗ Xᘁ ⟶ 𝟙` of the pairing. -/
theorem isoOfLeftDualPairing_hom_evaluation {X : C} (p : ExactPairing (Xᘁ : C) X) :
    (isoOfLeftDualPairing p).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      @ExactPairing.evaluation _ _ _ (Xᘁ : C) X p :=
  rightDualIso_hom_whiskerRight_evaluation p HasRightDual.exact

/-- Naturality of the isomorphisms `X ≅ Xᘁᘁ` of a family of left-duality pairings, when
morphisms slide through the evaluations `X ⊗ Xᘁ ⟶ 𝟙` as their right mates. -/
theorem isoOfLeftDualPairing_naturality (p : ∀ X : C, ExactPairing (Xᘁ : C) X)
    (hn : ∀ {X Y : C} (f : X ⟶ Y),
      f ▷ (Yᘁ : C) ≫ @ExactPairing.evaluation _ _ _ (Yᘁ : C) Y (p Y) =
        X ◁ fᘁ ≫ @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (p X))
    {X Y : C} (f : X ⟶ Y) :
    f ≫ (isoOfLeftDualPairing (p Y)).hom =
      (isoOfLeftDualPairing (p X)).hom ≫ rightAdjointMate (rightAdjointMate f) := by
  apply eq_of_whiskerRight_comp_evaluation_eq (B := (Yᘁ : C)) (B' := ((Yᘁ : C)ᘁ : C))
  calc
    _ = f ▷ (Yᘁ : C) ≫ ((isoOfLeftDualPairing (p Y)).hom ▷ (Yᘁ : C) ≫
          ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) := by simp
    _ = X ◁ fᘁ ≫ ((isoOfLeftDualPairing (p X)).hom ▷ (Xᘁ : C) ≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
      rw [isoOfLeftDualPairing_hom_evaluation, isoOfLeftDualPairing_hom_evaluation, hn]
    _ = (isoOfLeftDualPairing (p X)).hom ▷ (Yᘁ : C) ≫ (((Xᘁ : C)ᘁ : C) ◁ fᘁ ≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
      rw [← Category.assoc, whisker_exchange, Category.assoc]
    _ = _ := by
      rw [← rightAdjointMate_comp_evaluation]; simp

/-- Compatibility with the tensor product of the isomorphisms `X ≅ Xᘁᘁ` of a family of
left-duality pairings, when the pairing of `X ⊗ Y` is the tensor product of the pairings of
`Y` and `X` under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. -/
theorem isoOfLeftDualPairing_tensor (p : ∀ X : C, ExactPairing (Xᘁ : C) X)
    (ht : ∀ X Y : C,
      (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
          @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (p (X ⊗ Y)) =
        @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X)))
    (X Y : C) :
    (isoOfLeftDualPairing (p (X ⊗ Y))).hom ≫ doubleDualTensorHom X Y =
      (isoOfLeftDualPairing (p X)).hom ⊗ₘ (isoOfLeftDualPairing (p Y)).hom := by
  apply eq_of_whiskerRight_comp_evaluation_eq (B := (Yᘁ : C) ⊗ (Xᘁ : C))
    (B' := ((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C))
  have hL : ((isoOfLeftDualPairing (p (X ⊗ Y))).hom ≫ doubleDualTensorHom X Y) ▷
        ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X)) := by
    rw [← ht X Y]
    dsimp only [doubleDualTensorHom, rightDualTensorIso]
    simp only [comp_whiskerRight, Category.assoc]
    rw [rightDualIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation,
      ← Category.assoc, ← whisker_exchange, Category.assoc, isoOfLeftDualPairing_hom_evaluation]
  rw [hL]
  symm
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (((isoOfLeftDualPairing (p Y)).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          ((isoOfLeftDualPairing (p X)).hom ▷ ((((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ⊗ (Xᘁ : C)) ≫
            ((Xᘁ : C)ᘁ : C) ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C))) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      rw [ExactPairing.tensor_evaluation, tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (((isoOfLeftDualPairing (p Y)).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          (X ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C)) ≫
            (isoOfLeftDualPairing (p X)).hom ▷ (𝟙_ C ⊗ (Xᘁ : C))) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ X ◁ (((isoOfLeftDualPairing (p Y)).hom ▷ (Yᘁ : C) ≫
            ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          ((isoOfLeftDualPairing (p X)).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
      monoidal
    _ = _ := by
      rw [isoOfLeftDualPairing_hom_evaluation, isoOfLeftDualPairing_hom_evaluation]
      rfl

/-- A pivotal structure from left-duality pairings on the chosen right duals: a family of
exact pairings `p X` making each `Xᘁ` a left dual of `X`, such that every morphism slides
through the evaluations `X ⊗ Xᘁ ⟶ 𝟙` as its right mate (`hn`) and the pairing of a tensor
product is the tensor product of the pairings (`ht`), gives the pivotal isomorphisms
`X ≅ Xᘁᘁ` that compare the two right duals `X` and `Xᘁᘁ` of `Xᘁ`.

This is the passage from two-sided duals in the sense of Turaev and Virelizier to an
isomorphism of monoidal functors from the identity to the double dual. It is a definition, not
an instance: use it with `letI`. -/
@[instance_reducible]
def ofLeftDualPairings (p : ∀ X : C, ExactPairing (Xᘁ : C) X)
    (hn : ∀ {X Y : C} (f : X ⟶ Y),
      f ▷ (Yᘁ : C) ≫ @ExactPairing.evaluation _ _ _ (Yᘁ : C) Y (p Y) =
        X ◁ fᘁ ≫ @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (p X))
    (ht : ∀ X Y : C,
      (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
          @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (p (X ⊗ Y)) =
        @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X))) :
    PivotalCategoryB C where
  pivotalIso X := isoOfLeftDualPairing (p X)
  pivotalIso_naturality f := isoOfLeftDualPairing_naturality p hn f
  pivotalIso_tensor X Y := isoOfLeftDualPairing_tensor p ht X Y

section Traces

variable (p : ∀ X : C, ExactPairing (Xᘁ : C) X)
  (hn : ∀ {X Y : C} (f : X ⟶ Y),
    f ▷ (Yᘁ : C) ≫ @ExactPairing.evaluation _ _ _ (Yᘁ : C) Y (p Y) =
      X ◁ fᘁ ≫ @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (p X))
  (ht : ∀ X Y : C,
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
        @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (p (X ⊗ Y)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X)))

/-- The right trace for the pivotal structure of a family of left-duality pairings closes the
loop with the coevaluation of the right dual and the evaluation of the given pairing:
`𝟙 ⟶ X ⊗ Xᘁ ⟶ X ⊗ Xᘁ ⟶ 𝟙`. -/
theorem rightTrace_ofLeftDualPairings {X : C} (f : X ⟶ X) :
    @rightTrace C _ _ _ (ofLeftDualPairings p hn ht) X f =
      η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (p X) := by
  change η_ X (Xᘁ : C) ≫ (f ≫ (isoOfLeftDualPairing (p X)).hom) ▷ (Xᘁ : C) ≫
    ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = _
  rw [comp_whiskerRight, Category.assoc, isoOfLeftDualPairing_hom_evaluation]

/-- The left trace for the pivotal structure of a family of left-duality pairings closes the
loop with the coevaluation of the given pairing and the evaluation of the right dual:
`𝟙 ⟶ Xᘁ ⊗ X ⟶ Xᘁ ⊗ X ⟶ 𝟙`. -/
theorem leftTrace_ofLeftDualPairings {X : C} (f : X ⟶ X) :
    @leftTrace C _ _ _ (ofLeftDualPairings p hn ht) X f =
      @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (p X) ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) := by
  change η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
    (Xᘁ : C) ◁ ((rightDualIso (p X) HasRightDual.exact).inv ≫ f) ≫ ε_ X (Xᘁ : C) = _
  rw [whiskerLeft_comp, ← Category.assoc, ← Category.assoc,
    coevaluation_comp_whiskerLeft_rightDualIso_inv, Category.assoc]

end Traces

end PivotalCategoryB

end CategoryTheory
