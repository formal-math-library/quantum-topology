import Canon.Lemmas.TensorCat.DoubleDualLoop

/-!
# The double dual loops do not depend on the choice of duals

A monoidal category with left duals carries a chosen left dual `ᘁX` of every object, and so a
chosen double dual `ᘁ(ᘁX)`.  For two such choices `L₁`, `L₂` the two left duals of `X` are
identified by the canonical isomorphism of left duals, and the two double duals by the
canonical isomorphism of left duals of the two identified duals.  This file shows that the
loops `TensorCat.leftDualLoop` and `TensorCat.rightDualLoop` through the braiding and through
the inverse braiding for the second choice are those for the first choice followed by this
identification, and deduces the same for the isomorphisms `TensorCat.IsRibbon.doubleDualIso`.

* `TensorCat.leftDualComparison`, `TensorCat.leftDoubleDualComparison`: the identifications of
  the left duals and of the left double duals for two choices of left duals; the second one is
  the only morphism that carries the evaluation of the first double dual to that of the second
  (`whiskerLeft_leftDoubleDualComparison_hom_comp_evaluation`), and is the identity when the
  two choices agree (`leftDoubleDualComparison_self`).
* `TensorCat.leftDualLoop_comp_leftDoubleDualComparison`: the loops through two crossings that
  correspond under the evaluation of `X` differ by the identification of the double duals;
  `leftDualLoop_braiding_hom_comp_leftDoubleDualComparison` and
  `leftDualLoop_braiding_inv_comp_leftDoubleDualComparison` are the cases of the braiding and of
  the inverse braiding.
* The same on the other side: `TensorCat.rightDualComparison`,
  `TensorCat.rightDoubleDualComparison` and the statements named alike.
* `TensorCat.IsRibbon.of_rightRigidCategory`: being a ribbon structure does not depend on the
  choice of right duals (`TensorCat.rightAdjointMate_eq_of_rightDualComparison`: dual morphisms
  for two choices correspond under the identification of the duals).
* `TensorCat.IsRibbon.doubleDualIso_fst_trans_leftDoubleDualComparison`,
  `TensorCat.IsRibbon.doubleDualIso_snd_trans_rightDoubleDualComparison`: for two choices of
  duals in a ribbon category, the isomorphisms of every index from an object to its double
  duals differ by the identifications of the double duals.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Left

/-- The comparison isomorphism between two left duals of one object turns the evaluation of
the second pairing into that of the first. -/
theorem whiskerLeft_leftDualIso_hom_comp_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing Y₁ X)
    (p₂ : ExactPairing Y₂ X) :
    X ◁ (leftDualIso p₁ p₂).hom ≫ @ExactPairing.evaluation _ _ _ Y₂ X p₂ =
      @ExactPairing.evaluation _ _ _ Y₁ X p₁ := by
  have := @leftAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simpa [leftDualIso] using this

variable (L₁ L₂ : LeftRigidCategory C) (X : C)

/-- The canonical isomorphism between the left duals of an object for two choices `L₁`, `L₂`
of left duals. -/
def leftDualComparison : (letI := L₁; (ᘁX : C)) ≅ (letI := L₂; (ᘁX : C)) :=
  leftDualIso (letI := L₁; HasLeftDual.exact (Y := X))
    (letI := L₂; HasLeftDual.exact (Y := X))

/-- The canonical isomorphism between the left double duals of an object for two choices `L₁`,
`L₂` of left duals: both are left duals of the left dual of `X` for `L₁`, the second one
through the canonical isomorphism of the two left duals of `X`. -/
def leftDoubleDualComparison :
    (letI := L₁; (ᘁ(ᘁX : C) : C)) ≅ (letI := L₂; (ᘁ(ᘁX : C) : C)) :=
  leftDualIso (letI := L₁; HasLeftDual.exact (Y := (ᘁX : C)))
    (letI := L₂; exactPairingCongrRight (X := (ᘁ(ᘁX : C) : C)) (leftDualComparison L₁ L₂ X))

/-- The identification of the left duals carries the evaluation of `X` for the first choice
to the evaluation of `X` for the second choice. -/
theorem whiskerLeft_leftDualComparison_hom_comp_evaluation :
    X ◁ (leftDualComparison L₁ L₂ X).hom ≫ (letI := L₂; ε_ (ᘁX : C) X) =
      (letI := L₁; ε_ (ᘁX : C) X) :=
  whiskerLeft_leftDualIso_hom_comp_evaluation _ _

/-- The identification of the left double duals carries the evaluation of the double dual for
the first choice to the evaluation of the double dual for the second choice, the left duals
being identified as well.  By `TensorCat.eq_of_whiskerLeft_comp_evaluation_eq` no other
morphism does. -/
theorem whiskerLeft_leftDoubleDualComparison_hom_comp_evaluation :
    (letI := L₂; (ᘁX : C)) ◁ (leftDoubleDualComparison L₁ L₂ X).hom ≫
        (letI := L₂; ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) =
      (leftDualComparison L₁ L₂ X).inv ▷ (letI := L₁; (ᘁ(ᘁX : C) : C)) ≫
        (letI := L₁; ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) := by
  have h := whiskerLeft_leftDualIso_hom_comp_evaluation
    (letI := L₁; HasLeftDual.exact (Y := (ᘁX : C)))
    (letI := L₂; exactPairingCongrRight (X := (ᘁ(ᘁX : C) : C)) (leftDualComparison L₁ L₂ X))
  change (letI := L₁; (ᘁX : C)) ◁ (leftDoubleDualComparison L₁ L₂ X).hom ≫
    (leftDualComparison L₁ L₂ X).hom ▷ (letI := L₂; (ᘁ(ᘁX : C) : C)) ≫
      (letI := L₂; ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) = _ at h
  rw [← h, whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

/-- For one choice of left duals the identification of the left duals is the identity. -/
theorem leftDualComparison_self (L : LeftRigidCategory C) :
    leftDualComparison L L X = Iso.refl _ :=
  leftDualIso_id _

/-- For one choice of left duals the identification of the left double duals is the
identity. -/
theorem leftDoubleDualComparison_self (L : LeftRigidCategory C) :
    leftDoubleDualComparison L L X = Iso.refl _ := by
  ext
  apply @eq_of_whiskerLeft_comp_evaluation_eq C _ _ _ (letI := L; (ᘁX : C))
    (letI := L; (ᘁ(ᘁX : C) : C)) (letI := L; inferInstance)
  rw [whiskerLeft_leftDoubleDualComparison_hom_comp_evaluation, leftDualComparison_self]
  simp

/-- The loop for the first choice of left duals through a crossing `t₁`, followed by the
identification of the double duals, is the loop for the second choice through a crossing `t₂`,
provided that `t₁` and `t₂` correspond under the evaluation of `X` and the identification of
the left duals. -/
theorem leftDualLoop_comp_leftDoubleDualComparison
    (t₁ : (letI := L₁; (ᘁX : C)) ⊗ X ⟶ X ⊗ (letI := L₁; (ᘁX : C)))
    (t₂ : (letI := L₂; (ᘁX : C)) ⊗ X ⟶ X ⊗ (letI := L₂; (ᘁX : C)))
    (h : (leftDualComparison L₁ L₂ X).hom ▷ X ≫ t₂ ≫ (letI := L₂; ε_ (ᘁX : C) X) =
      t₁ ≫ (letI := L₁; ε_ (ᘁX : C) X)) :
    (letI := L₁; leftDualLoop X t₁) ≫ (leftDoubleDualComparison L₁ L₂ X).hom =
      (letI := L₂; leftDualLoop X t₂) := by
  have h₁ := @whiskerLeft_leftDualLoop_comp_evaluation C _ _ L₁ X t₁
  have h₂ := @whiskerLeft_leftDualLoop_comp_evaluation C _ _ L₂ X t₂
  apply @eq_of_whiskerLeft_comp_evaluation_eq C _ _ _ (letI := L₂; (ᘁX : C))
    (letI := L₂; (ᘁ(ᘁX : C) : C)) (letI := L₂; inferInstance)
  rw [h₂, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_leftDoubleDualComparison_hom_comp_evaluation, whisker_exchange_assoc, h₁,
    ← h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

variable [BraidedCategory C]

/-- The loop through the braiding for the first choice of left duals, followed by the
identification of the double duals, is the loop through the braiding for the second choice. -/
theorem leftDualLoop_braiding_hom_comp_leftDoubleDualComparison :
    (letI := L₁; leftDualLoop X (β_ (ᘁX : C) X).hom) ≫
        (leftDoubleDualComparison L₁ L₂ X).hom =
      (letI := L₂; leftDualLoop X (β_ (ᘁX : C) X).hom) := by
  apply leftDualLoop_comp_leftDoubleDualComparison
  rw [braiding_naturality_left_assoc, whiskerLeft_leftDualComparison_hom_comp_evaluation]

/-- The loop through the inverse braiding for the first choice of left duals, followed by the
identification of the double duals, is the loop through the inverse braiding for the second
choice. -/
theorem leftDualLoop_braiding_inv_comp_leftDoubleDualComparison :
    (letI := L₁; leftDualLoop X (β_ X (ᘁX : C)).inv) ≫
        (leftDoubleDualComparison L₁ L₂ X).hom =
      (letI := L₂; leftDualLoop X (β_ X (ᘁX : C)).inv) :=
  @leftDualLoop_braiding_hom_comp_leftDoubleDualComparison C _ _ L₁ L₂ X (reverseBraiding C)

end Left

section Right

variable (R₁ R₂ : RightRigidCategory C) (X : C)

/-- The canonical isomorphism between the right duals of an object for two choices `R₁`, `R₂`
of right duals. -/
def rightDualComparison : (letI := R₁; (Xᘁ : C)) ≅ (letI := R₂; (Xᘁ : C)) :=
  rightDualIso (letI := R₁; HasRightDual.exact (X := X))
    (letI := R₂; HasRightDual.exact (X := X))

/-- The canonical isomorphism between the right double duals of an object for two choices
`R₁`, `R₂` of right duals: both are right duals of the right dual of `X` for `R₁`, the second
one through the canonical isomorphism of the two right duals of `X`. -/
def rightDoubleDualComparison :
    (letI := R₁; ((Xᘁ : C)ᘁ : C)) ≅ (letI := R₂; ((Xᘁ : C)ᘁ : C)) :=
  rightDualIso (letI := R₁; HasRightDual.exact (X := (Xᘁ : C)))
    (letI := R₂; exactPairingCongrLeft (Y := ((Xᘁ : C)ᘁ : C)) (rightDualComparison R₁ R₂ X))

/-- The identification of the right duals carries the evaluation of `X` for the first choice
to the evaluation of `X` for the second choice. -/
theorem rightDualComparison_hom_whiskerRight_comp_evaluation :
    (rightDualComparison R₁ R₂ X).hom ▷ X ≫ (letI := R₂; ε_ X (Xᘁ : C)) =
      (letI := R₁; ε_ X (Xᘁ : C)) :=
  PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation _ _

/-- The identification of the right double duals carries the evaluation of the double dual for
the first choice to the evaluation of the double dual for the second choice, the right duals
being identified as well.  By `PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq` no other
morphism does. -/
theorem rightDoubleDualComparison_hom_whiskerRight_comp_evaluation :
    (rightDoubleDualComparison R₁ R₂ X).hom ▷ (letI := R₂; (Xᘁ : C)) ≫
        (letI := R₂; ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) =
      (letI := R₁; ((Xᘁ : C)ᘁ : C)) ◁ (rightDualComparison R₁ R₂ X).inv ≫
        (letI := R₁; ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
  have h := PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation
    (letI := R₁; HasRightDual.exact (X := (Xᘁ : C)))
    (letI := R₂; exactPairingCongrLeft (Y := ((Xᘁ : C)ᘁ : C)) (rightDualComparison R₁ R₂ X))
  change (rightDoubleDualComparison R₁ R₂ X).hom ▷ (letI := R₁; (Xᘁ : C)) ≫
    (letI := R₂; ((Xᘁ : C)ᘁ : C)) ◁ (rightDualComparison R₁ R₂ X).hom ≫
      (letI := R₂; ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) = _ at h
  rw [← h, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- For one choice of right duals the identification of the right duals is the identity. -/
theorem rightDualComparison_self (R : RightRigidCategory C) :
    rightDualComparison R R X = Iso.refl _ :=
  rightDualIso_id _

/-- For one choice of right duals the identification of the right double duals is the
identity. -/
theorem rightDoubleDualComparison_self (R : RightRigidCategory C) :
    rightDoubleDualComparison R R X = Iso.refl _ := by
  ext
  apply @PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq C _ _ _ (letI := R; (Xᘁ : C))
    (letI := R; ((Xᘁ : C)ᘁ : C)) (letI := R; inferInstance)
  rw [rightDoubleDualComparison_hom_whiskerRight_comp_evaluation, rightDualComparison_self]
  simp

/-- The loop for the first choice of right duals through a crossing `t₁`, followed by the
identification of the double duals, is the loop for the second choice through a crossing `t₂`,
provided that `t₁` and `t₂` correspond under the evaluation of `X` and the identification of
the right duals. -/
theorem rightDualLoop_comp_rightDoubleDualComparison
    (t₁ : X ⊗ (letI := R₁; (Xᘁ : C)) ⟶ (letI := R₁; (Xᘁ : C)) ⊗ X)
    (t₂ : X ⊗ (letI := R₂; (Xᘁ : C)) ⟶ (letI := R₂; (Xᘁ : C)) ⊗ X)
    (h : X ◁ (rightDualComparison R₁ R₂ X).hom ≫ t₂ ≫ (letI := R₂; ε_ X (Xᘁ : C)) =
      t₁ ≫ (letI := R₁; ε_ X (Xᘁ : C))) :
    (letI := R₁; rightDualLoop X t₁) ≫ (rightDoubleDualComparison R₁ R₂ X).hom =
      (letI := R₂; rightDualLoop X t₂) := by
  have h₁ := @rightDualLoop_whiskerRight_comp_evaluation C _ _ R₁ X t₁
  have h₂ := @rightDualLoop_whiskerRight_comp_evaluation C _ _ R₂ X t₂
  apply @PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq C _ _ _ (letI := R₂; (Xᘁ : C))
    (letI := R₂; ((Xᘁ : C)ᘁ : C)) (letI := R₂; inferInstance)
  rw [h₂, comp_whiskerRight, Category.assoc,
    rightDoubleDualComparison_hom_whiskerRight_comp_evaluation, ← whisker_exchange_assoc, h₁,
    ← h, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Dual morphisms for two choices of right duals: if `s₁` is the dual of an endomorphism `t`
of `X` for the first choice, and `s₂` corresponds to `s₁` under the identification of the right
duals, then `s₂` is the dual of `t` for the second choice. -/
theorem rightAdjointMate_eq_of_rightDualComparison {X : C} {t : X ⟶ X}
    {s₁ : (letI := R₁; (Xᘁ : C)) ⟶ (letI := R₁; (Xᘁ : C))}
    {s₂ : (letI := R₂; (Xᘁ : C)) ⟶ (letI := R₂; (Xᘁ : C))}
    (hm : (letI := R₁; rightAdjointMate t) = s₁)
    (hn : s₂ ≫ (rightDualComparison R₂ R₁ X).hom = (rightDualComparison R₂ R₁ X).hom ≫ s₁) :
    (letI := R₂; rightAdjointMate t) = s₂ := by
  have hm' : s₁ ▷ X ≫ (letI := R₁; ε_ X (Xᘁ : C)) =
      (letI := R₁; (Xᘁ : C)) ◁ t ≫ (letI := R₁; ε_ X (Xᘁ : C)) := by
    rw [← hm]
    exact @rightAdjointMate_comp_evaluation C _ _ X X (@RightRigidCategory.rightDual C _ _ R₁ X)
      (@RightRigidCategory.rightDual C _ _ R₁ X) t
  have he := rightDualComparison_hom_whiskerRight_comp_evaluation R₂ R₁ X
  apply @PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq C _ _ _ X
    (letI := R₂; (Xᘁ : C)) (letI := R₂; inferInstance)
  rw [@rightAdjointMate_comp_evaluation C _ _ X X (@RightRigidCategory.rightDual C _ _ R₂ X)
    (@RightRigidCategory.rightDual C _ _ R₂ X) t, ← he, whisker_exchange_assoc, ← hm',
    ← comp_whiskerRight_assoc, ← hn, comp_whiskerRight_assoc]

variable [BraidedCategory C]

/-- The loop through the braiding for the first choice of right duals, followed by the
identification of the double duals, is the loop through the braiding for the second choice. -/
theorem rightDualLoop_braiding_hom_comp_rightDoubleDualComparison :
    (letI := R₁; rightDualLoop X (β_ X (Xᘁ : C)).hom) ≫
        (rightDoubleDualComparison R₁ R₂ X).hom =
      (letI := R₂; rightDualLoop X (β_ X (Xᘁ : C)).hom) := by
  apply rightDualLoop_comp_rightDoubleDualComparison
  rw [braiding_naturality_right_assoc, rightDualComparison_hom_whiskerRight_comp_evaluation]

/-- The loop through the inverse braiding for the first choice of right duals, followed by the
identification of the double duals, is the loop through the inverse braiding for the second
choice. -/
theorem rightDualLoop_braiding_inv_comp_rightDoubleDualComparison :
    (letI := R₁; rightDualLoop X (β_ (Xᘁ : C) X).inv) ≫
        (rightDoubleDualComparison R₁ R₂ X).hom =
      (letI := R₂; rightDualLoop X (β_ (Xᘁ : C) X).inv) :=
  @rightDualLoop_braiding_hom_comp_rightDoubleDualComparison C _ _ R₁ R₂ X (reverseBraiding C)

end Right

section Ribbon

variable [BraidedCategory C]

/-- A ribbon structure for one choice of right duals is a ribbon structure for every other
choice: the condition that the dual of `θ_X` be the component of `θ` at the dual of `X` is
carried over by the identification of the right duals, since `θ` is natural. -/
theorem IsRibbon.of_rightRigidCategory (R₁ R₂ : RightRigidCategory C) {θ : 𝟭 C ≅ 𝟭 C}
    (h : letI := R₁; IsRibbon θ) : letI := R₂; IsRibbon θ :=
  ⟨h.1, fun X => rightAdjointMate_eq_of_rightDualComparison R₁ R₂ (h.2 X)
    (θ.hom.naturality (rightDualComparison R₂ R₁ X).hom).symm⟩

variable (R₁ R₂ : RigidCategory C) {ν : 𝟭 C ≅ 𝟭 C} (h₁ : letI := R₁; IsRibbon ν.symm)
  (h₂ : letI := R₂; IsRibbon ν.symm) (a : SignType) (X : C)

/-- For two choices of duals in a ribbon category, the isomorphism of index `a` from an object
to its left double dual for the first choice, followed by the identification of the left
double duals, is the isomorphism of index `a` for the second choice. -/
theorem IsRibbon.doubleDualIso_fst_trans_leftDoubleDualComparison :
    (letI := R₁; (IsRibbon.doubleDualIso h₁ a X).1) ≪≫
        leftDoubleDualComparison (@RigidCategory.toLeftRigidCategory C _ _ R₁)
          (@RigidCategory.toLeftRigidCategory C _ _ R₂) X =
      (letI := R₂; (IsRibbon.doubleDualIso h₂ a X).1) := by
  ext
  cases a
  · exact (Category.assoc _ _ _).trans (congrArg (fun f => ν.inv.app X ≫ f)
      (leftDualLoop_braiding_hom_comp_leftDoubleDualComparison _ _ X))
  · exact leftDualLoop_braiding_inv_comp_leftDoubleDualComparison _ _ X
  · exact leftDualLoop_braiding_hom_comp_leftDoubleDualComparison _ _ X

/-- For two choices of duals in a ribbon category, the isomorphism of index `a` from an object
to its right double dual for the first choice, followed by the identification of the right
double duals, is the isomorphism of index `a` for the second choice. -/
theorem IsRibbon.doubleDualIso_snd_trans_rightDoubleDualComparison :
    (letI := R₁; (IsRibbon.doubleDualIso h₁ a X).2) ≪≫
        rightDoubleDualComparison (@RigidCategory.toRightRigidCategory C _ _ R₁)
          (@RigidCategory.toRightRigidCategory C _ _ R₂) X =
      (letI := R₂; (IsRibbon.doubleDualIso h₂ a X).2) := by
  ext
  cases a
  · exact (Category.assoc _ _ _).trans (congrArg (fun f => ν.inv.app X ≫ f)
      (rightDualLoop_braiding_hom_comp_rightDoubleDualComparison _ _ X))
  · exact rightDualLoop_braiding_inv_comp_rightDoubleDualComparison _ _ X
  · exact rightDualLoop_braiding_hom_comp_rightDoubleDualComparison _ _ X

end Ribbon

end TensorCat
