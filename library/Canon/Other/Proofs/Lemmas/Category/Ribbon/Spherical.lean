import Canon.Other.Proofs.Category.Ribbon.Pivotal

/-!
# A ribbon category is spherical

The two traces of the pivotal structure of a ribbon category in terms of the braiding and the
twist, and their equality.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

/-- The comparison of two duals commutes with the two coevaluations. -/
lemma coevaluation_comp_rightDualIso_hom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    η_ X Y₁ ≫ X ◁ (rightDualIso p₁ p₂).hom = η_ X Y₂ := by
  have := @coevaluation_comp_rightAdjointMate C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simp only [id_whiskerRight, Category.comp_id] at this
  exact this

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The coevaluation of `Xᘁ` is that of `X`, crossed and pushed by the Drinfeld morphism. -/
lemma coevaluation_rightDual_eq (X : C) :
    η_ Xᘁ (Xᘁ)ᘁ = η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ drinfeldMorphism X := by
  rw [drinfeldMorphism_eq]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact (coevaluation_comp_rightDualIso_hom (BraidedCategory.exactPairing_swap X Xᘁ)
    HasRightDual.exact).symm

namespace RibbonCategory

variable [RibbonCategory C]

/-- The trace in a ribbon category: twist, cross and close. -/
lemma catTrace_eq {X : C} (f : X ⟶ X) :
    catTrace f = η_ X Xᘁ ≫ (f ≫ (twist X).hom) ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  have e : (f ≫ (PivotalCategory.pivotalIso X).hom) =
      (f ≫ (twist X).hom) ≫ drinfeldMorphism X := by
    simp [PivotalCategory.pivotalIso, RibbonCategory.pivotalIso]
  rw [catTrace, leftQuantumTrace, e, comp_whiskerRight, Category.assoc,
    drinfeldMorphism_whiskerRight_comp_evaluation]

/-- The right trace in a ribbon category: untwist, cross the other way and close. -/
lemma rightCatTrace_eq {X : C} (f : X ⟶ X) :
    rightCatTrace f =
      η_ X Xᘁ ≫ ((twist X).inv ≫ f) ▷ Xᘁ ≫ (β_ Xᘁ X).inv ≫ ε_ X Xᘁ := by
  have e : (PivotalCategory.pivotalIso X).inv ≫ f =
      inv (drinfeldMorphism X) ≫ (twist X).inv ≫ f := by
    simp [PivotalCategory.pivotalIso, RibbonCategory.pivotalIso]
  rw [rightCatTrace, rightQuantumTrace, e, coevaluation_rightDual_eq]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id_assoc]
  rw [← BraidedCategory.braiding_inv_naturality_left_assoc]

/-- A double twist turns one crossing in front of the evaluation into the other. -/
lemma double_twist_comp_evaluation (X : C) :
    ((twist X).hom ≫ (twist X).hom) ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ =
      (β_ Xᘁ X).inv ≫ ε_ X Xᘁ := by
  rw [Iso.eq_inv_comp]
  have n := twist_naturality (ε_ X Xᘁ)
  rw [twist_tensorUnit, Iso.refl_hom, Category.comp_id, twist_tensor, twist_rightDual,
    tensorHom_def'] at n
  simp only [Category.assoc] at n
  rw [rightAdjointMate_comp_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc] at n
  exact n.symm

/-- The two traces of a ribbon category agree. -/
instance isSpherical : IsSpherical C where
  trace_eq {X} f := by
    rw [catTrace_eq, rightCatTrace_eq, ← double_twist_comp_evaluation, ← comp_whiskerRight_assoc,
      Category.assoc, twist_naturality_assoc, Iso.inv_hom_id_assoc]

end RibbonCategory

end Canon
