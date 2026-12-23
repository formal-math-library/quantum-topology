import Canon.Other.Proofs.Lemmas.Category.Pivotal.Rotation

/-!
# Rotation and the closing of a pair

In a spherical category the two ways of closing a state of an object and its dual give the same
scalar, and in any pivotal category bending a factor across a pairing may be done from either
side.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

open PivotalCategory (pivotalIso)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Every morphism between right duals is the mate of a morphism. -/
theorem exists_rightAdjointMate_eq [PivotalCategory C] {X Y : C} (g : (Yᘁ : C) ⟶ Xᘁ) :
    ∃ f : X ⟶ Y, fᘁ = g := by
  refine ⟨(pivotalIso X).hom ≫ gᘁ ≫ (pivotalIso Y).inv, ?_⟩
  have h := PivotalCategory.pivotalIso_naturality g
  rw [comp_rightAdjointMate, comp_rightAdjointMate, ← pivotalIso_rightDual, Category.assoc,
    ← reassoc_of% h, pivotalIso_rightDual, ← comp_rightAdjointMate, Iso.hom_inv_id,
    rightAdjointMate_id, Category.comp_id]

variable [PivotalCategory C]

/-- In a spherical category a state of an object and its dual is closed to the same scalar on
either side. -/
theorem rotateHom_comp_evaluation [IsSpherical C] {X : C} (f : 𝟙_ C ⟶ X ⊗ Xᘁ) :
    rotateHom f ≫ ε_ X Xᘁ = f ≫ pivotalEvaluation X := by
  obtain ⟨g, rfl⟩ := exists_eq_coevaluation_comp f
  obtain ⟨h, rfl⟩ := exists_rightAdjointMate_eq g
  rw [rotateHom_comp_whiskerLeft, rotateHom_coevaluation]
  conv_rhs => rw [coevaluation_comp_rightAdjointMate]
  rw [Category.assoc, rightAdjointMate_comp_evaluation h]
  have ht : catTrace h = rightCatTrace h := IsSpherical.trace_eq h
  simp only [catTrace, rightCatTrace, leftQuantumTrace, rightQuantumTrace] at ht
  simp only [pivotalCoevaluation, pivotalEvaluation, Category.assoc]
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, ← ht]

end Canon
