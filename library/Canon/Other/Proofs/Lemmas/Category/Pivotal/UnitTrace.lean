import Canon.Other.Proofs.Lemmas.Category.Pivotal

/-!
# The trace on endomorphisms of the unit object

An endomorphism of the unit is its own trace, so the only negligible one is zero.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

open PivotalCategory (pivotalIso)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

/-- An endomorphism of the unit is its own trace. -/
theorem catTrace_unit (s : 𝟙_ C ⟶ 𝟙_ C) : catTrace s = s := by
  have hη : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (𝟙_ C) ◁ (unitRightDualIso C).hom = (ρ_ (𝟙_ C)).inv := by
    have := @coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C)
      hasRightDualUnit (RightRigidCategory.rightDual _) (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at this
    exact this
  have hs : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ s ▷ (𝟙_ C)ᘁ = s ≫ η_ (𝟙_ C) (𝟙_ C)ᘁ := by
    rw [← cancel_mono ((𝟙_ C) ◁ (unitRightDualIso C).hom), Category.assoc, ← whisker_exchange,
      ← Category.assoc, hη, Category.assoc, hη, rightUnitor_inv_naturality]
  rw [catTrace, leftQuantumTrace, comp_whiskerRight, Category.assoc, reassoc_of% hs]
  exact (congrArg (s ≫ ·) catDim_unit).trans (Category.comp_id s)

/-- The only negligible endomorphism of the unit is zero. -/
theorem eq_zero_of_isNegligible_unit [Preadditive C] {s : 𝟙_ C ⟶ 𝟙_ C} (h : IsNegligible s) :
    s = 0 := by
  have h1 := h (𝟙 _)
  rwa [Category.id_comp, catTrace_unit] at h1

end Canon
