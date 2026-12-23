/-
The twist of a braided pivotal category satisfies the balancing axiom.
-/
import Canon.TensorCat.PivotalTwist
import Canon.Lemmas.TensorCat.TwistedPairing

/-!
# The twist of a braided pivotal category is balanced

An automorphism `θ` of the identity functor of a braided monoidal category with duals is a
twist exactly when `ψ = u ∘ θ` is compatible with the tensor product, where `u` is the Drinfeld
morphism (`TensorCat.isTwist_iff_comp_drinfeldMorphism_tensor`). For the twist
`TensorCat.pivotalTwist C` of a braided pivotal category, `ψ` is the pivotal structure, so
that `TensorCat.pivotalTwist C` satisfies the balancing axiom:
`TensorCat.isTwist_pivotalTwist`.  The inverse of a twist is a twist for the reverse braiding:
`TensorCat.IsTwist.symm_reverseBraiding`.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace TensorCat

/-- The inverse of a twist is a twist for the reverse braiding `c_{Y,X}⁻¹`: from
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` it follows that
`θ_{X ⊗ Y}⁻¹ = (θ_X⁻¹ ⊗ θ_Y⁻¹) ∘ c_{X,Y}⁻¹ ∘ c_{Y,X}⁻¹`. -/
theorem IsTwist.symm_reverseBraiding {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) :
    @IsTwist C _ _ (reverseBraiding C) θ.symm := fun X Y => by
  change θ.inv.app (X ⊗ Y) = (β_ Y X).inv ≫ (β_ X Y).inv ≫ (θ.inv.app X ⊗ₘ θ.inv.app Y)
  rw [← cancel_mono (θ.hom.app (X ⊗ Y)), Iso.inv_hom_id_app, h X Y]
  simp only [Category.assoc, Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
  simp

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The twist of a braided pivotal category followed by the Drinfeld morphism is the pivotal
structure: `u_X ∘ θ_X = ψ_X`. -/
theorem pivotalTwist_hom_app_comp_drinfeldMorphism (X : C) :
    (pivotalTwist C pivotalIso pivotalIso_naturality).hom.app X ≫ drinfeldMorphism X =
      (PivotalCategoryB.pivotalIso X).hom := by
  simp [pivotalTwist]

/-- The twist of a braided pivotal category is a twist: it satisfies the balancing axiom
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`. -/
theorem isTwist_pivotalTwist : IsTwist (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  isTwist_of_comp_drinfeldMorphism_tensor _ fun X Y => by
    rw [pivotalTwist_hom_app_comp_drinfeldMorphism, pivotalTwist_hom_app_comp_drinfeldMorphism,
      pivotalTwist_hom_app_comp_drinfeldMorphism, PivotalCategoryB.pivotalIso_tensor]

end TensorCat
