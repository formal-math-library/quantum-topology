import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.TensorCat.RibbonStructure

/-!
# Ribbon structures and the choice of duals

The condition `(θ_X)^* = θ_{X^*}` on a ribbon structure `θ` is one on every dual of every object:
it does not depend on the duals that are chosen.

## Main results

* `TensorCat.RibbonStructure.exists_twist_eq_iff_forall_exactPairing`: the twists of ribbon
  structures, with the condition on duals for all duals of all objects.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- An automorphism `θ` of the identity functor is the twist of a ribbon structure if and only if
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` for all objects `X` and `Y`, and `θ_Y` is the dual
morphism of `θ_X` for every dual `Y` of every object `X`: the evaluation `Y ⊗ X ⟶ 𝟙` takes
`θ_Y ⊗ id` and `id ⊗ θ_X` to the same morphism.  The duals chosen in `C` play no part. -/
theorem RibbonStructure.exists_twist_eq_iff_forall_exactPairing (θ : 𝟭 C ≅ 𝟭 C) :
    (∃ r : RibbonStructure C, r.twist = θ) ↔
      (∀ X Y : C, θ.hom.app (X ⊗ Y) =
        (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y)) ∧
      ∀ (X Y : C) [ExactPairing X Y],
        θ.hom.app Y ▷ X ≫ ε_ X Y = Y ◁ θ.hom.app X ≫ ε_ X Y := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.isRibbon.1, fun X Y _ => r.isRibbon.whiskerRight_app_comp_evaluation X Y⟩
  · exact fun h => ⟨⟨θ, h.1, fun X => rightAdjointMate_app_of_exactPairing θ X Xᘁ (h.2 X Xᘁ)⟩, rfl⟩

end TensorCat
