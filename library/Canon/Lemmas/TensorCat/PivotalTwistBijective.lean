/-
Natural isomorphisms to the double dual are the automorphisms of the identity functor.
-/
import Canon.TensorCat.PivotalTwist
import Canon.Lemmas.TensorCat.TwistedPairing

/-!
# Pivotal structures and twists

In a braided category with duals `ψ = u ∘ θ`, with the Drinfeld morphism `u`, is a bijection between
the natural isomorphisms `ψ` to the double dual and the automorphisms `θ` of the identity functor.
The pivotal structures among the `ψ` belong to the twists among the `θ`.

## Main results

* `TensorCat.bijective_pivotalTwist`: the bijection.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

/-- **Natural isomorphisms to the double dual** correspond to the automorphisms of the identity
functor, and `pivotalTwist C ψ` is a twist exactly if `ψ` is compatible with the tensor product. -/
theorem bijective_pivotalTwist (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] :
    Function.Bijective (fun ψ : {ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C) // ∀ (X Y : C) (f : X ⟶ Y),
        f ≫ (ψ Y).hom = (ψ X).hom ≫ rightAdjointMate (rightAdjointMate f)} =>
      pivotalTwist C ψ.1 (ψ.2 _ _)) ∧
    ∀ (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)) (hψ : ∀ {X Y : C} (f : X ⟶ Y),
        f ≫ (ψ Y).hom = (ψ X).hom ≫ rightAdjointMate (rightAdjointMate f)),
      IsTwist (pivotalTwist C ψ hψ) ↔ ∀ X Y : C,
        (ψ (X ⊗ Y)).hom ≫ doubleDualTensorHom X Y = (ψ X).hom ⊗ₘ (ψ Y).hom := by
  have h (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)) (hψ : ∀ {X Y : C} (f : X ⟶ Y),
      f ≫ (ψ Y).hom = (ψ X).hom ≫ rightAdjointMate (rightAdjointMate f)) (X : C) :
      (pivotalTwist C ψ hψ).hom.app X ≫ drinfeldMorphism X = (ψ X).hom := by
    simp [pivotalTwist]
  refine ⟨⟨fun ψ ψ' e => Subtype.ext (funext fun X => Iso.ext ?_), fun θ =>
    ⟨⟨fun X => θ.app X ≪≫ @asIso _ _ X _ (drinfeldMorphism X) inferInstance, fun X Y f => ?_⟩,
      ?_⟩⟩, fun ψ hψ => ?_⟩
  · rw [← h ψ.1 (ψ.2 _ _), ← h ψ'.1 (ψ'.2 _ _)]
    exact congrArg (fun t : 𝟭 C ≅ 𝟭 C => t.hom.app X ≫ drinfeldMorphism X) e
  · simpa using twist_comp_drinfeldMorphism_naturality θ f
  · ext X
    rw [← cancel_mono (drinfeldMorphism X), h]
    rfl
  · simp only [isTwist_iff_comp_drinfeldMorphism_tensor, h]

end TensorCat
