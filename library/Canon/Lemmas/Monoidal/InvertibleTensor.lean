import Canon.Lemmas.Monoidal.InvertibleComposite
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Tensor products of morphisms between invertible objects

Tensoring with an invertible object is faithful and reflects isomorphisms; so in a braided
monoidal category both factors of an isomorphism through an invertible object are isomorphisms,
and so are both factors of a tensor product of morphisms that is an isomorphism between tensor
products of invertible objects.

## Main results

* `CategoryTheory.MonoidalCategory.faithful_tensorLeft_of_iso`
* `CategoryTheory.MonoidalCategory.isIso_and_isIso_of_isIso_comp_of_invertible`
* `CategoryTheory.MonoidalCategory.isIso_and_isIso_of_isIso_tensorHom`
-/

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Tensoring on the left with an object that has a left inverse is faithful. -/
theorem faithful_tensorLeft_of_iso {w w' : C} (e : w' ⊗ w ≅ 𝟙_ C) :
    (tensorLeft w).Faithful := by
  have : (tensorLeft (w' ⊗ w)).Faithful :=
    Functor.Faithful.of_iso ((curriedTensor C).mapIso e ≪≫ leftUnitorNatIso C).symm
  have := Functor.Faithful.of_iso (tensorLeftTensor w' w)
  exact Functor.Faithful.of_comp (tensorLeft w) (tensorLeft w')

/-- A morphism is an isomorphism as soon as its whiskering with an object that has a right inverse
is one. -/
theorem isIso_of_isIso_whiskerRight_of_iso {u u' x y : C} (e : u ⊗ u' ≅ 𝟙_ C) (f : x ⟶ y)
    [IsIso (f ▷ u)] : IsIso f := by
  have : IsIso (f ▷ (u ⊗ u')) := by
    rw [whiskerRight_tensor]
    infer_instance
  have : IsIso (f ▷ 𝟙_ C) := by
    have h : f ▷ 𝟙_ C = x ◁ e.inv ≫ f ▷ (u ⊗ u') ≫ y ◁ e.hom := by
      rw [← whisker_exchange, ← whiskerLeft_comp_assoc, e.inv_hom_id, whiskerLeft_id,
        Category.id_comp]
    rw [h]
    infer_instance
  have h : f = (ρ_ x).inv ≫ f ▷ 𝟙_ C ≫ (ρ_ y).hom := by simp
  rw [h]
  infer_instance

/-- A tensor product of two invertible objects is invertible. -/
theorem exists_tensor_iso_of_invertible {x y : C} (hx : ∃ x', Nonempty (x ⊗ x' ≅ 𝟙_ C))
    (hy : ∃ y', Nonempty (y ⊗ y' ≅ 𝟙_ C)) : ∃ z, Nonempty ((x ⊗ y) ⊗ z ≅ 𝟙_ C) := by
  obtain ⟨x', ⟨ex⟩⟩ := hx
  obtain ⟨y', ⟨ey⟩⟩ := hy
  exact ⟨y' ⊗ x', ⟨α_ x y (y' ⊗ x') ≪≫
    whiskerLeftIso x ((α_ y y' x').symm ≪≫ whiskerRightIso ey x' ≪≫ λ_ x') ≪≫ ex⟩⟩

variable [BraidedCategory C]

/-- Both factors of an isomorphism out of an invertible object through an invertible object are
isomorphisms. -/
theorem isIso_and_isIso_of_isIso_comp_of_invertible {x y z : C}
    (hx : ∃ x', Nonempty (x ⊗ x' ≅ 𝟙_ C)) (hy : ∃ y', Nonempty (y ⊗ y' ≅ 𝟙_ C))
    (f : x ⟶ y) (g : y ⟶ z) [IsIso (f ≫ g)] : IsIso f ∧ IsIso g := by
  obtain ⟨x', ⟨ex⟩⟩ := hx
  obtain ⟨y', ⟨ey⟩⟩ := hy
  have : (tensorLeft y').Faithful := faithful_tensorLeft_of_iso ey
  have : (tensorLeft x).Faithful := faithful_tensorLeft_of_iso (β_ x' x ≪≫ ex)
  exact isIso_and_isIso_of_isIso_comp (β_ y' y ≪≫ ey) f g

/-- If a tensor product of two morphisms is an isomorphism and their ends are invertible, both
morphisms are isomorphisms. -/
theorem isIso_and_isIso_of_isIso_tensorHom {x₀ y₀ x₁ y₁ : C}
    (hx₀ : ∃ w, Nonempty (x₀ ⊗ w ≅ 𝟙_ C)) (hy₀ : ∃ w, Nonempty (y₀ ⊗ w ≅ 𝟙_ C))
    (hx₁ : ∃ w, Nonempty (x₁ ⊗ w ≅ 𝟙_ C)) (f₀ : x₀ ⟶ y₀) (f₁ : x₁ ⟶ y₁)
    [IsIso (f₀ ⊗ₘ f₁)] : IsIso f₀ ∧ IsIso f₁ := by
  have : IsIso (f₀ ▷ x₁ ≫ y₀ ◁ f₁) := by
    rw [← tensorHom_def]
    infer_instance
  obtain ⟨h₀, h₁⟩ := isIso_and_isIso_of_isIso_comp_of_invertible
    (exists_tensor_iso_of_invertible hx₀ hx₁) (exists_tensor_iso_of_invertible hy₀ hx₁)
    (f₀ ▷ x₁) (y₀ ◁ f₁)
  obtain ⟨v, ⟨ev⟩⟩ := hx₁
  obtain ⟨w, ⟨ew⟩⟩ := hy₀
  have hf₀ := isIso_of_isIso_whiskerRight_of_iso ev f₀
  have : IsIso (f₁ ▷ y₀) := by
    have h : f₁ ▷ y₀ = (β_ x₁ y₀).hom ≫ y₀ ◁ f₁ ≫ (β_ y₁ y₀).inv := by
      rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h]
    infer_instance
  exact ⟨hf₀, isIso_of_isIso_whiskerRight_of_iso ew f₁⟩

end CategoryTheory.MonoidalCategory
