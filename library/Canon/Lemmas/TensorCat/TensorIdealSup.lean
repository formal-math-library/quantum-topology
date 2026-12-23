/-
Sums of tensor ideals.
-/
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Canon.TensorCat.TensorIdeal

/-!
# Sums of tensor ideals

For a family `J i` of tensor ideals of a linear monoidal category, the sums of the subspaces
`(J i).hom X Y` are stable under composition and under tensor products with arbitrary
morphisms: they are the morphism spaces of a tensor ideal, the sum of the family.
-/

universe w v u

namespace CategoryTheory

namespace TensorIdeal

open MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {ι : Sort*} (J : ι → TensorIdeal k C)

/-- Composites of a member of a sum of tensor ideals with arbitrary morphisms are members of
the sum. -/
theorem iSup_comp_mem {X Y Z : C} {α : X ⟶ Y} (hα : α ∈ ⨆ i, (J i).hom X Y) (β : Y ⟶ Z)
    (γ : Z ⟶ X) : γ ≫ α ∈ ⨆ i, (J i).hom Z Y ∧ α ≫ β ∈ ⨆ i, (J i).hom X Z := by
  refine Submodule.iSup_induction (fun i => (J i).hom X Y)
    (motive := fun α => γ ≫ α ∈ ⨆ i, (J i).hom Z Y ∧ α ≫ β ∈ ⨆ i, (J i).hom X Z) hα
    (fun i a ha => ⟨Submodule.mem_iSup_of_mem i ((J i).comp_mem ha β γ).1,
      Submodule.mem_iSup_of_mem i ((J i).comp_mem ha β γ).2⟩) ?_ (fun a b ha hb => ?_)
  · rw [Limits.comp_zero, Limits.zero_comp]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · rw [Preadditive.comp_add, Preadditive.add_comp]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩

/-- Tensor products of a member of a sum of tensor ideals with arbitrary morphisms are members
of the sum. -/
theorem iSup_tensor_mem {X Y Z T : C} {α : X ⟶ Y} (hα : α ∈ ⨆ i, (J i).hom X Y) (β : Z ⟶ T) :
    α ⊗ₘ β ∈ ⨆ i, (J i).hom (X ⊗ Z) (Y ⊗ T) ∧ β ⊗ₘ α ∈ ⨆ i, (J i).hom (Z ⊗ X) (T ⊗ Y) := by
  refine Submodule.iSup_induction (fun i => (J i).hom X Y)
    (motive := fun α => α ⊗ₘ β ∈ ⨆ i, (J i).hom (X ⊗ Z) (Y ⊗ T) ∧
      β ⊗ₘ α ∈ ⨆ i, (J i).hom (Z ⊗ X) (T ⊗ Y)) hα
    (fun i a ha => ⟨Submodule.mem_iSup_of_mem i ((J i).tensor_mem ha β).1,
      Submodule.mem_iSup_of_mem i ((J i).tensor_mem ha β).2⟩) ?_ (fun a b ha hb => ?_)
  · rw [MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · rw [MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩

end TensorIdeal

end CategoryTheory
