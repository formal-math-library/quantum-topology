import Canon.TensorCat.TensorIdeal

/-!
# First properties of tensor ideals

Membership in a tensor ideal `I` of a linear monoidal category is stable under composition on
either side, under tensor product with a morphism on either side and under whiskering; two
tensor ideals with the same members are equal.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C)

/-- Two tensor ideals with the same members are equal. -/
theorem ext' {I J : TensorIdeal k C} (h : ∀ X Y, I.hom X Y = J.hom X Y) : I = J := by
  cases I
  cases J
  congr
  funext X Y
  exact h X Y

theorem comp_mem_left {X Y Z : C} (γ : Z ⟶ X) {α : X ⟶ Y} (hα : α ∈ I.hom X Y) :
    γ ≫ α ∈ I.hom Z Y :=
  (I.comp_mem hα 0 γ).1

theorem comp_mem_right {X Y Z : C} {α : X ⟶ Y} (hα : α ∈ I.hom X Y) (β : Y ⟶ Z) :
    α ≫ β ∈ I.hom X Z :=
  (I.comp_mem hα β 0).2

theorem tensorHom_mem_left {X Y Z T : C} {α : X ⟶ Y} (hα : α ∈ I.hom X Y) (β : Z ⟶ T) :
    α ⊗ₘ β ∈ I.hom (X ⊗ Z) (Y ⊗ T) :=
  (I.tensor_mem hα β).1

theorem tensorHom_mem_right {X Y Z T : C} (β : Z ⟶ T) {α : X ⟶ Y} (hα : α ∈ I.hom X Y) :
    β ⊗ₘ α ∈ I.hom (Z ⊗ X) (T ⊗ Y) :=
  (I.tensor_mem hα β).2

theorem whiskerLeft_mem (Z : C) {X Y : C} {α : X ⟶ Y} (hα : α ∈ I.hom X Y) :
    Z ◁ α ∈ I.hom (Z ⊗ X) (Z ⊗ Y) := by
  simpa using I.tensorHom_mem_right (𝟙 Z) hα

theorem whiskerRight_mem {X Y : C} {α : X ⟶ Y} (hα : α ∈ I.hom X Y) (Z : C) :
    α ▷ Z ∈ I.hom (X ⊗ Z) (Y ⊗ Z) := by
  simpa using I.tensorHom_mem_left hα (𝟙 Z)

end TensorIdeal

end CategoryTheory
