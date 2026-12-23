/-
Invertible objects of a monoidal category: objects isomorphic to them, the unit object, tensor
products, left duals, images under monoidal functors; a zero object is not invertible.
-/
import Canon.TensorCat.Invertible
import Canon.Lemmas.CategoryTheory.TensorInverse
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Operations on invertible objects

An object of a monoidal category is invertible, `TensorCat.IsInvertible`, exactly when it has a
two-sided inverse for the tensor product up to isomorphism. Hence:

* `TensorCat.IsInvertible.of_tensorIso`: an object with a two-sided tensor inverse is
  invertible;
* `TensorCat.IsInvertible.of_iso`: an object isomorphic to an invertible object is invertible;
* `TensorCat.IsInvertible.unit`: the unit object is invertible;
* `TensorCat.IsInvertible.tensor`: a tensor product of invertible objects is invertible;
* `TensorCat.IsInvertible.of_rightDual`: an object with an invertible right dual is invertible;
* `TensorCat.IsInvertible.map`: monoidal functors preserve invertible objects;
* `TensorCat.not_isInvertible_of_isZero`: in a monoidal preadditive category whose unit object
  is not zero, a zero object is not invertible.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u v₂ u₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object with a two-sided inverse for the tensor product is invertible. -/
theorem IsInvertible.of_tensorIso {X Y : C} (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) :
    IsInvertible X :=
  (exists_exactPairing_isIso_iff X).2 ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩

/-- An object isomorphic to an invertible object is invertible. -/
theorem IsInvertible.of_iso {X X' : C} (h : IsInvertible X) (i : X ≅ X') :
    IsInvertible X' := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff X).1 h
  exact IsInvertible.of_tensorIso (tensorIsoUnitOfIso i.symm e₁) (tensorIsoUnitOfIso' i.symm e₂)

/-- The unit object is invertible. -/
theorem IsInvertible.unit : IsInvertible (𝟙_ C) :=
  IsInvertible.of_tensorIso (λ_ (𝟙_ C)) (λ_ (𝟙_ C))

/-- The tensor product of two invertible objects is invertible. -/
theorem IsInvertible.tensor {X X' : C} (h : IsInvertible X) (h' : IsInvertible X') :
    IsInvertible (X ⊗ X') := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff X).1 h
  obtain ⟨Y', ⟨e₁'⟩, ⟨e₂'⟩⟩ := (exists_exactPairing_isIso_iff X').1 h'
  exact IsInvertible.of_tensorIso (tensorIsoUnitTensor e₁ e₁') (tensorIsoUnitTensor e₂' e₂)

/-- An object with an invertible right dual is invertible: it is isomorphic to the tensor
inverse of its dual. -/
theorem IsInvertible.of_rightDual {X Y : C} [ExactPairing X Y] (h : IsInvertible Y) :
    IsInvertible X := by
  obtain ⟨Z, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff Y).1 h
  obtain ⟨i⟩ :=
    ExactPairing.nonempty_leftDual_iso_of_tensorIso (X := Y) (Y := Z) (Z := X) e₁ e₂
  exact (IsInvertible.of_tensorIso e₂ e₁).of_iso i.symm

/-- A monoidal functor maps invertible objects to invertible objects. -/
theorem IsInvertible.map {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] {X : C} (h : IsInvertible X) : IsInvertible (F.obj X) := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff X).1 h
  exact IsInvertible.of_tensorIso (Functor.Monoidal.mapTensorIsoUnit F e₁)
    (Functor.Monoidal.mapTensorIsoUnit F e₂)

/-- In a monoidal preadditive category whose unit object is not zero, a zero object is not
invertible. -/
theorem not_isInvertible_of_isZero [Preadditive C] [MonoidalPreadditive C] {X : C}
    (hX : IsZero X) (h1 : 𝟙 (𝟙_ C) ≠ 0) : ¬ IsInvertible X := by
  intro h
  obtain ⟨Y, ⟨e₁⟩, -⟩ := (exists_exactPairing_isIso_iff X).1 h
  apply h1
  have h0 : 𝟙 (X ⊗ Y) = 0 := by
    rw [← id_whiskerRight, hX.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]
  rw [← e₁.inv_hom_id, ← Category.id_comp e₁.hom, h0, zero_comp, comp_zero]

end TensorCat
