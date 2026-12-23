/-
Tensoring with an invertible object: it preserves dimensions of spaces of morphisms, hence
simple objects of a semisimple multitensor category.
-/
import Canon.TensorCat.Invertible
import Canon.Lemmas.TensorCat.FusionMultiplicity

/-!
# Tensor products with invertible objects

Let `(X, Y)` be an exact pairing in a linear monoidal category.

* `TensorCat.finrank_tensorLeft_hom`: if the evaluation `Y ⊗ X ⟶ 𝟙` is an isomorphism, then
  `dim Hom(X ⊗ Z, X ⊗ W) = dim Hom(Z, W)`.
* `TensorCat.finrank_tensorRight_hom`: if the coevaluation `𝟙 ⟶ X ⊗ Y` is an isomorphism, then
  `dim Hom(Z ⊗ X, W ⊗ X) = dim Hom(Z, W)`.
* `TensorCat.IsInvertible.simple_tensor_left`, `TensorCat.IsInvertible.simple_tensor_right`: in a
  semisimple multitensor category over an algebraically closed field, the tensor product of an
  invertible object with a simple object is simple.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- If `(X, Y)` is an exact pairing whose evaluation is an isomorphism, tensoring on the left
with `X` preserves the dimensions of the spaces of morphisms. -/
theorem finrank_tensorLeft_hom (X Y : C) [ExactPairing X Y] [IsIso (ε_ X Y)] (Z W : C) :
    finrank k (X ⊗ Z ⟶ X ⊗ W) = finrank k (Z ⟶ W) := by
  rw [← (Semisimple.tensorLeftHomLinearEquiv (k := k) (X ⊗ Z) X Y W).finrank_eq]
  exact (Linear.homCongr k ((α_ Y X Z).symm ≪≫ whiskerRightIso (asIso (ε_ X Y)) Z ≪≫ λ_ Z)
    (Iso.refl W)).finrank_eq

/-- If `(X, Y)` is an exact pairing whose coevaluation is an isomorphism, tensoring on the right
with `X` preserves the dimensions of the spaces of morphisms. -/
theorem finrank_tensorRight_hom (X Y : C) [ExactPairing X Y] [IsIso (η_ X Y)] (Z W : C) :
    finrank k (Z ⊗ X ⟶ W ⊗ X) = finrank k (Z ⟶ W) := by
  rw [(Semisimple.tensorRightHomLinearEquiv (k := k) Z X Y (W ⊗ X)).finrank_eq]
  exact (Linear.homCongr k (Iso.refl Z)
    (α_ W X Y ≪≫ whiskerLeftIso W (asIso (η_ X Y)).symm ≪≫ ρ_ W)).finrank_eq

end Linear

section Multitensor

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

include k in
/-- In a semisimple multitensor category over an algebraically closed field, the tensor product
`X ⊗ Z` of an invertible object `X` with a simple object `Z` is simple. -/
theorem IsInvertible.simple_tensor_left {X : C} (hX : IsInvertible X) (Z : C) [Simple Z] :
    Simple (X ⊗ Z) := by
  obtain ⟨Y, _, _, _⟩ := hX
  refine simple_of_finrank_end_eq_one k (X ⊗ Z) ?_
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [finrank_tensorLeft_hom k X Y, finrank_endomorphism_simple_eq_one k Z]

include k in
/-- In a semisimple multitensor category over an algebraically closed field, the tensor product
`Z ⊗ X` of a simple object `Z` with an invertible object `X` is simple. -/
theorem IsInvertible.simple_tensor_right {X : C} (hX : IsInvertible X) (Z : C) [Simple Z] :
    Simple (Z ⊗ X) := by
  obtain ⟨Y, _, _, _⟩ := hX
  refine simple_of_finrank_end_eq_one k (Z ⊗ X) ?_
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [finrank_tensorRight_hom k X Y, finrank_endomorphism_simple_eq_one k Z]

end Multitensor

end TensorCat
