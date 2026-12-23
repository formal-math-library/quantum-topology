/-
Invertible objects and pointed categories under monoidal equivalences.
-/
import Canon.TensorCat.Invertible
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.CategoryTheory.TensorInverse

/-!
# Pointedness is invariant under tensor equivalence

A monoidal equivalence reflects invertible objects and preserves simple objects, so a
category monoidally equivalent to a pointed category is pointed.

* `TensorCat.isInvertible_of_isInvertible_map`: if `F` is a monoidal equivalence and `F X` is
  invertible, then `X` is invertible.
* `TensorCat.IsPointed.of_isEquivalence`: the source of a monoidal equivalence into a pointed
  category is pointed.
* `TensorCat.IsPointed.of_isTensorEquivalent`, `TensorCat.isPointed_iff_of_isTensorEquivalent`:
  tensor equivalent categories are pointed together.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ u₁ v₂ u₂

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal equivalence reflects invertible objects: a tensor inverse of `F X` is the image
of an object, which is a tensor inverse of `X` because `F` is full and faithful. -/
theorem isInvertible_of_isInvertible_map (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] {X : C}
    (h : IsInvertible (F.obj X)) : IsInvertible X := by
  obtain ⟨Z, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff (F.obj X)).1 h
  let i : F.obj (F.objPreimage Z) ≅ Z := F.objObjPreimageIso Z
  refine (exists_exactPairing_isIso_iff X).2
    ⟨F.objPreimage Z, ⟨F.preimageIso ?_⟩, ⟨F.preimageIso ?_⟩⟩
  · exact (Functor.Monoidal.μIso F X (F.objPreimage Z)).symm ≪≫ whiskerLeftIso (F.obj X) i ≪≫
      e₁ ≪≫ Functor.Monoidal.εIso F
  · exact (Functor.Monoidal.μIso F (F.objPreimage Z) X).symm ≪≫ whiskerRightIso i (F.obj X) ≪≫
      e₂ ≪≫ Functor.Monoidal.εIso F

variable [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- The source of a monoidal equivalence into a pointed category is pointed. -/
theorem IsPointed.of_isEquivalence (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]
    (h : IsPointed D) : IsPointed C := by
  intro X hX
  exact isInvertible_of_isInvertible_map F (h (F.obj X) (simple_obj F X))

end Monoidal

section Tensor

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A category tensor equivalent to a pointed category is pointed. -/
theorem IsPointed.of_isTensorEquivalent (h : IsTensorEquivalent k C D) (hD : IsPointed D) :
    IsPointed C := by
  obtain ⟨F, _, -, _⟩ := h
  exact IsPointed.of_isEquivalence F hD

/-- A category to which a pointed category is tensor equivalent is pointed. -/
theorem IsPointed.of_isTensorEquivalent' (h : IsTensorEquivalent k C D) (hC : IsPointed C) :
    IsPointed D :=
  IsPointed.of_isTensorEquivalent h.symm hC

/-- Tensor equivalent categories are pointed together. -/
theorem isPointed_iff_of_isTensorEquivalent (h : IsTensorEquivalent k C D) :
    IsPointed C ↔ IsPointed D :=
  ⟨IsPointed.of_isTensorEquivalent' h, IsPointed.of_isTensorEquivalent h⟩

end Tensor

end TensorCat
