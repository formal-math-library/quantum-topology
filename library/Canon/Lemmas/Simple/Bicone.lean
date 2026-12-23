/-
Simple objects and binary bicones: a simple object is not a direct sum of two simple objects,
and an object whose tensor square is such a direct sum has no inverse.
-/
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Simple

/-!
# Simple objects are indecomposable

Lemmas over Mathlib alone about simple objects in a category with zero morphisms and binary
bicones (candidate direct sums), and about tensor products with such direct sums in a
preadditive monoidal category.
-/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- In a binary bicone on two objects, the second of which has a non-zero identity, the first
inclusion is not an isomorphism: otherwise the second projection would vanish. -/
theorem BinaryBicone.not_isIso_inl {P Q : C} (b : BinaryBicone P Q) (hQ : 𝟙 Q ≠ 0) :
    ¬ IsIso b.inl := by
  intro h
  have hsnd : b.snd = 0 := by
    have h1 : b.inl ≫ b.snd = b.inl ≫ 0 := by rw [b.inl_snd, comp_zero]
    exact (cancel_epi b.inl).1 h1
  have h2 := b.inr_snd
  rw [hsnd, comp_zero] at h2
  exact hQ h2.symm

/-- If the point of a binary bicone is simple, then one of the two summands has a zero
identity morphism (it is a zero object). -/
theorem BinaryBicone.id_eq_zero_of_simple_pt {P Q : C} (b : BinaryBicone P Q)
    (h : Simple b.pt) : 𝟙 P = 0 ∨ 𝟙 Q = 0 := by
  by_cases h0 : b.inl = 0
  · left
    have h1 := b.inl_fst
    rw [h0, zero_comp] at h1
    exact h1.symm
  · right
    by_contra hQ
    exact BinaryBicone.not_isIso_inl b hQ ((Simple.mono_isIso_iff_nonzero b.inl).mpr h0)

/-- The point of a binary bicone on two simple objects is not simple: a simple object is not
the direct sum of two simple objects. -/
theorem not_simple_binaryBicone_pt {P Q : C} [Simple P] [Simple Q] (b : BinaryBicone P Q) :
    ¬ Simple b.pt := by
  intro h
  rcases BinaryBicone.id_eq_zero_of_simple_pt b h with h0 | h0
  · exact id_nonzero P h0
  · exact id_nonzero Q h0

/-- An object isomorphic to one with zero identity has zero identity. -/
theorem id_eq_zero_of_iso {A B : C} (i : A ≅ B) (h : 𝟙 A = 0) : 𝟙 B = 0 := by
  have h1 : 𝟙 B = i.inv ≫ 𝟙 A ≫ i.hom := by simp
  rw [h1, h, zero_comp, comp_zero]

end ZeroMorphisms

section Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- Tensoring on the left with any object kills an object with zero identity. -/
theorem id_tensor_eq_zero_of_id_eq_zero (A : C) {B : C} (h : 𝟙 B = 0) : 𝟙 (A ⊗ B) = 0 := by
  rw [← whiskerLeft_id, h, MonoidalPreadditive.whiskerLeft_zero]

/-- The bicone obtained from a binary bicone by tensoring on the right with an object. -/
def BinaryBicone.whiskerRight {P Q : C} (b : BinaryBicone P Q) (Z : C) :
    BinaryBicone (P ⊗ Z) (Q ⊗ Z) where
  pt := b.pt ⊗ Z
  fst := b.fst ▷ Z
  snd := b.snd ▷ Z
  inl := b.inl ▷ Z
  inr := b.inr ▷ Z
  inl_fst := by rw [← comp_whiskerRight, b.inl_fst, id_whiskerRight]
  inl_snd := by rw [← comp_whiskerRight, b.inl_snd, MonoidalPreadditive.zero_whiskerRight]
  inr_fst := by rw [← comp_whiskerRight, b.inr_fst, MonoidalPreadditive.zero_whiskerRight]
  inr_snd := by rw [← comp_whiskerRight, b.inr_snd, id_whiskerRight]

/-- Let the unit object be simple and let `X ⊗ X` be the point of a bicone on the unit and an
object `δ` with `X ⊗ δ ≅ X`.  Then `X` has no right inverse: no object `Y` has
`X ⊗ Y ≅ 𝟙`.  In particular `X` is not an invertible object. -/
theorem isEmpty_tensor_iso_unit_of_square {X δ : C} [Simple (𝟙_ C)] (b : BinaryBicone (𝟙_ C) δ)
    (e : X ⊗ X ≅ b.pt) (d : X ⊗ δ ≅ X) (Y : C) : IsEmpty (X ⊗ Y ≅ 𝟙_ C) := by
  refine ⟨fun u => ?_⟩
  -- `(X ⊗ X) ⊗ (Y ⊗ Y) ≅ 𝟙`
  have w : (X ⊗ X) ⊗ (Y ⊗ Y) ≅ 𝟙_ C :=
    α_ X X (Y ⊗ Y) ≪≫ (Iso.refl X ⊗ᵢ (α_ X Y Y).symm) ≪≫
      (Iso.refl X ⊗ᵢ (u ⊗ᵢ Iso.refl Y)) ≪≫ (Iso.refl X ⊗ᵢ λ_ Y) ≪≫ u
  have w' : b.pt ⊗ (Y ⊗ Y) ≅ 𝟙_ C := (e.symm ⊗ᵢ Iso.refl (Y ⊗ Y)) ≪≫ w
  have hs : Simple (BinaryBicone.whiskerRight b (Y ⊗ Y)).pt := Simple.of_iso w'
  rcases BinaryBicone.id_eq_zero_of_simple_pt _ hs with h0 | h0
  · -- `Y ⊗ Y` is zero, hence so is the unit
    have hZ : 𝟙 (Y ⊗ Y) = 0 := id_eq_zero_of_iso (λ_ (Y ⊗ Y)) h0
    exact id_nonzero (𝟙_ C) (id_eq_zero_of_iso w (id_tensor_eq_zero_of_id_eq_zero _ hZ))
  · -- `δ ⊗ (Y ⊗ Y)` is zero, but `(X ⊗ X) ⊗ (δ ⊗ (Y ⊗ Y)) ≅ 𝟙`
    have w2 : (X ⊗ X) ⊗ (δ ⊗ (Y ⊗ Y)) ≅ 𝟙_ C :=
      (α_ (X ⊗ X) δ (Y ⊗ Y)).symm ≪≫ (α_ X X δ ⊗ᵢ Iso.refl (Y ⊗ Y)) ≪≫
        ((Iso.refl X ⊗ᵢ d) ⊗ᵢ Iso.refl (Y ⊗ Y)) ≪≫ w
    exact id_nonzero (𝟙_ C) (id_eq_zero_of_iso w2 (id_tensor_eq_zero_of_id_eq_zero _ h0))

end Monoidal

end TensorCat
