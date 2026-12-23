import Canon.Lemmas.CategoryTheory.TensorInverse
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Products of maps that become zero

Let the product of a map with an isomorphism be carried along a monoidal functor to another map.
Then one of the two maps becomes zero if and only if the other does, provided that the isomorphism
is one of invertible objects.

## Main results

* `CategoryTheory.eq_zero_of_whiskerLeft_eq_zero`: products with an invertible object.
* `CategoryTheory.Functor.map_eq_zero_of_product` and
  `CategoryTheory.Functor.map_eq_zero_of_isUnit`: the two directions.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

section Arrows

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D]

/-- A functor sends isomorphic arrows to zero together. -/
theorem Functor.map_eq_zero_iff_of_arrowIso (F : C ⥤ D) {a b a' b' : C} {f : a ⟶ b} {g : a' ⟶ b'}
    (i : Arrow.mk f ≅ Arrow.mk g) : F.map f = 0 ↔ F.map g = 0 := by
  have h : i.hom.left ≫ g = f ≫ i.hom.right := i.hom.w
  rw [← Preadditive.IsIso.comp_left_eq_zero (F.map i.hom.left) (F.map g), ← F.map_comp, h,
    F.map_comp, Preadditive.IsIso.comp_right_eq_zero]

/-- Isomorphic functors send the same maps to zero. -/
theorem Functor.map_eq_zero_of_iso {F G : C ⥤ D} (i : F ≅ G) {a b : C} {f : a ⟶ b}
    (h : F.map f = 0) : G.map f = 0 := by
  rw [← NatIso.naturality_1 i f, h, Limits.zero_comp, Limits.comp_zero]

end Arrows

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Preadditive D] [MonoidalPreadditive D]

/-- Products with an invertible object reflect zero maps. -/
theorem eq_zero_of_whiskerLeft_eq_zero {B : D} (h : IsUnit (toSkeleton B)) {A A' : D} {f : A ⟶ A'}
    (hf : B ◁ f = 0) : f = 0 := by
  obtain ⟨_, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff B).1 h
  have := isEquivalence_tensorLeft_of_tensorIso e₁ e₂
  exact (tensorLeft B).map_injective (hf.trans MonoidalPreadditive.whiskerLeft_zero.symm)

variable (G : C ⥤ D) [G.Monoidal] {a a' b b' z z' : C} {f : a ⟶ a'} {g : b ⟶ b'} {η : a ⊗ b ⟶ z}
  {η' : a' ⊗ b' ⟶ z'} {v : z ⟶ z'} (h : (f ⊗ₘ g) ≫ η' = η ≫ v)

include h

/-- **A product of maps** that becomes a map `v` along a monoidal functor: if one factor becomes
zero, so does `v`. -/
theorem Functor.map_eq_zero_of_product [IsIso (G.map η)] (hf : G.map f = 0) : G.map v = 0 := by
  have h' := congrArg G.map h
  rw [G.map_comp, G.map_comp, Functor.Monoidal.map_tensor, hf, MonoidalPreadditive.zero_tensor,
    Limits.zero_comp, Limits.comp_zero, Limits.zero_comp] at h'
  exact (cancel_epi (G.map η)).1 (h'.symm.trans Limits.comp_zero.symm)

/-- **A product with an isomorphism of invertible objects** that becomes a map `v` along a monoidal
functor: if `v` becomes zero, so does the other factor. -/
theorem Functor.map_eq_zero_of_isUnit [BraidedCategory D] [IsIso g] [IsIso (G.map η')]
    (hu : IsUnit (toSkeleton (G.obj b))) (hv : G.map v = 0) : G.map f = 0 := by
  have h' := congrArg G.map h
  rw [G.map_comp, G.map_comp, Functor.Monoidal.map_tensor, hv, Limits.comp_zero] at h'
  replace h' := (cancel_mono (G.map η')).1 (h'.trans Limits.zero_comp.symm)
  refine eq_zero_of_whiskerLeft_eq_zero hu ?_
  have h₁ : G.map f ▷ G.obj b ≫ G.obj a' ◁ G.map g = 0 := by
    rw [← MonoidalCategory.tensorHom_def]
    exact (cancel_mono (Functor.LaxMonoidal.μ G a' b')).1
      ((cancel_epi (Functor.OplaxMonoidal.δ G a b)).1 (by simpa using h'))
  replace h₁ := (cancel_mono (G.obj a' ◁ G.map g)).1 (h₁.trans Limits.zero_comp.symm)
  rw [← cancel_epi (β_ _ _).hom, ← BraidedCategory.braiding_naturality_left, h₁, Limits.zero_comp,
    Limits.comp_zero]

end CategoryTheory
