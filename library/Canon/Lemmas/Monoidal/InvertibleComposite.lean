/-
Factorisations of isomorphisms between invertible objects.
-/
import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Factorisations of isomorphisms between invertible objects

In a monoidal category, if a composite of two morphisms through invertible objects is an
isomorphism, then so are both factors (Schommer-Pries, Tori detect invertibility, Lemma 2.2).

* `CategoryTheory.MonoidalCategory.eq_id_of_split_of_faithful`: an idempotent that splits through
  an object with faithful tensor product is the identity, if it lives on an invertible object.
* `CategoryTheory.MonoidalCategory.isIso_and_isIso_of_isIso_comp`: both factors of an isomorphism
  through an invertible object are isomorphisms.
-/

namespace CategoryTheory.MonoidalCategory

open Category

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- An idempotent of the unit that splits through an object `x` for which tensoring on the left is
faithful is the identity. -/
theorem eq_id_of_split_unit_of_faithful {x : C} [(tensorLeft x).Faithful] (i : x ⟶ 𝟙_ C)
    (r : 𝟙_ C ⟶ x) (h : i ≫ r = 𝟙 x) : r ≫ i = 𝟙 (𝟙_ C) := by
  have hi : Mono i := ({ retraction := r, id := h } : SplitMono i).mono
  apply (tensorLeft x).map_injective
  change x ◁ (r ≫ i) = x ◁ 𝟙 (𝟙_ C)
  rw [whiskerLeft_id, ← cancel_mono (ρ_ x).hom, ← cancel_mono i, id_comp]
  -- move `r ≫ i` to the right of `i`
  have e : x ◁ (r ≫ i) ≫ (ρ_ x).hom ≫ i = (ρ_ x).hom ≫ i ≫ (r ≫ i) := by
    rw [← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_equal, leftUnitor_naturality,
      unitors_equal, rightUnitor_naturality_assoc]
  rw [assoc, e, reassoc_of% h]

/-- An idempotent that splits through an object `x` is the identity, if `x` has faithful tensor
product on the left and the object `y` carrying the idempotent has a left inverse `w` with
faithful tensor product on the left. -/
theorem eq_id_of_split_of_faithful {w x y : C} [(tensorLeft w).Faithful]
    [(tensorLeft x).Faithful] (e : w ⊗ y ≅ 𝟙_ C) (i : x ⟶ y) (r : y ⟶ x)
    (h : i ≫ r = 𝟙 x) : r ≫ i = 𝟙 y := by
  have : (tensorLeft (w ⊗ x)).Faithful := Functor.Faithful.of_iso (tensorLeftTensor w x).symm
  have h' := eq_id_of_split_unit_of_faithful (w ◁ i ≫ e.hom) (e.inv ≫ w ◁ r)
    (by simp [← whiskerLeft_comp, h])
  apply (tensorLeft w).map_injective
  change w ◁ (r ≫ i) = w ◁ 𝟙 y
  rw [whiskerLeft_id, ← cancel_epi e.inv, ← cancel_mono e.hom]
  simpa [whiskerLeft_comp] using h'

/-- **Both factors of an isomorphism through an invertible object are isomorphisms.** Here the
middle object `y` has a left inverse `w`, and tensoring on the left with `w` and with the source
`x` is faithful, as it is when they are invertible. -/
theorem isIso_and_isIso_of_isIso_comp {w x y z : C} [(tensorLeft w).Faithful]
    [(tensorLeft x).Faithful] (e : w ⊗ y ≅ 𝟙_ C) (f : x ⟶ y) (g : y ⟶ z) [IsIso (f ≫ g)] :
    IsIso f ∧ IsIso g := by
  have h : f ≫ (g ≫ inv (f ≫ g)) = 𝟙 x := by rw [← assoc, IsIso.hom_inv_id]
  have h' := eq_id_of_split_of_faithful e f _ h
  have : IsIso f := ⟨_, h, h'⟩
  exact ⟨this, IsIso.of_isIso_comp_left f g⟩

end CategoryTheory.MonoidalCategory
