import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# A strand crossing a cup or a cap

In a braided monoidal category a strand `T` passes across any morphism `f : 𝟙 ⟶ A ⊗ B` (a cup)
and across any morphism `e : A ⊗ B ⟶ 𝟙` (a cap): the two crossings of `T` with `A` and with `B`
cancel against the cup or the cap.  These are the naturality of the braiding at `f` and `e`
with the hexagon identities spelled out, in the form in which they are the images of the
corresponding moves of tangle diagrams.

* `Pivotal.whiskerLeft_comp_braiding_tensor`, `Pivotal.whiskerRight_comp_braiding_tensor`:
  `T` crosses a cup from the left to the right, and from the right to the left, by the
  braiding.
* `Pivotal.braiding_tensor_comp_whiskerRight`, `Pivotal.braiding_tensor_comp_whiskerLeft`:
  the same for a cap.
* `Pivotal.whiskerRight_comp_braiding_inv_tensor`,
  `Pivotal.braiding_inv_tensor_comp_whiskerLeft`: `T` crosses a cup, and a cap, from the right
  to the left by the inverse braiding.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A strand `T` on the left of a cup `f : 𝟙 ⟶ A ⊗ B` crosses both of its legs by the braiding
and arrives on the right of the cup. -/
theorem whiskerLeft_comp_braiding_tensor (T : C) {A B : C} (f : 𝟙_ C ⟶ A ⊗ B) :
    T ◁ f ≫ (α_ T A B).inv ≫ (β_ T A).hom ▷ B ≫ (α_ A T B).hom ≫ A ◁ (β_ T B).hom =
      (ρ_ T).hom ≫ (λ_ T).inv ≫ f ▷ T ≫ (α_ A B T).hom := by
  have h := braiding_naturality_right T f
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  simp only [Category.assoc] at h
  rw [← cancel_mono (α_ A B T).inv]
  simpa using h

/-- A strand `T` on the right of a cup `f : 𝟙 ⟶ A ⊗ B` is crossed by both of its legs by the
braiding and arrives on the left of the cup. -/
theorem whiskerRight_comp_braiding_tensor (T : C) {A B : C} (f : 𝟙_ C ⟶ A ⊗ B) :
    f ▷ T ≫ (α_ A B T).hom ≫ A ◁ (β_ B T).hom ≫ (α_ A T B).inv ≫ (β_ A T).hom ▷ B =
      (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ f ≫ (α_ T A B).inv := by
  have h := braiding_naturality_left f T
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  simp only [Category.assoc] at h
  rw [← cancel_mono (α_ T A B).hom]
  simpa using h

/-- A strand `T` on the left of a cap `e : A ⊗ B ⟶ 𝟙` that has crossed both of its legs by the
braiding: the cap may be closed first. -/
theorem braiding_tensor_comp_whiskerRight (T : C) {A B : C} (e : A ⊗ B ⟶ 𝟙_ C) :
    (β_ T A).hom ▷ B ≫ (α_ A T B).hom ≫ A ◁ (β_ T B).hom ≫ (α_ A B T).inv ≫ e ▷ T =
      (α_ T A B).hom ≫ T ◁ e ≫ (ρ_ T).hom ≫ (λ_ T).inv := by
  have h := braiding_naturality_right T e
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  simp only [Category.assoc] at h
  rw [← cancel_epi (α_ T A B).inv]
  simpa using h.symm

/-- A strand `T` on the right of a cap `e : A ⊗ B ⟶ 𝟙` that has been crossed by both of its
legs by the braiding: the cap may be closed first. -/
theorem braiding_tensor_comp_whiskerLeft (T : C) {A B : C} (e : A ⊗ B ⟶ 𝟙_ C) :
    A ◁ (β_ B T).hom ≫ (α_ A T B).inv ≫ (β_ A T).hom ▷ B ≫ (α_ T A B).hom ≫ T ◁ e =
      (α_ A B T).inv ≫ e ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv := by
  have h := braiding_naturality_left e T
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  simp only [Category.assoc] at h
  rw [← cancel_epi (α_ A B T).hom]
  simpa using h.symm

/-- A strand `T` on the right of a cup `f : 𝟙 ⟶ A ⊗ B` crosses both of its legs by the inverse
braiding and arrives on the left of the cup. -/
theorem whiskerRight_comp_braiding_inv_tensor (T : C) {A B : C} (f : 𝟙_ C ⟶ A ⊗ B) :
    f ▷ T ≫ (α_ A B T).hom ≫ A ◁ (β_ T B).inv ≫ (α_ A T B).inv ≫ (β_ T A).inv ▷ B =
      (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ f ≫ (α_ T A B).inv := by
  have h := braiding_inv_naturality_left f T
  rw [braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at h
  simp only [Category.assoc] at h
  rw [← cancel_mono (α_ T A B).hom]
  simpa using h

/-- A strand `T` on the right of a cap `e : A ⊗ B ⟶ 𝟙` that has crossed both of its legs by the
inverse braiding: the cap may be closed first. -/
theorem braiding_inv_tensor_comp_whiskerLeft (T : C) {A B : C} (e : A ⊗ B ⟶ 𝟙_ C) :
    A ◁ (β_ T B).inv ≫ (α_ A T B).inv ≫ (β_ T A).inv ▷ B ≫ (α_ T A B).hom ≫ T ◁ e =
      (α_ A B T).inv ≫ e ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv := by
  have h := braiding_inv_naturality_left e T
  rw [braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at h
  simp only [Category.assoc] at h
  rw [← cancel_epi (α_ A B T).hom]
  simpa using h.symm

end Pivotal
