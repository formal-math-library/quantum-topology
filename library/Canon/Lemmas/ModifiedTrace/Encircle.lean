/-
Circles around a strand: the partial traces of double braidings are natural in the strand.
-/
import Canon.Lemmas.ModifiedTrace.Ribbon
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Circles around a strand are natural in the strand

In a braided category with duals and an automorphism `θ` of the identity functor, a circle
coloured `U` around a strand coloured `V`, with an endomorphism `a` on the circle, is the right
partial trace over `U` of the double braiding of `V` and `U` followed by `a` on `U`.

* `ModifiedTrace.comp_rightPartialTrace_braiding_inv`,
  `ModifiedTrace.comp_rightPartialTrace_braiding_hom`: these endomorphisms of `V` commute with
  every morphism `V ⟶ W`, for the inverse braidings and for the braidings.
* `ModifiedTrace.eq_of_sum_comp_eq_id`: two endomorphisms of a finite direct sum that restrict
  to the same endomorphisms of the summands are equal.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace ModifiedTrace

section Circle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The circle coloured `U` clasped with the inverse braidings around a strand, with the
endomorphism `a` on the circle, commutes with every morphism `f : V ⟶ W` of the strand. -/
theorem comp_rightPartialTrace_braiding_inv (θ : 𝟭 C ≅ 𝟭 C) (U : C) {V W : C} (f : V ⟶ W)
    (a : U ⟶ U) :
    f ≫ rightPartialTrace θ U ((β_ U W).inv ≫ (β_ W U).inv ≫ W ◁ a) =
      rightPartialTrace θ U ((β_ U V).inv ≫ (β_ V U).inv ≫ V ◁ a) ≫ f := by
  rw [rightPartialTrace_eq, rightPartialTrace_eq, ← Pivotal.rightPartialTrace_comp_left,
    ← Pivotal.rightPartialTrace_comp_right]
  congr 1
  rw [braiding_inv_naturality_left_assoc, braiding_inv_naturality_right_assoc,
    Category.assoc, Category.assoc, whisker_exchange]

/-- The circle coloured `U` clasped with the braidings around a strand, with the endomorphism
`a` on the circle, commutes with every morphism `f : V ⟶ W` of the strand. -/
theorem comp_rightPartialTrace_braiding_hom (θ : 𝟭 C ≅ 𝟭 C) (U : C) {V W : C} (f : V ⟶ W)
    (a : U ⟶ U) :
    f ≫ rightPartialTrace θ U ((β_ W U).hom ≫ (β_ U W).hom ≫ W ◁ a) =
      rightPartialTrace θ U ((β_ V U).hom ≫ (β_ U V).hom ≫ V ◁ a) ≫ f := by
  rw [rightPartialTrace_eq, rightPartialTrace_eq, ← Pivotal.rightPartialTrace_comp_left,
    ← Pivotal.rightPartialTrace_comp_right]
  congr 1
  rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc,
    Category.assoc, Category.assoc, whisker_exchange]

end Circle

/-- Two endomorphisms `a`, `b` of an object `V` with a decomposition `∑ i, π i ≫ ι i = 𝟙 V`
into objects `W i` are equal as soon as they restrict, along the inclusions `ι i`, to equal
endomorphisms of the `W i`. -/
theorem eq_of_sum_comp_eq_id {C : Type u} [Category.{v} C] [Preadditive C] {V : C} {n : ℕ}
    {W : Fin n → C} (ι : ∀ i, W i ⟶ V) (π : ∀ i, V ⟶ W i) (h : ∑ i, π i ≫ ι i = 𝟙 V)
    {a b : V ⟶ V} (a' : ∀ i, W i ⟶ W i) (ha : ∀ i, ι i ≫ a = a' i ≫ ι i)
    (hb : ∀ i, ι i ≫ b = a' i ≫ ι i) : a = b := by
  have key : ∀ c : V ⟶ V, (∀ i, ι i ≫ c = a' i ≫ ι i) → c = ∑ i, π i ≫ a' i ≫ ι i := by
    intro c hc
    calc c = (∑ i, π i ≫ ι i) ≫ c := by rw [h, Category.id_comp]
      _ = ∑ i, π i ≫ a' i ≫ ι i := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, hc i]
  rw [key a ha, key b hb]

end ModifiedTrace
