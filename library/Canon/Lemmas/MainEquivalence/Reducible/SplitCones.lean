import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Cones of split epimorphisms

If the identity of an object is a sum of maps through objects of a thick subcategory, the object
lies in this subcategory.  If this holds for the complement of a direct summand, the cone of the
projection to the summand lies in it.

## Main results

* `CategoryTheory.ObjectProperty.prop_of_sum_eq_id`: sums of objects.
* `CategoryTheory.ObjectProperty.prop_obj₃_of_sum`: cones of projections.
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Preadditive C] {P : ObjectProperty C}
  [P.IsStableUnderRetracts] {J : Type} [Fintype J] {Z : J → C} (hZ : ∀ j, P (Z j))

include hZ

/-- **A sum of objects** of a subcategory closed under finite products and retracts. -/
theorem prop_of_sum_eq_id [HasFiniteBiproducts C] [P.IsClosedUnderFiniteProducts] {X : C}
    {a : ∀ j, X ⟶ Z j} {b : ∀ j, Z j ⟶ X} (h : ∑ j, a j ≫ b j = 𝟙 X) : P X :=
  have h' : biproduct.lift a ≫ biproduct.desc b = 𝟙 X := biproduct.lift_desc.trans h
  P.prop_of_retract ⟨_, _, h'⟩ (P.prop_of_isLimit (biproduct.isLimit Z) fun j => hZ j.as)

/-- **The cone of the projection to a direct summand.** -/
theorem prop_obj₃_of_sum [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {T : Triangle C} (hT : T ∈ distTriang C)
    {s : T.obj₂ ⟶ T.obj₁} (hs : s ≫ T.mor₁ = 𝟙 _) {a : ∀ j, T.obj₁ ⟶ Z j}
    {b : ∀ j, Z j ⟶ T.obj₁} (h : T.mor₁ ≫ s + ∑ j, a j ≫ b j = 𝟙 _) : P T.obj₃ := by
  have h₀ : T.mor₂ = 0 := by
    rw [← Category.id_comp T.mor₂, ← hs, Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
  obtain ⟨r, hr⟩ : ∃ r, 𝟙 T.obj₃ = T.mor₃ ≫ r := Triangle.yoneda_exact₂ _
    (rot_of_distTriang _ hT) (𝟙 T.obj₃) ((Category.comp_id _).trans h₀)
  have h₁ : T.mor₃ ≫ (T.mor₁ ≫ s + ∑ j, a j ≫ b j)⟦(1 : ℤ)⟧' ≫ r = 𝟙 _ := by
    rw [h, Functor.map_id, Category.id_comp]
    exact hr.symm
  have hZ' (j : J) : P ((Z j)⟦(1 : ℤ)⟧) := P.le_shift (1 : ℤ) _ (hZ j)
  refine prop_of_sum_eq_id hZ' (a := fun j => T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map (a j))
    (b := fun j => (shiftFunctor C (1 : ℤ)).map (b j) ≫ r) (Eq.trans ?_ h₁)
  rw [Functor.map_add, Functor.map_sum, Preadditive.add_comp, Preadditive.comp_add,
    Functor.map_comp, Category.assoc, reassoc_of% comp_distTriang_mor_zero₃₁ _ hT]
  simp [Preadditive.sum_comp, Preadditive.comp_sum]

end CategoryTheory.ObjectProperty
