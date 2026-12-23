/-
A grading by components, one summand for each degree, is a grading of the library of tensor
categories.
-/
import Canon.CategoryTheory.Monoidal.Rigid.RightDual
import Canon.Lemmas.TensorCat.Grading

/-!
# From `CategoryTheory.MonoidalCategory.GroupGrading` to `TensorCat.Grading`

The structure `CategoryTheory.MonoidalCategory.GroupGrading G C` records a grading of a monoidal
preadditive category with finite biproducts by its components: classes of objects closed under
isomorphism and containing the zero objects, with no non-zero morphisms between different
degrees, such that every object is a biproduct of homogeneous objects of pairwise different
degrees and the tensor product multiplies degrees.

* `CategoryTheory.MonoidalCategory.GroupGrading.component_of_forall_hom_eq_zero`: an object whose
  morphisms to the homogeneous objects of the degrees other than `g` vanish has degree `g`;
* `CategoryTheory.MonoidalCategory.GroupGrading.biproduct_mem`: the components are closed under
  finite direct sums;
* `CategoryTheory.MonoidalCategory.GroupGrading.toGrading`: the grading `TensorCat.Grading` with
  the same components; in particular the unit object has degree `1`
  (`CategoryTheory.MonoidalCategory.GroupGrading.component_one_unit`).
-/

namespace CategoryTheory.MonoidalCategory.GroupGrading

open CategoryTheory.Limits

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] (γ : GroupGrading G C)

/-- An object whose morphisms to the homogeneous objects of the degrees other than `g` all
vanish is homogeneous of degree `g`. -/
theorem component_of_forall_hom_eq_zero {g : G} {X : C}
    (h : ∀ (a : G) (Z : C), a ≠ g → γ.component a Z → ∀ f : X ⟶ Z, f = 0) :
    γ.component g X := by
  classical
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
  have := γ.isClosedUnderIsomorphisms g
  have := γ.containsZero g
  have hz : ∀ i : s, (i : G) ≠ g → IsZero (Y i) := fun i hi => by
    rw [IsZero.iff_id_eq_zero]
    have h0 : e.hom ≫ biproduct.π Y i = 0 := h i (Y i) hi (hY i) _
    calc 𝟙 (Y i) = biproduct.ι Y i ≫ e.inv ≫ e.hom ≫ biproduct.π Y i := by simp
      _ = 0 := by rw [h0, comp_zero, comp_zero]
  by_cases hg : g ∈ s
  · have hid : biproduct.π Y ⟨g, hg⟩ ≫ biproduct.ι Y ⟨g, hg⟩ = 𝟙 (⨁ Y) := by
      refine biproduct.hom_ext _ _ fun j => ?_
      by_cases hj : j = ⟨g, hg⟩
      · subst hj
        simp
      · exact (hz j fun hjg => hj (Subtype.ext hjg)).eq_of_tgt _ _
    have e' : X ≅ Y ⟨g, hg⟩ :=
      { hom := e.hom ≫ biproduct.π Y ⟨g, hg⟩
        inv := biproduct.ι Y ⟨g, hg⟩ ≫ e.inv
        hom_inv_id := by
          rw [Category.assoc, reassoc_of% hid, e.hom_inv_id]
        inv_hom_id := by simp }
    exact ObjectProperty.prop_of_iso _ e'.symm (hY ⟨g, hg⟩)
  · have h0 : 𝟙 (⨁ Y) = 0 := biproduct.hom_ext _ _ fun j =>
      (hz j fun hjg => hg (hjg ▸ j.2)).eq_of_tgt _ _
    have hX : IsZero X := by
      rw [IsZero.iff_id_eq_zero, ← e.hom_inv_id, ← Category.id_comp e.inv, h0, zero_comp,
        comp_zero]
    exact ObjectProperty.prop_of_isZero _ hX

/-- Each component is closed under finite direct sums: the point of a bilimit bicone on
finitely many objects of degree `g` has degree `g`. -/
theorem biproduct_mem (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y) (hb : b.IsBilimit)
    (hY : ∀ i, γ.component g (Y i)) : γ.component g b.pt := by
  refine γ.component_of_forall_hom_eq_zero fun a Z ha hZ f => ?_
  rw [← Category.id_comp f, ← IsBilimit.total hb, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Category.assoc, γ.hom_eq_zero (Ne.symm ha) (hY j) hZ (b.ι j ≫ f), comp_zero]

/-- Every object is the point of a bilimit bicone on finitely many homogeneous objects. -/
theorem exists_decomposition (X : C) : ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C)
    (b : Bicone Y), (∀ i, γ.component (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧
      Nonempty (X ≅ b.pt) := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
  exact ⟨s.card, fun i => (s.equivFin.symm i : G), fun i => Y (s.equivFin.symm i),
    (biproduct.bicone Y).whisker s.equivFin.symm, fun i => hY _,
    ⟨(Bicone.whiskerIsBilimitIff _ _).symm (biproduct.isBilimit Y)⟩, ⟨e⟩⟩

/-- The grading `TensorCat.Grading` with the components of the grading `γ`. -/
def toGrading : TensorCat.Grading G C :=
  TensorCat.Grading.ofTensorAdditive γ.component γ.tensor_mem γ.hom_eq_zero
    γ.exists_decomposition γ.biproduct_mem

/-- The grading `toGrading γ` has the components of `γ`. -/
theorem toGrading_component : γ.toGrading.component = γ.component :=
  rfl

/-- The unit object is homogeneous of degree `1`. -/
theorem component_one_unit : γ.component 1 (𝟙_ C) :=
  γ.toGrading.unit_mem

end CategoryTheory.MonoidalCategory.GroupGrading
