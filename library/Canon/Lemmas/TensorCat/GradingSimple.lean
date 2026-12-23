/-
Simple objects of a graded category are homogeneous.
-/
import Canon.Lemmas.TensorCat.Grading
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Simple objects are homogeneous

For a grading `γ : TensorCat.Grading G C` of a category with kernels:

* `TensorCat.Grading.exists_component_of_simple`: a simple object is homogeneous;
* `TensorCat.Grading.eq_of_hom_ne_zero`: a non-zero morphism between homogeneous objects
  forces their degrees to agree.
-/

namespace TensorCat

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C)

/-- A simple object of a graded category is homogeneous: it is a direct summand of an object
that is a direct sum of homogeneous objects, so one of the projections to the summands splits. -/
theorem exists_component_of_simple [HasKernels C] (X : C) [Simple X] :
    ∃ g : G, γ.component g X := by
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  have hex : ∃ i, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv ≠ 0 := by
    by_contra hne
    replace hne : ∀ i, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv = 0 := fun i =>
      by_contra fun h => hne ⟨i, h⟩
    apply id_nonzero X
    calc 𝟙 X = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
          rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
      _ = ∑ i, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 0 := Finset.sum_eq_zero fun i _ => hne i
  obtain ⟨i, hi⟩ := hex
  have := (isIso_iff_nonzero (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv)).mpr hi
  refine ⟨g i, γ.of_retract (e.hom ≫ b.π i)
    (b.ι i ≫ e.inv ≫ inv (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv)) ?_ (hY i)⟩
  have h := IsIso.hom_inv_id (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv)
  simpa only [Category.assoc] using h

/-- A non-zero morphism between homogeneous objects forces their degrees to agree. -/
theorem eq_of_hom_ne_zero {x y : G} {X Y : C} (hX : γ.component x X) (hY : γ.component y Y)
    {f : X ⟶ Y} (hf : f ≠ 0) : x = y := by
  by_contra hxy
  exact hf (γ.eq_zero_of_ne hxy hX hY f)

end Grading

end TensorCat
