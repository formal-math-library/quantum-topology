/-
The trace pairing of a braided fusion category has no kernel.
-/
import Canon.Lemmas.TensorCat.PremodularTrace

/-!
# The trace pairing of a braided fusion category

A non-zero morphism of a braided fusion category over an algebraically closed field restricts to
an isomorphism of two simple summands, and the dimension of a simple object is not zero.  So the
category has no non-zero negligible morphisms, for every automorphism of its identity functor.

## Main results

* `TensorCat.exists_ribbonTrace_comp_ne_zero`: a non-zero morphism pairs non-trivially with a
  morphism in the opposite direction.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

include k in
/-- **A non-zero morphism of a braided fusion category is not negligible.** -/
theorem exists_ribbonTrace_comp_ne_zero (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, ribbonTrace θ (f ≫ g) ≠ 0 := by
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
  obtain ⟨m', S', b', hS', ⟨hb'⟩, ⟨e'⟩⟩ := exists_bicone_simple k Y
  obtain ⟨j, l, hjl⟩ : ∃ j l, b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l ≠ 0 := by
    by_contra hcon
    have h0 : ∀ j l, b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l = 0 := fun j l =>
      by_contra fun h => hcon ⟨j, l, h⟩
    refine hf ?_
    calc f = (e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv) ≫ f ≫
          (e'.hom ≫ (∑ l, b'.π l ≫ b'.ι l) ≫ e'.inv) := by
          rw [IsBilimit.total hb, IsBilimit.total hb']; simp
      _ = ∑ j, ∑ l, e.hom ≫ b.π j ≫ (b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l) ≫ b'.ι l ≫ e'.inv := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
          rw [Finset.sum_comm]
      _ = 0 := by simp only [h0, zero_comp, comp_zero, Finset.sum_const_zero]
  have := hS j
  have := hS' l
  have hiso : IsIso (b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l) := isIso_of_hom_simple hjl
  refine ⟨e'.hom ≫ b'.π l ≫ inv (b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l) ≫ b.ι j ≫ e.inv,
    fun h => ?_⟩
  refine endScalar_ribbonDim_ne_zero k θ (S j) ?_
  have h1 : ribbonTrace θ (𝟙 (S j)) = 0 := by
    rw [← IsIso.hom_inv_id (b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l)]
    refine Eq.trans ?_ h
    simp only [Category.assoc]
    rw [← Category.assoc (b.ι j) e.inv, ribbonTrace_comm θ (b.ι j ≫ e.inv)]
    simp only [Category.assoc]
  rw [ribbonDim, h1, endScalar_zero]

end TensorCat
