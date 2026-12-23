import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Maps from the unit to values on a semisimple category

Let `G` be an additive monoidal functor on a semisimple category.  If there are no maps from the
unit to the values of the simple objects other than the unit, then all maps from the unit to values
are combinations of values of maps with endomorphisms of the unit.

## Main results

* `CategoryTheory.Functor.mem_closure_of_simple`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [IsSemisimple C]
  {𝒜 : Type u₂} [Category.{v₂} 𝒜] [MonoidalCategory 𝒜] [Preadditive 𝒜] (G : C ⥤ 𝒜) [G.Monoidal]
  [G.Additive]

/-- **Maps from the unit to values** of a monoidal functor on a semisimple category are combinations
of values of maps with endomorphisms of the unit, if there are none to the values of the other
simple objects. -/
theorem Functor.mem_closure_of_simple
    (h : ∀ (V : C) [Simple V], IsEmpty (V ≅ 𝟙_ C) → ∀ g : 𝟙_ 𝒜 ⟶ G.obj V, g = 0) {X : C}
    (g : 𝟙_ 𝒜 ⟶ G.obj X) : g ∈ AddSubgroup.closure
      {g | ∃ (r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) (x : 𝟙_ C ⟶ X), r ≫ ε G ≫ G.map x = g} := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
  have hg : g = ∑ j, (g ≫ G.map (e.hom ≫ b.π j)) ≫ G.map (b.ι j ≫ e.inv) := by
    have h₁ : ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv = 𝟙 X := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      rw [Finset.sum_congr rfl fun j _ => (Category.assoc (b.π j) (b.ι j) e.inv).symm,
        ← Preadditive.sum_comp, Limits.IsBilimit.total hb, Category.id_comp, e.hom_inv_id]
    conv_lhs => rw [← Category.comp_id g, ← G.map_id, ← h₁, G.map_sum, Preadditive.comp_sum]
    simp
  rw [hg]
  refine sum_mem fun j _ => ?_
  have := hS j
  by_cases hj : Nonempty (S j ≅ 𝟙_ C)
  · obtain ⟨i⟩ := hj
    refine AddSubgroup.subset_closure ⟨g ≫ G.map (e.hom ≫ b.π j) ≫ G.map i.hom ≫ η G,
      i.inv ≫ b.ι j ≫ e.inv, ?_⟩
    simp
  · rw [h (S j) (not_nonempty_iff.1 hj) (g ≫ G.map (e.hom ≫ b.π j)), Limits.zero_comp]
    exact zero_mem _

end CategoryTheory
