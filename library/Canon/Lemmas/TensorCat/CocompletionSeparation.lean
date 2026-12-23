import Canon.TensorCat.TwoModular

/-!
# The objects of a category separate the morphisms of its cocompletion

* `TensorCat.IsCocompletion.hom_ext`
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal]

/-- Two morphisms of the cocompletion that agree on every morphism out of an object of `C` are
equal, every object being a colimit of objects of `C`. -/
theorem IsCocompletion.hom_ext (h : IsCocompletion ι) ⦃M N : D⦄ (a b : M ⟶ N)
    (hab : ∀ (X : C) (p : ι.obj X ⟶ M), p ≫ a = p ≫ b) : a = b := by
  obtain ⟨J, _, _, F, c, rfl, ⟨hc⟩⟩ := h.exists_filtered_colimit M
  exact hc.hom_ext fun j => hab (F.obj j) (c.ι.app j)

end TensorCat
