import Canon.Lemmas.TensorCat.Component

/-!
# Component subcategories as corners

Let `U` and `V` be direct summands of the unit object of a monoidal category `C`.  The component
subcategory of their idempotents is `U ⊗ C ⊗ V`: it consists of the objects isomorphic to
`U ⊗ Y ⊗ V` for some object `Y`.

## Main results

* `TensorCat.componentSubcategory_iff_exists_iso`
-/

open CategoryTheory MonoidalCategory

namespace TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The component subcategory of the idempotents of two direct summands `U` and `V` of the unit
object consists of the objects isomorphic to `U ⊗ Y ⊗ V` for some object `Y`. -/
theorem componentSubcategory_iff_exists_iso {U V : C} (R : Retract U (𝟙_ C))
    (S : Retract V (𝟙_ C)) (X : C) :
    componentSubcategory (R.r ≫ R.i) (S.r ≫ S.i) X ↔ ∃ Y, Nonempty (X ≅ U ⊗ Y ⊗ V) := by
  refine ⟨fun h => ⟨X, ⟨?_⟩⟩, fun ⟨Y, ⟨e⟩⟩ => componentSubcategory_of_mono e.hom
    (componentSubcategory_tensor (componentSubcategory_retract R)
      (componentSubcategory_tensor (p := 𝟙 _) (q := 𝟙 _) ⟨by simp, by simp⟩
        (componentSubcategory_retract S)))⟩
  exact
    { hom := (λ_ X).inv ≫ R.r ▷ X
      inv := R.i ▷ X ≫ (λ_ X).hom
      hom_inv_id := componentSubcategory_leftUnitor_inv_hom R h
      inv_hom_id := componentSubcategory_leftUnitor_hom_inv R X } ≪≫
    whiskerLeftIso U
      { hom := (ρ_ X).inv ≫ X ◁ S.r
        inv := X ◁ S.i ≫ (ρ_ X).hom
        hom_inv_id := componentSubcategory_rightUnitor_inv_hom S h
        inv_hom_id := componentSubcategory_rightUnitor_hom_inv S X }

end TensorCat
