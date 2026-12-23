/-
The functors `c ↦ (𝟙, c)` and `c ↦ (c, 𝟙)` into a product of monoidal categories are
monoidal.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Products.Basic

/-!
# The unit sections of a product of monoidal categories

For monoidal categories `V` and `C`, the functors `c ↦ (𝟙, c)` and `c ↦ (c, 𝟙)` from `C` to
`V × C` and to `C × V` are monoidal: the tensorator is the unitor `𝟙 ⊗ 𝟙 ≅ 𝟙` of `V` in
the component of `V` and the identity in the component of `C`.

* `TensorCat.sectRUnitMonoidal V C`: the monoidal structure of `Prod.sectR (𝟙_ V) C`.
* `TensorCat.sectLUnitMonoidal C V`: the monoidal structure of `Prod.sectL C (𝟙_ V)`.

They are definitions and not instances.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v₁ u₁ v₂ u₂

variable (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] (C : Type u₂) [Category.{v₂} C]
  [MonoidalCategory C]

/-- The functor `c ↦ (𝟙, c)` from a monoidal category `C` to a product `V × C` of monoidal
categories is monoidal: its tensorator is the unitor `𝟙 ⊗ 𝟙 ≅ 𝟙` of `V` in the first
component and the identity in the second. -/
@[instance_reducible]
def sectRUnitMonoidal : (Prod.sectR (𝟙_ V) C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ V, 𝟙_ C)
      μIso := fun c c' => (λ_ (𝟙_ V)).prod (Iso.refl (c ⊗ c'))
      μIso_hom_natural_left := fun f c' => Prod.ext
        (by
          change 𝟙 (𝟙_ V) ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V)
          simp)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun c' f => Prod.ext
        (by
          change 𝟙_ V ◁ 𝟙 (𝟙_ V) ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V)
          simp)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun c c' c'' => Prod.ext
        (by
          change (λ_ (𝟙_ V)).hom ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V) =
            (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom ≫ 𝟙_ V ◁ (λ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).hom
          simp [unitors_equal])
        (by
          change 𝟙 (c ⊗ c') ▷ c'' ≫ 𝟙 _ ≫ (α_ c c' c'').hom =
            (α_ c c' c'').hom ≫ c ◁ 𝟙 (c' ⊗ c'') ≫ 𝟙 _
          simp)
      left_unitality := fun c => Prod.ext
        (by
          change (λ_ (𝟙_ V)).hom = 𝟙 (𝟙_ V) ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V)
          simp)
        (by
          change (λ_ c).hom = 𝟙 (𝟙_ C) ▷ c ≫ 𝟙 _ ≫ (λ_ c).hom
          simp)
      right_unitality := fun c => Prod.ext
        (by
          change (ρ_ (𝟙_ V)).hom = 𝟙_ V ◁ 𝟙 (𝟙_ V) ≫ (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V)
          simp [unitors_equal])
        (by
          change (ρ_ c).hom = c ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ c).hom
          simp) }

/-- The functor `c ↦ (c, 𝟙)` from a monoidal category `C` to a product `C × V` of monoidal
categories is monoidal: its tensorator is the identity in the first component and the
unitor `𝟙 ⊗ 𝟙 ≅ 𝟙` of `V` in the second. -/
@[instance_reducible]
def sectLUnitMonoidal : (Prod.sectL C (𝟙_ V)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ C, 𝟙_ V)
      μIso := fun c c' => (Iso.refl (c ⊗ c')).prod (λ_ (𝟙_ V))
      μIso_hom_natural_left := fun f c' => Prod.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        (by
          change 𝟙 (𝟙_ V) ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V)
          simp)
      μIso_hom_natural_right := fun c' f => Prod.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        (by
          change 𝟙_ V ◁ 𝟙 (𝟙_ V) ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V)
          simp)
      associativity := fun c c' c'' => Prod.ext
        (by
          change 𝟙 (c ⊗ c') ▷ c'' ≫ 𝟙 _ ≫ (α_ c c' c'').hom =
            (α_ c c' c'').hom ≫ c ◁ 𝟙 (c' ⊗ c'') ≫ 𝟙 _
          simp)
        (by
          change (λ_ (𝟙_ V)).hom ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V) =
            (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom ≫ 𝟙_ V ◁ (λ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).hom
          simp [unitors_equal])
      left_unitality := fun c => Prod.ext
        (by
          change (λ_ c).hom = 𝟙 (𝟙_ C) ▷ c ≫ 𝟙 _ ≫ (λ_ c).hom
          simp)
        (by
          change (λ_ (𝟙_ V)).hom = 𝟙 (𝟙_ V) ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V)
          simp)
      right_unitality := fun c => Prod.ext
        (by
          change (ρ_ c).hom = c ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ c).hom
          simp)
        (by
          change (ρ_ (𝟙_ V)).hom = 𝟙_ V ◁ 𝟙 (𝟙_ V) ≫ (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V)
          simp [unitors_equal]) }

end TensorCat
