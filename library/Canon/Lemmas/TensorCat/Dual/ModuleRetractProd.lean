/-
Module retracts: the acting category itself, and products.
-/
import Canon.Lemmas.TensorCat.Dual.ModuleRetract
import Canon.Lemmas.TensorCat.Dual.ProductAction
import Canon.Lemmas.TensorCat.LineatorComp

/-!
# The regular module retract and products of module retracts

* `TensorCat.LeftModuleRetract.regular C`: a monoidal category `C` acting on itself is a
  retract of itself, by the identity functor, the unit object and the right unitor.
* `TensorCat.LeftModuleRetract.prod R₁ R₂`: for module categories `M` over `A₁` and `N` over
  `A₂` that are retracts of the acting categories, the product `M × N` with the componentwise
  action of `A₁ × A₂` is a retract of `A₁ × A₂`, componentwise.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Regular

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- A monoidal category acting on itself by its tensor product is a retract of itself: the
functor is the identity, the point is the unit object, and the inclusion and the retraction
`c ⟶ c ⊗ 𝟙 ⟶ c` are the right unitor and its inverse. -/
def LeftModuleRetract.regular : LeftModuleRetract C C where
  functor := 𝟭 C
  leftLinear := leftLinearId
  point := 𝟙_ C
  incl c := (ρ_ c).inv
  retr c := (ρ_ c).hom
  incl_naturality f := rightUnitor_inv_naturality f
  retr_naturality f := rightUnitor_naturality f
  incl_retr c := Iso.inv_hom_id _
  incl_linear x c := by
    change (ρ_ (x ⊗ c)).inv ≫ 𝟙 (x ⊗ c) ▷ 𝟙_ C ≫ (α_ x c (𝟙_ C)).hom = x ◁ (ρ_ c).inv
    rw [id_whiskerRight, Category.id_comp, rightUnitor_tensor_inv, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  retr_linear x c := by
    change 𝟙 (x ⊗ c) ▷ 𝟙_ C ≫ (α_ x c (𝟙_ C)).hom ≫ x ◁ (ρ_ c).hom = (ρ_ (x ⊗ c)).hom
    rw [id_whiskerRight, Category.id_comp, rightUnitor_tensor_hom]

end Regular

section Prod

variable {A₁ : Type u₁} [Category.{v₁} A₁] [MonoidalCategory A₁]
  {A₂ : Type u₂} [Category.{v₂} A₂] [MonoidalCategory A₂]
  {M : Type u₃} [Category.{v₃} M] {N : Type u₄} [Category.{v₄} N]
  [MonoidalLeftAction A₁ M] [MonoidalLeftAction A₂ N]

attribute [local instance] prodLeftAction

/-- The product of two module categories that are retracts of the acting categories is a
retract of the product of the acting categories, for the componentwise action: the functor,
its lineators, the point, the inclusions and the retractions are taken componentwise. -/
def LeftModuleRetract.prod (R₁ : LeftModuleRetract A₁ M) (R₂ : LeftModuleRetract A₂ N) :
    @LeftModuleRetract (A₁ × A₂) _ _ (M × N) _ prodLeftAction where
  functor := R₁.functor.prod R₂.functor
  leftLinear :=
    { μₗ := fun a m => (μₗ R₁.functor a.1 m.1, μₗ R₂.functor a.2 m.2)
      δₗ := fun a m => (δₗ R₁.functor a.1 m.1, δₗ R₂.functor a.2 m.2)
      μₗ_naturality_left := fun f m =>
        Prod.ext (μₗ_naturality_left R₁.functor f.1 m.1) (μₗ_naturality_left R₂.functor f.2 m.2)
      μₗ_naturality_right := fun a _ _ f =>
        Prod.ext (μₗ_naturality_right R₁.functor a.1 f.1)
          (μₗ_naturality_right R₂.functor a.2 f.2)
      μₗ_associativity := fun a a' m =>
        Prod.ext (μₗ_associativity R₁.functor a.1 a'.1 m.1)
          (μₗ_associativity R₂.functor a.2 a'.2 m.2)
      μₗ_unitality := fun m =>
        Prod.ext (μₗ_unitality (C := A₁) R₁.functor m.1)
          (μₗ_unitality (C := A₂) R₂.functor m.2)
      δₗ_naturality_left := fun f m =>
        Prod.ext (δₗ_naturality_left R₁.functor f.1 m.1) (δₗ_naturality_left R₂.functor f.2 m.2)
      δₗ_naturality_right := fun a _ _ f =>
        Prod.ext (δₗ_naturality_right R₁.functor a.1 f.1)
          (δₗ_naturality_right R₂.functor a.2 f.2)
      δₗ_associativity := fun a a' m =>
        Prod.ext (δₗ_associativity R₁.functor a.1 a'.1 m.1)
          (δₗ_associativity R₂.functor a.2 a'.2 m.2)
      δₗ_unitality_inv := fun m =>
        Prod.ext (δₗ_unitality_inv (C := A₁) R₁.functor m.1)
          (δₗ_unitality_inv (C := A₂) R₂.functor m.2)
      μₗ_comp_δₗ := fun a m =>
        Prod.ext (Functor.LeftLinear.μₗ_comp_δₗ R₁.functor a.1 m.1)
          (Functor.LeftLinear.μₗ_comp_δₗ R₂.functor a.2 m.2)
      δₗ_comp_μₗ := fun a m =>
        Prod.ext (Functor.LeftLinear.δₗ_comp_μₗ R₁.functor a.1 m.1)
          (Functor.LeftLinear.δₗ_comp_μₗ R₂.functor a.2 m.2) }
  point := (R₁.point, R₂.point)
  incl m := (R₁.incl m.1, R₂.incl m.2)
  retr m := (R₁.retr m.1, R₂.retr m.2)
  incl_naturality f := Prod.ext (R₁.incl_naturality f.1) (R₂.incl_naturality f.2)
  retr_naturality f := Prod.ext (R₁.retr_naturality f.1) (R₂.retr_naturality f.2)
  incl_retr m := Prod.ext (R₁.incl_retr m.1) (R₂.incl_retr m.2)
  incl_linear x m := Prod.ext (R₁.incl_linear x.1 m.1) (R₂.incl_linear x.2 m.2)
  retr_linear x m := Prod.ext (R₁.retr_linear x.1 m.1) (R₂.retr_linear x.2 m.2)

end Prod

end TensorCat
