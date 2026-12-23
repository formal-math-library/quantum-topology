import Canon.TensorCat.FRS.InductionBimodule
import Canon.TensorCat.RightModule.LeftAction
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Bimodules over the unit algebra

Every object is a bimodule over the unit algebra, and every module over it is a module again
after tensoring with an object.
-/

universe v u

namespace TensorCat.TensorFunctorModels

open CategoryTheory MonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object as a bimodule over the unit algebra. -/
def unitBimodule (X : C) : BimoduleStructure (𝟙_ C) (𝟙_ C) X where
  actLeft := (λ_ X).hom
  actRight := (ρ_ X).hom
  one_actLeft := by simp
  mul_actLeft := by simp
  actRight_one := by simp
  actRight_mul := by simp [unitors_equal]
  actLeft_actRight := by monoidal

/-- The object `N ⊗ Y` as a module over the unit algebra. -/
def tensorRightObj (Y : C) (N : RightMod (𝟙_ C)) : RightMod (𝟙_ C) where
  X := N.X ⊗ Y
  act := (ρ_ (N.X ⊗ Y)).hom
  act_one := by simp
  act_mul := by simp [unitors_equal]

/-- A morphism commutes with the actions of the unit algebra by unitors. -/
theorem unitor_intertwine {X Y : C} (f : X ⟶ Y) :
    (ρ_ X).hom ≫ f = f ▷ 𝟙_ C ≫ (ρ_ Y).hom :=
  (rightUnitor_naturality f).symm

/-- The functor `N ↦ N ⊗ Y` on modules over the unit algebra. -/
def tensorRightFunctor (Y : C) : RightMod (𝟙_ C) ⥤ RightMod (𝟙_ C) where
  obj := tensorRightObj Y
  map f := ⟨f.1 ▷ Y, unitor_intertwine _⟩
  map_id N := RightMod.hom_ext (id_whiskerRight N.X Y)
  map_comp f g := RightMod.hom_ext (comp_whiskerRight f.1 g.1 Y)

/-- It commutes with the action through the associator. -/
instance tensorRightLeftLinear (Y : C) : (tensorRightFunctor Y).LeftLinear C where
  μₗ c N := ⟨(α_ c N.X Y).inv, by
    change ((α_ c (N.X ⊗ Y) (𝟙_ C)).hom ≫ c ◁ (ρ_ (N.X ⊗ Y)).hom) ≫ (α_ c N.X Y).inv =
      (α_ c N.X Y).inv ▷ 𝟙_ C ≫ (ρ_ ((c ⊗ N.X) ⊗ Y)).hom
    simp⟩
  δₗ c N := ⟨(α_ c N.X Y).hom, by
    change (ρ_ ((c ⊗ N.X) ⊗ Y)).hom ≫ (α_ c N.X Y).hom =
      (α_ c N.X Y).hom ▷ 𝟙_ C ≫ (α_ c (N.X ⊗ Y) (𝟙_ C)).hom ≫ c ◁ (ρ_ (N.X ⊗ Y)).hom
    simp⟩
  μₗ_naturality_left f N := RightMod.hom_ext (by
    change f ▷ (N.X ⊗ Y) ≫ (α_ _ N.X Y).inv = (α_ _ N.X Y).inv ≫ (f ▷ N.X) ▷ Y
    simp)
  μₗ_naturality_right c {N N'} f := RightMod.hom_ext (by
    change c ◁ f.1 ▷ Y ≫ (α_ c N'.X Y).inv = (α_ c N.X Y).inv ≫ (c ◁ f.1) ▷ Y
    simp)
  μₗ_associativity c c' N := RightMod.hom_ext (by
    change (α_ (c ⊗ c') N.X Y).inv ≫ (α_ c c' N.X).hom ▷ Y =
      (α_ c c' (N.X ⊗ Y)).hom ≫ c ◁ (α_ c' N.X Y).inv ≫ (α_ c (c' ⊗ N.X) Y).inv
    monoidal)
  μₗ_unitality N := RightMod.hom_ext (by
    change (λ_ (N.X ⊗ Y)).hom = (α_ (𝟙_ C) N.X Y).inv ≫ (λ_ N.X).hom ▷ Y
    simp)
  δₗ_naturality_left f N := RightMod.hom_ext (by
    change (f ▷ N.X) ▷ Y ≫ (α_ _ N.X Y).hom = (α_ _ N.X Y).hom ≫ f ▷ (N.X ⊗ Y)
    simp)
  δₗ_naturality_right c {N N'} f := RightMod.hom_ext (by
    change (c ◁ f.1) ▷ Y ≫ (α_ c N'.X Y).hom = (α_ c N.X Y).hom ≫ c ◁ f.1 ▷ Y
    simp)
  δₗ_associativity c c' N := RightMod.hom_ext (by
    change (α_ (c ⊗ c') N.X Y).hom ≫ (α_ c c' (N.X ⊗ Y)).hom =
      (α_ c c' N.X).hom ▷ Y ≫ (α_ c (c' ⊗ N.X) Y).hom ≫ c ◁ (α_ c' N.X Y).hom
    monoidal)
  δₗ_unitality_inv N := RightMod.hom_ext (by
    change (λ_ (N.X ⊗ Y)).inv = (λ_ N.X).inv ▷ Y ≫ (α_ (𝟙_ C) N.X Y).hom
    simp)
  μₗ_comp_δₗ c N := RightMod.hom_ext (α_ c N.X Y).inv_hom_id
  δₗ_comp_μₗ c N := RightMod.hom_ext (α_ c N.X Y).hom_inv_id

end TensorCat.TensorFunctorModels
