/-
Free left modules of an algebra object as objects of its right module category.
-/
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Free modules in the category of left modules of an algebra

For an algebra object `B` of a monoidal category `C` the category of left `B`-modules is a
right `C`-module category, and `Mod.regular B ⊙ᵣ X` is the free module on `X`.

* `TensorCat.FreeLeftModule.lift`: the module map out of a free module defined by a morphism
  out of the generating object, with `gen` its inverse.
* `TensorCat.FreeLeftModule.lift_comp`: the composition of maps of free modules.
* `TensorCat.FreeLeftModule.actionAssoc_lift_actionAssoc_inv`: acting on a map of free modules.
-/

universe v u w

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj

namespace TensorCat

namespace FreeLeftModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (B : C) [MonObj B]

/-- The free left `B`-module on `X`. -/
abbrev free (X : C) : Mod C B := Mod.regular B ⊙ᵣ X

/-- The generators of the free module on `X`. -/
def unitGen (X : C) : X ⟶ B ⊗ X := (λ_ X).inv ≫ η[B] ▷ X

variable {B}

/-- The module map out of the free module on `X` given on the generators by `g`. -/
def lift {X : C} {N : Mod C B} (g : X ⟶ N.X) : free B X ⟶ N :=
  Mod.Hom.mk' (B ◁ g ≫ γ[B, N.X]) (by
    change ((α_ B B X).inv ≫ μ[B] ▷ X) ≫ B ◁ g ≫ γ[B, N.X] =
      B ◁ (B ◁ g ≫ γ[B, N.X]) ≫ γ[B, N.X]
    rw [Category.assoc, ← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, show μ[B] ▷ N.X ≫ γ[B, N.X] = (α_ B B N.X).hom ≫ B ◁ γ[B, N.X] ≫ γ[B, N.X]
        from ModObj.mul_smul_self B N.X]
    simp)

/-- The restriction of a module map to the generators. -/
def gen {X : C} {N : Mod C B} (f : free B X ⟶ N) : X ⟶ N.X := unitGen B X ≫ f.hom

/-- A map out of a free module is the lift of its restriction to the generators. -/
theorem lift_gen {X : C} {N : Mod C B} (f : free B X ⟶ N) : lift (gen f) = f := by
  refine Mod.hom_ext _ _ ?_
  have hg : ((α_ B B X).inv ≫ μ[B] ▷ X) ≫ f.hom = B ◁ f.hom ≫ γ[B, N.X] :=
    f.isModHom.smul_hom
  have key : B ◁ unitGen B X ≫ (α_ B B X).inv ≫ μ[B] ▷ X = 𝟙 (B ⊗ X) := by
    rw [unitGen, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
    monoidal
  have main : ∀ h : B ⊗ X ⟶ N.X, ((α_ B B X).inv ≫ μ[B] ▷ X) ≫ h = B ◁ h ≫ γ[B, N.X] →
      B ◁ (unitGen B X ≫ h) ≫ γ[B, N.X] = h := fun h hh => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hh, ← Category.assoc, key,
      Category.id_comp]
  exact main f.hom hg

/-- The restriction of a lift to the generators is the given morphism. -/
theorem gen_lift {X : C} {N : Mod C B} (g : X ⟶ N.X) : gen (lift g) = g := by
  change ((λ_ X).inv ≫ η[B] ▷ X) ≫ B ◁ g ≫ γ[B, N.X] = g
  rw [Category.assoc, ← whisker_exchange_assoc,
    show η[B] ▷ N.X ≫ γ[B, N.X] = (λ_ N.X).hom from ModObj.one_smul_self B N.X]
  simp

/-- A lift followed by a module map. -/
theorem lift_comp {X : C} {N N' : Mod C B} (g : X ⟶ N.X) (f : N ⟶ N') :
    lift g ≫ f = lift (g ≫ f.hom) := by
  refine Mod.hom_ext _ _ ?_
  change (B ◁ g ≫ γ[B, N.X]) ≫ f.hom = B ◁ (g ≫ f.hom) ≫ γ[B, N'.X]
  rw [Category.assoc, show γ[B, N.X] ≫ f.hom = B ◁ f.hom ≫ γ[B, N'.X] from
    f.isModHom.smul_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A morphism of generators followed by a lift. -/
theorem actionHomRight_lift {X X' : C} {N : Mod C B} (h : X ⟶ X') (g : X' ⟶ N.X) :
    Mod.regular B ⊴ᵣ h ≫ lift g = lift (h ≫ g) := by
  refine Mod.hom_ext _ _ ?_
  change B ◁ h ≫ B ◁ g ≫ γ[B, N.X] = B ◁ (h ≫ g) ≫ γ[B, N.X]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Acting on a map of free modules, seen along the associativity of the action as a map of
free modules. -/
theorem actionAssoc_lift_actionAssoc_inv {X Y Z : C} (f : X ⟶ B ⊗ Y) :
    (αᵣ (Mod.regular B) X Z).hom ≫ lift (N := free B Y) f ⊵ᵣ Z ≫
        (αᵣ (Mod.regular B) Y Z).inv =
      lift (N := free B (Y ⊗ Z)) (f ▷ Z ≫ (α_ B Y Z).hom) := by
  refine Mod.hom_ext _ _ ?_
  change (α_ B X Z).inv ≫ (B ◁ f ≫ (α_ B B Y).inv ≫ μ[B] ▷ Y) ▷ Z ≫ (α_ B Y Z).hom =
    B ◁ (f ▷ Z ≫ (α_ B Y Z).hom) ≫ (α_ B B (Y ⊗ Z)).inv ≫ μ[B] ▷ (Y ⊗ Z)
  monoidal

/-- The lift of the generators is the identity of the free module. -/
theorem lift_unitGen (X : C) : lift (N := free B X) (unitGen B X) = 𝟙 (free B X) := by
  refine Mod.hom_ext _ _ ?_
  change B ◁ ((λ_ X).inv ≫ η[B] ▷ X) ≫ (α_ B B X).inv ≫ μ[B] ▷ X = 𝟙 (B ⊗ X)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
  monoidal

section Linear

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The lift is homogeneous. -/
theorem lift_smul {X : C} {N : Mod C B} (r : k) (g : X ⟶ N.X) :
    lift (r • g) = r • lift g := by
  refine Mod.hom_ext _ _ ?_
  change B ◁ (r • g) ≫ γ[B, N.X] = r • (B ◁ g ≫ γ[B, N.X])
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

/-- The lift of zero is zero. -/
theorem lift_zero {X : C} {N : Mod C B} : lift (0 : X ⟶ N.X) = 0 := by
  refine Mod.hom_ext _ _ ?_
  change B ◁ (0 : X ⟶ N.X) ≫ γ[B, N.X] = 0
  rw [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]

/-- The right action on module maps is linear in the map. -/
theorem smul_actionHomLeft {M N : Mod C B} (r : k) (f : M ⟶ N) (c : C) :
    (r • f) ⊵ᵣ c = r • (f ⊵ᵣ c) := by
  refine Mod.hom_ext _ _ ?_
  change (r • f.hom) ▷ c = r • (f.hom ▷ c)
  rw [MonoidalLinear.smul_whiskerRight]

end Linear

end FreeLeftModule

end TensorCat
