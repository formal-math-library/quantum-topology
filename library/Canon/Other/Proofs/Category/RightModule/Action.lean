import Canon.Other.Proofs.Category.RightModule
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The action of a monoidal category on right modules

For an algebra object `A` of a monoidal category `C`, the category of right `A`-modules in `C` is a
left `C`-module category: an object of `C` acts by tensoring on the left.
-/

open CategoryTheory MonoidalCategory MonObj

namespace Canon.RightModule

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- An isomorphism of underlying objects that commutes with the actions gives an isomorphism of
modules. -/
@[simps]
def isoMk {M N : RightModule A} (e : M.X ≅ N.X) (h : M.act ≫ e.hom = (e.hom ▷ A) ≫ N.act) :
    M ≅ N where
  hom := { hom := e.hom, act_hom := h }
  inv :=
    { hom := e.inv
      act_hom := by rw [← cancel_mono e.hom, Category.assoc, Category.assoc, h]; simp }

/-- The module `c ⊗ M`, on which `A` acts through the second factor. -/
@[simps, reducible]
def tensorLeft (c : C) (M : RightModule A) : RightModule A where
  X := c ⊗ M.X
  act := (α_ c M.X A).hom ≫ (c ◁ M.act)
  act_one := by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, M.act_one]
    simp
  act_mul := by
    simp only [associator_naturality_right_assoc, comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, ← M.act_mul]
    simp

/-- The left action of `C` on right `A`-modules, by tensoring on the left. -/
@[simps -isSimp]
instance leftAction : MonoidalLeftAction C (RightModule A) where
  actionObj c M := tensorLeft c M
  actionHomLeft f M :=
    { hom := f ▷ M.X
      act_hom := by
        rw [Category.assoc, whisker_exchange, ← associator_naturality_left_assoc] }
  actionHomRight c _ _ f :=
    { hom := c ◁ f.hom
      act_hom := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, f.act_hom,
          MonoidalCategory.whiskerLeft_comp, associator_naturality_middle_assoc] }
  actionAssocIso c c' M := isoMk (α_ c c' M.X) (by simp)
  actionUnitIso M := isoMk (λ_ M.X) (by simp)
  actionHom_def := by intros; rfl
  actionHomRight_id := by intros; ext; simp
  id_actionHomLeft := by intros; ext; simp
  actionHom_comp := by intros; ext; simp [whisker_exchange_assoc]
  actionAssocIso_hom_naturality := by intros; ext; simp [tensorHom_def]
  actionUnitIso_hom_naturality := by intros; ext; simp
  whiskerLeft_actionHomLeft := by intros; ext; simp
  whiskerRight_actionHomLeft := by intros; ext; simp
  associator_actionHom := by intros; ext; simp
  leftUnitor_actionHom := by intros; ext; simp
  rightUnitor_actionHom := by intros; ext; simp

end Canon.RightModule
