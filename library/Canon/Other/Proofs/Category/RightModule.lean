import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Right modules over an algebra object

The category of right modules over an algebra object `A` of a monoidal category `C`. That it is a
left `C`-module category is in `Canon/Category/RightModule/Action.lean`.
-/

open CategoryTheory MonoidalCategory MonObj

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A right module over an algebra object `A`: an object with an associative and unital action of
`A` from the right.

-/
structure RightModule (A : C) [MonObj A] where
  /-- The underlying object. -/
  X : C
  /-- The action of `A`. -/
  act : X ⊗ A ⟶ X
  /-- The unit of `A` acts as the identity. -/
  act_one : (X ◁ η) ≫ act = (ρ_ X).hom
  /-- Acting by a product is acting twice. -/
  act_mul : (α_ X A A).hom ≫ (X ◁ μ) ≫ act = (act ▷ A) ≫ act

namespace RightModule

variable {A : C} [MonObj A]

/-- A morphism of right modules commutes with the actions. -/
@[ext]
structure Hom (M N : RightModule A) where
  /-- The underlying morphism. -/
  hom : M.X ⟶ N.X
  act_hom : M.act ≫ hom = (hom ▷ A) ≫ N.act := by cat_disch

attribute [reassoc (attr := simp)] Hom.act_hom

instance : Category (RightModule A) where
  Hom := Hom
  id M := { hom := 𝟙 M.X }
  comp f g := { hom := f.hom ≫ g.hom }

@[ext]
theorem hom_ext {M N : RightModule A} (f g : M ⟶ N) (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom (M : RightModule A) : (𝟙 M : M ⟶ M).hom = 𝟙 M.X :=
  rfl

@[simp]
theorem comp_hom {M N P : RightModule A} (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- The functor forgetting the action. -/
@[simps]
def forget (A : C) [MonObj A] : RightModule A ⥤ C where
  obj M := M.X
  map f := f.hom

end RightModule

end Canon
