import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Simple

/-!
# Values of maps at points

Let `G` be a monoidal functor.  The maps from `G X` to `G Y` may be the families of maps from `X` to
`Y` over a set `B`.  Then products with an object on the left can permute the points of `B`.

## Main definitions

* `CategoryTheory.PointValues G B`: the values of maps at the points of `B`.
* `CategoryTheory.PointValues.moves`: objects that permute the points.
* `CategoryTheory.PointValues.degrees`: the group of the permutations by simple objects.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] {𝒜 : Type u₂}
  [Category.{v₂} 𝒜] [MonoidalCategory 𝒜] [Preadditive 𝒜]

/-- **Values at points** of the maps between values of a monoidal functor `G`: the maps from `G X`
to `G Y` are the families of maps from `X` to `Y` over `B`. -/
structure PointValues (G : C ⥤ 𝒜) [G.Monoidal] (B : Type*) where
  /-- The values of maps. -/
  values (X Y : C) : (G.obj X ⟶ G.obj Y) ≃+ (B → (X ⟶ Y))
  values_map {X Y : C} (f : X ⟶ Y) (b : B) : values X Y (G.map f) b = f
  values_comp {X Y Z : C} (f : G.obj X ⟶ G.obj Y) (g : G.obj Y ⟶ G.obj Z) (b : B) :
    values X Z (f ≫ g) b = values X Y f b ≫ values Y Z g b
  values_whiskerRight {X Y : C} (f : G.obj X ⟶ G.obj Y) (Z : C) (b : B) :
    values (X ⊗ Z) (Y ⊗ Z) (δ G X Z ≫ f ▷ G.obj Z ≫ μ G Y Z) b = values X Y f b ▷ Z

namespace PointValues

variable {G : C ⥤ 𝒜} [G.Monoidal] {B : Type*} (v : PointValues G B)

/-- The objects with the permutation `γ` of the points: products with them on the left have at `b`
the product with the value at `γ b`. -/
def moves (γ : Equiv.Perm B) : ObjectProperty C := fun X =>
  ∀ {Y Z : C} (f : G.obj Y ⟶ G.obj Z) (b : B),
    v.values (X ⊗ Y) (X ⊗ Z) (δ G X Y ≫ G.obj X ◁ f ≫ μ G X Z) b = X ◁ v.values Y Z f (γ b)

/-- The group of the permutations of the points by simple objects. -/
def degrees : Subgroup (Equiv.Perm B) := Subgroup.closure {γ | ∃ X, Simple X ∧ v.moves γ X}

end PointValues

end CategoryTheory
