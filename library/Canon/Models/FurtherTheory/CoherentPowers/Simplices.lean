import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The category of simplices

The simplices of a simplicial set, with the operators that carry the second simplex to the first.

## Main definitions

* `FurtherTheory.SimplexOf`
-/

universe u

open CategoryTheory Opposite

namespace FurtherTheory

variable {A : SSet.{u}}

/-- A simplex of `A`. -/
structure SimplexOf (A : SSet.{u}) : Type u where
  /-- The dimension. -/
  len : SimplexCategory
  /-- The simplex. -/
  simplex : A.obj (op len)

namespace SimplexOf

/-- An operator that carries the second simplex to the first. -/
@[ext]
structure Hom (x y : SimplexOf A) : Type u where
  /-- The operator. -/
  operator : x.len ⟶ y.len
  map_simplex : A.map operator.op y.simplex = x.simplex

/-- Operators compose. -/
@[simps]
def Hom.comp {x y z : SimplexOf A} (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨f.operator ≫ g.operator, by
    rw [op_comp, Functor.map_comp_apply, g.map_simplex, f.map_simplex]⟩

instance category : SmallCategory (SimplexOf A) where
  Hom := Hom
  id _ := ⟨𝟙 _, A.map_id_apply _ _⟩
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

end SimplexOf

end FurtherTheory
