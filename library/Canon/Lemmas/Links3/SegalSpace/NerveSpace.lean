import Canon.HigherCat.NUple
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The discrete nerve of a category as an n-uple simplicial space

The nerve of a category, its sets of simplices regarded as discrete spaces, can be put in any of the
directions of an n-uple simplicial space. It is an example for the notions of higher categories.
-/

universe v u

open CategoryTheory HigherCat

namespace Published3

/-- The discrete nerve of a category in the direction `i` of an n-uple simplicial space, which is
constant in the other directions. -/
def nerveSpace {n : ℕ} (i : Fin n) (C : Type u) [Category.{v} C] :
    NUpleSimplicialSpace.{max u v} n :=
  (Pi.eval (fun _ : Fin n => SimplexCategory) i).op ⋙ nerve C ⋙
    SimplicialObject.const (Type (max u v))

/-- The objects of a category as the objects of its discrete nerve. -/
def nerveSpace.obj {n : ℕ} {i : Fin n} {C : Type u} [Category.{v} C] (x : C) :
    (nerveSpace i C).Obj :=
  ComposableArrows.mk₀ x

/-- The map of discrete nerves induced by a functor. -/
def nerveSpace.map {n : ℕ} (i : Fin n) {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) : nerveSpace i C ⟶ nerveSpace i D :=
  Functor.whiskerLeft _ (Functor.whiskerRight (nerveMap F) _)

end Published3
