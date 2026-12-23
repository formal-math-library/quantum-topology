/-
Centred objects of the category of ribbon diagrams over the square: the objects whose points lie
on the centre line of the square and are framed by the first coordinate direction.
-/
import Canon.Lemmas.RibbonGraph.PointInduction
import Canon.Lemmas.RibbonGraph.Centred
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Centred objects

An object of the category of ribbon diagrams over the square is centred when its points lie on
the centre line `x = 1 / 2` of the square and are framed by the first coordinate direction. The
centred objects are closed under juxtaposition, so they form a full monoidal subcategory, and
every centred object is built from single points at the centre of the square by juxtaposition,
up to isomorphism (`RibbonGraphB.RibbonCat.induction_points_centred`, in the file on morphisms
given by arcs).

## Main definitions and results

* `RibbonGraphB.RibbonCat.centred`: the property of being centred, for the objects of the
  category of ribbon diagrams.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

namespace Boundary

variable {C : Type u}

/-- An object with some of the points of a centred object is centred. -/
theorem IsCentred.of_subset {A B : Boundary C} (hA : A.IsCentred) (h : B.pts ⊆ A.pts) :
    B.IsCentred :=
  fun a ha => hA a (h ha)

/-- The empty object is centred. -/
theorem isCentred_empty : (Boundary.empty : Boundary C).IsCentred :=
  fun a ha => absurd ha (Set.notMem_empty a)

/-- The dual of a centred object is centred. -/
theorem IsCentred.dual [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {A : Boundary C} (hA : A.IsCentred) : A.dual.IsCentred := by
  rintro _ ⟨a, ha, rfl⟩
  exact hA a ha

/-- A centred object without one of its points is centred. -/
theorem IsCentred.erase [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {A : Boundary C} (hA : A.IsCentred)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : (A.erase a).IsCentred :=
  hA.of_subset sdiff_subset

end Boundary

namespace RibbonCat

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The property of being centred, for the objects of the category of ribbon diagrams over the
square: the points lie on the centre line `x = 1 / 2` and are framed by the first coordinate
direction. -/
def centred : ObjectProperty (RibbonCat k C) :=
  fun A => Boundary.IsCentred A

attribute [local instance] RibbonCat.monoidalCategory

/-- The centred objects contain the unit object and are closed under juxtaposition. -/
instance centred_isMonoidal : (centred k C).IsMonoidal where
  prop_unit := Boundary.isCentred_empty
  prop_tensor _ _ hA hB := Boundary.IsCentred.tensor hA hB

end RibbonCat

end RibbonGraphB

end
