/-
Two drawings show the same graph exactly when they are isotopic.
-/
import Canon.Lemmas.PlaneMaps.Webs.Sphere
import Canon.RelativeModular.Spherical.ModifiedSixJ

/-!
# The same graph means isotopic in the sphere

The relation between the drawings of one graph is defined by moves. It is isotopy in the sphere.

## Main results

* `CategoryTheory.PivotalCategoryB.MarkedDrawing.sameGraph_iff_exists_isotopy`
-/

namespace CategoryTheory.PivotalCategoryB.MarkedDrawing

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **The same graph means isotopic in the sphere.** Two drawings show the same graph exactly when a
homeomorphism of the sphere that is isotopic to the identity carries one figure to the other: the
germs of the strands, with their colours and directions, and the vertices, each with its ends in
cyclic order, their strands and its vector. -/
theorem sameGraph_iff_exists_isotopy {P P' : MarkedDrawing C} :
    P.SameGraph P' ↔ ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      _root_.Prod.map id (Filter.map φ) '' strandGerms (graphCoupons C) (P.lower ≫ P.upper) =
        strandGerms (graphCoupons C) (P'.lower ≫ P'.upper) ∧
      _root_.Prod.map φ (_root_.Prod.map id (List.map (Filter.map φ))) ''
          vertexStars (graphCoupons C) (P.lower ≫ P.upper) =
        vertexStars (graphCoupons C) (P'.lower ≫ P'.upper) :=
  ⟨fun h => isotopicDrawings_of_eqvGen (Quot.eqvGen_exact h), fun h => IsotopicDrawings.mk_eq h⟩

end CategoryTheory.PivotalCategoryB.MarkedDrawing
