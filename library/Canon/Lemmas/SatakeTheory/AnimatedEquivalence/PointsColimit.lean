import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.PointsCocones

/-!
# Algebras that corepresent families of points are colimits of polynomial algebras

If a family of points of a diagram of polynomial algebras in a semifree algebra `R` makes the
simplices of maps out of `R` into the strict families of points, up to weak equivalence, then the
cocone of the family is a colimit in the infinity-category of dg algebras. The cell algebra of the
diagram has such a family.

## Main results

* `SatakeTheory.AnimatedEquivalence.isColimitCocone_pointsCocone`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry HigherCat

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u}}
  {p : K ⟶ nerve (PolynomialAlgebraCat k)} {R : SemifreeObj k}

/-- **A family of points that corepresents the strict families gives a colimit cocone.** -/
theorem isColimitCocone_pointsCocone (c : PointsFamily p (cycleAlgebra R.1))
    (hc : ∀ S : SemifreeObj k, IsWeakEquivalence (mapsToPoints c S.1)) :
    IsColimitCocone (pointsCocone c) (CoherentNerve.vertexOf R) := by
  refine isColimitCocone_cylinder (pointsStrictCocone c) fun S => ?_
  have h := mapsToPoints_pointsToCocones p S (C := Over.mk (𝟙 K)) (R := R) c
  exact h ▸ (isWeakEquivalence_uliftFunctor_map (hc S)).comp
    (isWeakEquivalence_pointsToCocones p S (Over.mk (𝟙 K)))

end SatakeTheory.AnimatedEquivalence
