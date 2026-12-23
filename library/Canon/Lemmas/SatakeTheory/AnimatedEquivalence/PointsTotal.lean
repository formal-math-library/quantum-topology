import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiagramPointsTotal
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.Points

/-!
# Pairs of a simplex and a point, mapped to the points of an algebra

A family of points of a diagram `p` of polynomial algebras in the cycles of `R ⊗ Ω(Δ^•)` maps the
pairs of a simplex and a map from a polynomial algebra `a` to the algebra of its first vertex to
the points of `R` at `a`.  The map factors through the points of the simplicial algebra of `p`.

## Main definitions and results

* `SatakeTheory.AnimatedEquivalence.pointsTotal c a`: the map.
* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_pointsTotal`: it is a weak equivalence if the
  two maps of the factorisation are.
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {k : Type u} [CommRing k] {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
  {R : CommDGAlgCat.{u} k} (c : PointsFamily p (cycleAlgebra R)) (a : PolynomialAlgebraCat k)

/-- A simplex and a map to the algebra of its first vertex give a point through the family. -/
def pointsTotal : diagramPointsTotal p a ⟶ pointsSpace R a where
  app _ := ↾fun d => (c.point d.1).comp d.2
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    obtain ⟨σ, u⟩ := d
    change (c.point (K.map θ σ)).comp (AlgHom.comp (diagramTransition p θ σ) u) =
      ((cycleAlgebra R).map θ).hom.comp ((c.point σ).comp u)
    rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, c.map_point]

/-- The map factors through the points of the simplicial algebra of the diagram. -/
theorem diagramPointsTotalMap_comp_algHomSetMap :
    diagramPointsTotalMap p a ≫ algHomSetMap (diagramAlgebra.desc p c) a = pointsTotal c a := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun d => ?_
  exact (AlgHom.comp_assoc _ _ _).symm.trans (congrArg (AlgHom.comp · d.2)
    (jointDesc_comp_jointIncl (fun τ : K.obj n => c.point τ) d.1))

variable {c} in
/-- The pairs are weakly equivalent to the points of `R` when they are so to the points of the
simplicial algebra of the diagram and this algebra has the homotopy of `R`. -/
theorem isWeakEquivalence_pointsTotal
    (hc : IsMooreEquivalence (algebraGroupMap (diagramAlgebra.desc p c)))
    (hp : HigherCat.IsWeakEquivalence (diagramPointsTotalMap p a)) :
    HigherCat.IsWeakEquivalence (pointsTotal c a) := by
  rw [← diagramPointsTotalMap_comp_algHomSetMap]
  exact hp.comp (isWeakEquivalence_algHomSetMap hc a)

end SatakeTheory.AnimatedEquivalence

end
