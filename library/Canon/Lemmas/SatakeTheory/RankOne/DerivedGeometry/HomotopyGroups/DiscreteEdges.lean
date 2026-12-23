import Canon.DerivedGeometry.Etale
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups

/-!
# Edges between discrete animated algebras

A map of algebras gives an edge between their discrete animated algebras, and along any edge from
the discrete algebra of the ground ring the map on `π₀` is the structure map, up to isomorphism.
-/

namespace SatakeTheory.RankOne.DerivedGeometry.DiscreteValues

open _root_.DerivedGeometry _root_.DerivedGeometry.DiscreteValues

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat animatedAlgebras MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed

noncomputable section

variable {k : Type u} [CommRing k]

/-- The discrete animated algebra of a one-term chain is that of its algebra. -/
theorem discreteSimplex_mk₀ (A : Type u) [CommRing A] [Algebra k A] :
    discreteSimplex (m := op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k A)) =
      animatedAlgebras.ofAlgebra (k := k) A := by
  apply Subtype.ext
  show (curry (algebraPointsMap k)).app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k A)) =
    SSet.diagramVertex (spacesOfFunctor (pointsFunctor (k := k) A))
  rw [← algebraPointsMap_const k (CommAlgCat.of k A),
    ← homOfVertex_curry (algebraPointsMap k) (ComposableArrows.mk₀ (CommAlgCat.of k A)),
    SSet.diagramVertex_homOfVertex_eq]

end

end SatakeTheory.RankOne.DerivedGeometry.DiscreteValues
