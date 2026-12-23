/-
Cores of simplicial sets and equivalent functors.
-/
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.EdgeSubcomplex
import Canon.InfinityCat.EquivalentFunctors

/-!
# Cores and equivalent functors

The core of a simplicial set is the simplicial subset on its invertible edges.  Two functors are
equivalent when they are isomorphic vertices of the simplicial set of functors.

## Main results

* `SharedLemmasB.EdgeCores.core_eq`: the core by its edges.
* `SharedLemmasB.EdgeCores.areEquivalentFunctors_iff`: equivalent functors as isomorphic vertices.
-/

universe u

namespace SharedLemmasB.EdgeCores

/-- The core is the simplicial subset on the invertible edges. -/
theorem core_eq (X : SSet.{u}) :
    InfinityCat.core X = InfinityCat.edgeSubcomplex X
      {e | InfinityCat.IsInvertibleEdge (SSet.Edge.mk' e)} :=
  rfl

/-- Functors are equivalent exactly when their vertices in the simplicial set of functors are
isomorphic. -/
theorem areEquivalentFunctors_iff {C D : SSet.{u}} (F G : C ⟶ D) :
    InfinityCat.AreEquivalentFunctors F G ↔
      SSet.VertexIso _ (SSet.diagramVertex F) (SSet.diagramVertex G) :=
  Iff.rfl

end SharedLemmasB.EdgeCores
