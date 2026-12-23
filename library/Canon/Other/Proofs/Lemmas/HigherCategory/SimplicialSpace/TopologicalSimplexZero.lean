import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex

/-!
# The topological 0-simplex

It is a point, an instance where declared locally, the simplex being a standard one of Mathlib.
-/

namespace Canon.TopologicalSimplex

/-- The topological `0`-simplex has exactly one point. -/
@[reducible] noncomputable def uniqueZero : Unique (TopologicalSimplex 0) :=
  inferInstanceAs (Unique (stdSimplex ℝ (Fin 1)))

end Canon.TopologicalSimplex
