import Mathlib.AlgebraicTopology.SingularSet

/-!
# Topological simplices as parameter spaces

Families parametrised by a simplex are pulled back along the continuous maps which Mathlib's
functor `SimplexCategory.toTop₀` gives to the monotone maps.
-/

open CategoryTheory

namespace Canon

/-- The topological `l`-simplex: the points of `ℝ^{l+1}` with non-negative coordinates of sum `1`,
with the subspace topology.

-/
abbrev TopologicalSimplex (l : ℕ) : Type := stdSimplex ℝ (Fin (l + 1))

namespace TopologicalSimplex

/-- The affine map of topological simplices induced by a monotone map of vertices. -/
noncomputable def map {a b : SimplexCategory} (f : a ⟶ b) :
    C(TopologicalSimplex a.len, TopologicalSimplex b.len) :=
  (SimplexCategory.toTop₀.map f).hom

@[simp] theorem map_id (a : SimplexCategory) : map (𝟙 a) = ContinuousMap.id _ :=
  congrArg TopCat.Hom.hom (SimplexCategory.toTop₀.map_id a)

@[simp] theorem map_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    map (f ≫ g) = (map g).comp (map f) :=
  congrArg TopCat.Hom.hom (SimplexCategory.toTop₀.map_comp f g)

end TopologicalSimplex

end Canon
