/-
3-manifolds whose boundary is empty or a union of tori.
-/
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Complex.Circle

/-!
# Empty or toroidal boundary

* `Manifold3.HasToroidalBoundary M`: the boundary of the 3-manifold `M` is a disjoint union of
  finitely many tori, possibly none.
-/

namespace Manifold3

/-- The space `M` has **empty or toroidal boundary**: its boundary as a 3-manifold is a disjoint
union of finitely many tori, that is, homeomorphic to `k` copies of `S¹ × S¹` for some `k ≥ 0`.
For `k = 0` the boundary is empty.

See more: detcherry-kalfagianni-gromov-norm p.5 ; afw-3-manifold-groups p.9
Convention: the boundary is `TopManifold.boundary 3`, with its subspace topology; finitely many tori, as the boundary of a compact manifold has; the predicate alone asks nothing of the interior. -/
def HasToroidalBoundary (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ k : ℕ, Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ Fin k × (Circle × Circle))

end Manifold3
