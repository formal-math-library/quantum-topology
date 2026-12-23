import Canon.Other.Proofs.Manifold.SingularHomology
import Canon.Other.Proofs.Manifold.Topological

/-!
# Integral homology four-balls
-/

noncomputable section

namespace Canon

/-- An integral homology four-ball: a compact connected topological four-manifold with boundary
whose integral singular homology vanishes in positive degrees, so that it has the homology of a
point.

-/
structure IsIntegralHomologyFourBall (X : Type) [TopologicalSpace X] : Prop where
  isManifold : IsTopologicalManifoldWithBoundary 4 X
  compactSpace : CompactSpace X
  connectedSpace : ConnectedSpace X
  homology_eq_zero : ∀ k : ℕ, 0 < k → Subsingleton (singularHomology k X)

end Canon
