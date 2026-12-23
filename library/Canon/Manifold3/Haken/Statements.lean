/-
Waldhausen's rigidity theorem for closed Haken manifolds.
-/
import Canon.Manifold3.Haken
import Mathlib.Topology.Homotopy.Equiv

/-!
# Waldhausen's rigidity theorem

The statement that closed Haken 3-manifolds are determined up to homeomorphism by their homotopy
type.  A closed 3-manifold is a compact, Hausdorff, second countable space with a smooth atlas
modelled on the half-space `EuclideanHalfSpace 3` and with empty boundary.
-/

namespace Manifold3

open scoped Manifold ContDiff ContinuousMap

/-- **Waldhausen's rigidity theorem.**  Let `M` and `N` be closed, connected Haken 3-manifolds.
If `M` and `N` are homotopy equivalent, then they are homeomorphic.

Catalogue: qt-lem-waldhausen-rigidity-theorem
Convention: `M` and `N` are connected; otherwise our formalisation of the text fails in Lean, as one sees by adding to a Haken manifold either of two lens spaces that are homotopy equivalent and not homeomorphic.
First proved or stated (we believe): Waldhausen (1968), On irreducible 3-manifolds which are sufficiently large. -/
theorem nonempty_homeomorph_of_homotopyEquiv_of_isHaken
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    (N : Type*) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    [CompactSpace N] [BoundarylessManifold (𝓡∂ 3) N] [ConnectedSpace N]
    (hM : IsHaken M) (hN : IsHaken N) (h : Nonempty (M ≃ₕ N)) :
    Nonempty (M ≃ₜ N) := sorry

end Manifold3
