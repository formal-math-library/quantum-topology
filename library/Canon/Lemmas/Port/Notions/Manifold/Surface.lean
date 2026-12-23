import Canon.Lemmas.Port.Notions.Manifold.FirstHomology
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Compact oriented surfaces by genus and number of boundary circles

The surface `S_{g,b}` is described by a predicate: a compact connected orientable 2-manifold
with `b` boundary components whose first homology is free of rank `2g`, increased by `b - 1`
when there is boundary. By the classification of surfaces this determines it up to homeomorphism.
-/

namespace Port

/-- A space is a surface of type `(g, b)` when it is a compact connected orientable topological
2-manifold with exactly `b` boundary components and first integral homology free of rank
`2g + b - 1`, read as `2g` when `b = 0`; such a surface has genus `g`.

-/
structure IsSurfaceOfType (g b : ℕ) (S : Type*) [TopologicalSpace S] : Prop where
  orientable : IsOrientableManifold 2 S
  compactSpace : CompactSpace S
  connectedSpace : ConnectedSpace S
  boundaryComponents : Nonempty (ConnectedComponents (manifoldBoundary 2 S) ≃ Fin b)
  firstHomology : ∀ x : S, Nonempty (AbelianizedFundamentalGroup S x ≃+ (Fin (2 * g + (b - 1)) → ℤ))

/-- The Euler characteristic `2 - 2g - b` of a surface of genus `g` with `b` boundary circles.

-/
def surfaceEulerChar (g b : ℕ) : ℤ :=
  2 - 2 * (g : ℤ) - (b : ℤ)

end Port
