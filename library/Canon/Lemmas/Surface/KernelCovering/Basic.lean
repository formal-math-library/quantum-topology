/-
First lemmas: the covering of a surface for the kernel of a homomorphism.
-/
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The covering of a surface for the kernel of a homomorphism: first lemmas
-/

universe u v

namespace Surface.IsOfType

variable {S : Type u} [TopologicalSpace S] {g n p : ℕ}

/-- A surface of type `(g, n, p)` is locally path-connected. -/
theorem locallyPathConnectedSpace (hS : IsOfType S g n p) : LocallyPathConnectedSpace S :=
  hS.isTopologicalManifold.locallyPathConnectedSpace

/-- A surface of type `(g, n, p)` is path-connected. -/
theorem pathConnectedSpace (hS : IsOfType S g n p) : PathConnectedSpace S :=
  have := hS.connectedSpace
  hS.isTopologicalManifold.pathConnectedSpace

end Surface.IsOfType
