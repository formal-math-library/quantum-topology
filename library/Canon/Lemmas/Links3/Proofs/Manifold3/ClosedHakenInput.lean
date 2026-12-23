/-
The closed inputs of the algorithm that recognises Haken manifolds.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Assembly
import Canon.Published3.Manifold3.ClosedIrreducible

/-!
# Closed inputs of the recognition of Haken manifolds

## Main result

* `Published3.Links.ClosedHakenInput.isHakenInput_iff`: the gluings of tetrahedra that the algorithm
  admits are those whose space is a connected, closed, orientable, irreducible 3-manifold.
-/

namespace Published3.Links.ClosedHakenInput

open NormalSurfaces.Haken

/-- A gluing of tetrahedra is admitted by the algorithm exactly when its space is a connected,
closed, orientable and irreducible 3-manifold. -/
theorem isHakenInput_iff {n : ℕ} {g : TetrahedralGluing (Fin n)} :
    IsHakenInput g ↔ IsClosedIrreducible g.space :=
  ⟨fun h => ⟨h.closed, h.connected, h.orientable, h.irreducible⟩,
    fun h => ⟨h.connectedSpace, h.isClosedManifold, h.orientable, h.isIrreducible⟩⟩

end Published3.Links.ClosedHakenInput
