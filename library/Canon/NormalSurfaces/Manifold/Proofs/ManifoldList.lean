/-
The closed manifolds among the gluings, decided on lists.
-/
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge
import Canon.Lemmas.NormalSurfaces.Verifier.ManifoldCheck
import Canon.NormalSurfaces.Manifold.Proofs.SphericalGluing
import Canon.NormalSurfaces.ZeroEfficient.Proofs.VertexLinks.Spherical

/-!
# Closed manifolds from lists of gluings

The space of a gluing is a closed 3-manifold exactly when no edge is reversed and every vertex is
spherical, so the test on lists decides it.

## Main results

* `NormalSurfaces.isManifoldList_iff_isClosedManifold`.
-/

open TetrahedralGluing

namespace NormalSurfaces

/-- **The test on lists decides whether the glued space is a closed manifold.** -/
theorem isManifoldList_iff_isClosedManifold {n : ℕ} (g : TetrahedralGluing (Fin n)) :
    isManifoldList g.numberList = true ↔ TopManifold.IsClosedManifold 3 g.space :=
  (isManifoldList_iff g).trans
    ⟨fun h => isClosedManifold_of_isSphericalVertex g h.1 h.2,
      fun hM => ⟨g.hasNoReversedEdge_of_isClosedManifold hM,
        fun _ hv => isSphericalVertex_of_isClosedManifold g hM hv⟩⟩

end NormalSurfaces
