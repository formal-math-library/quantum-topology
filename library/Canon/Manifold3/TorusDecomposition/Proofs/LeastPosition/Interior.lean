import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.BoundaryPush
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.PiTwo
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SmoothBalls
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# The interior of a compact orientable irreducible 3-manifold

The crossings of surfaces off the boundary are worked on in the interior, seen as a manifold
without boundary: it is connected and oriented, spheres bound balls in it and every sphere in it
is null-homotopic.

* `NormalSurfaces.TorusUniqueness.exists_interiorSpace`: this manifold, with its open embedding.
-/

open Set Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The interior of a compact, connected, orientable, irreducible 3-manifold is the image under an
open embedding of a connected oriented manifold without boundary in which spheres bound balls and
are null-homotopic. -/
theorem exists_interiorSpace {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : ConnectedSpace N) (_ : ChartedSpace E3 N) (_ : IsManifold (𝓡 3) ∞ N) (ι : N → M),
      Nonempty (Canon.ManifoldOrientation (𝓡 3) N) ∧ IsOpenEmbedding ι ∧
        range ι = Canon.manifoldInterior 3 M ∧
        Canon.Chartwise.SpheresBoundBalls (univ : Set N) ∧ ∀ x, Subsingleton (π_ 2 N x) := by
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace (n := 3) hM
  obtain ⟨o⟩ := hM
  obtain ⟨N, _, _, _, _, _, o₀, ι, -, hι, hr, -⟩ := Canon.exists_interiorModel o.toOther
  have hr' : range ι = Canon.manifoldInterior 3 M :=
    hr.trans TopManifold.other_manifoldInterior_eq_modelInterior.symm
  let e : Canon.manifoldInterior 3 M ≃ₜ N :=
    (hι.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr')).symm
  have hO : Canon.IsTopologicalManifoldWithBoundary 3 M := hor.1
  have hirr' : Canon.IsIrreducible M := hirr.toOther (.ofOther hO)
  have : ConnectedSpace N := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have hne : (Canon.manifoldInterior 3 M).Nonempty := hO.dense_manifoldInterior.nonempty
    have := isConnected_iff_connectedSpace.1 ⟨hne, hO.isPreconnected_manifoldInterior⟩
    exact e.surjective.connectedSpace e.continuous
  obtain ⟨K⟩ := hO.nonempty_collarPush
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, ⟨o₀⟩, hι, hr', Canon.Chartwise.spheresBoundBalls_univ_of_isIrreducible o₀
      (hirr'.isIrreducible_manifoldInterior.of_homeomorph e),
    fun x => Canon.subsingleton_piTwo_of_homeomorph e
      (TorusFamily.subsingleton_piTwo_manifoldInterior (hirr'.subsingleton_piTwo hor) K _)⟩

end NormalSurfaces.TorusUniqueness
