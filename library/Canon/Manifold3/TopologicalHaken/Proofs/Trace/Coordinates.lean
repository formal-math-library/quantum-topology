/-
Least developing coordinates of a Haken input.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Coordinates
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.TopologicalHaken.Proofs.CohomologyTest
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Smooth

/-!
# Least developing coordinates of a Haken input

On a listed closed manifold that is Haken some coordinates develop over the fundamental group, are
no union of spheres and are least among these.

## Main results

* `NormalSurfaces.Haken.exists_isLeastDeveloping_of_isPi1Haken`
-/

open TetrahedralGluing NormalSurface

namespace NormalSurfaces.Haken

/-- **A Haken input has least developing coordinates** for the translations of its faces. -/
theorem exists_isLeastDeveloping_of_isPi1Haken {d : ℕ × List (List ℕ)}
    (g : TetrahedralGluing (Fin (tetraList d).length))
    (hd : Manifold3.IsTriangulatedClosedManifold d) (hg : g.numberList = listedGluing d)
    (h : IsHakenInput g) (hH : Manifold3.IsPi1Haken g.space) [PathConnectedSpace g.space]
    (x₀ : g.space) : ∃ x, IsLeastDeveloping g (faceTranslation x₀) x := by
  obtain ⟨f, hf, hinj, hloc, hob⟩ := exists_position g hd hg h hH
  have := hloc
  have hs := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1
    h.closed).1.semilocallySimplyConnected
  exact exists_isLeastDeveloping_of_position (g.hasNoReversedEdge_of_isClosedManifold h.closed)
    hs x₀ hf hinj hob

end NormalSurfaces.Haken
