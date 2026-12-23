/-
The components of a decomposition that are taken for balls are balls.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscPieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceUnion

/-!
# The balls of a decomposition

A component taken for a ball has sides, so it has boundary, and exact cocycles on them, so it is
not Haken: a sphere is in its boundary, and an irreducible manifold with that is the ball.

## Main results

* `LowDimensionalTopology.DiscDatum.nonempty_homeomorph_closedBall_of_isBallLike`.
* `LowDimensionalTopology.DiscDatum.nonempty_connectedComponent_homeomorph_closedBall`: off the union of the
  pieces the components are balls.
-/

open Set Metric Topology
open Manifold3 (IsTopologicalHaken tetrahedraSpace)
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (componentList hasSideList hasExactSidesList)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

variable {D : DiscDatum} {c : ℕ × List (List ℕ)}

/-- **A component that is taken for a ball is a ball.** -/
theorem nonempty_homeomorph_closedBall_of_isBallLike (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hD : isDecomposition c D = true)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace D.1)) {r : List ℕ}
    (hr : r ∈ tetraList D.1)
    (hball : isBallLike (componentList (D.1.1, tetraList D.1) r) = true) :
    Nonempty (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨-, hPt, -⟩ := isDecomposition_iff.1 hD
  obtain ⟨hside, hex⟩ := Bool.and_eq_true_iff.1 hball
  set e := componentList (D.1.1, tetraList D.1) r
  have : CompactSpace (tetrahedraSpace e) := NormalSurfaces.compactSpace_tetrahedraSpace
  have : ConnectedSpace (tetrahedraSpace e) := isConnected_iff_connectedSpace.1
    (NormalSurfaces.Haken.isConnected_componentList
      (NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList
        (isTetrahedronList_tetraList (NormalSurfaces.Haken.isTetrahedronList_of_test hPt))) hr)
  obtain ⟨o, hWm, hor, hirr, -⟩ := exists_orientation_piece hc hD hM hr
  have hb := (NormalSurfaces.Haken.hasSideList_iff_boundary_nonempty hWm).1 hside
  have hnot := mt (NormalSurfaces.Haken.isPi1Haken_iff_hasExactSidesList hWm ⟨o⟩ hirr hside).1
    fun h => Bool.noConfusion (h.symm.trans hex)
  rw [NormalSurfaces.Haken.isPi1Haken_iff_exists_component_not_sphere hWm ⟨o⟩ hirr hb] at hnot
  push Not at hnot
  obtain ⟨x, hx⟩ := hb
  obtain ⟨φ⟩ := hnot x hx
  exact NormalSurfaces.Haken.nonempty_homeomorph_closedBall_of_boundary_sphere hWm hor hirr hx φ

/-- **Off the pieces every component is a ball.** -/
theorem nonempty_connectedComponent_homeomorph_closedBall
    (hc : IsTopologicalHaken (tetrahedraSpace c)) (hD : isDecomposition c D = true)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace D.1)) {p : tetrahedraSpace D.1}
    (hp : p ∉ pieceUnion D) :
    Nonempty (connectedComponent p ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨r, hr, -, hball, himg⟩ := exists_isBallLike
    (NormalSurfaces.Haken.isTetrahedronList_of_test (isDecomposition_iff.1 hD).2.1) hp
  obtain ⟨f⟩ := nonempty_homeomorph_closedBall_of_isBallLike hc hD hM
    (mem_of_mem_componentStarts hr) hball
  exact ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr himg)).trans f⟩

end LowDimensionalTopology.DiscDatum
