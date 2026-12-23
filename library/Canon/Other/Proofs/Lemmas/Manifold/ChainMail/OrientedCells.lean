import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.DiscOrientation
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetCell
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.VertexBall

/-!
# The cells as discs of either orientation

Where `0`-handles can be straightened, the cells of the vertices and of the tetrahedra of a
triangulated connected oriented three-manifold are the closed unit balls of open embeddings of
space that carry the standard orientation to either orientation of the manifold.

## Main results

* `Canon.ChainMail.exists_vertexDiscs`, `Canon.ChainMail.exists_tetDiscs`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon.ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]

private theorem exists_isometries (H : Smoothing.HandleStraightens 0)
    (o : ManifoldOrientation (𝓡 3) M) (h : Space T ≃ₜ M)
    {d : E → Space T} (hd : IsOpenEmbedding d) :
    ∃ R : Bool → E ≃ₗᵢ[ℝ] E,
      IsTopologicallyOrientationPreserving (standardOrientation 3) o (h ∘ d ∘ R true) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (h ∘ d ∘ R false) :=
  exists_isometry_preserving_and_reversing H o (h.isOpenEmbedding.comp hd)

private theorem image_closedBall {X : Type*} (d : E → X) (R : E ≃ₗᵢ[ℝ] E) :
    (d ∘ R) '' closedBall 0 1 = d '' closedBall 0 1 := by
  rw [image_comp, R.image_closedBall, map_zero]

/-- The cell of a vertex is the disc of embeddings of both orientations. -/
theorem exists_vertexDiscs (H : Smoothing.HandleStraightens 0) (o : ManifoldOrientation (𝓡 3) M)
    (h : Space T ≃ₜ M) (v : Fin n) :
    ∃ d : Bool → E → Space T, (∀ b, IsOpenEmbedding (d b) ∧
        d b '' closedBall 0 1 = vertexCell T v ∧ ∀ z, 0 < (d b z).1 v) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) o (h ∘ d true) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (h ∘ d false) := by
  have := h.symm.isEmbedding.secondCountableTopology
  obtain ⟨d, hd, hcell, hstar⟩ := exists_vertexDisc h
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace)
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace) v
  obtain ⟨R, hR₁, hR₂⟩ := exists_isometries H o h hd
  exact ⟨fun b => d ∘ R b, fun b => ⟨hd.comp (R b).toHomeomorph.isOpenEmbedding,
    (image_closedBall d (R b)).trans hcell, fun z => hstar (R b z)⟩, hR₁, hR₂⟩

/-- The cell of a tetrahedron is the disc of embeddings of both orientations into the open
tetrahedron at height at most `2/3`. -/
theorem exists_tetDiscs (H : Smoothing.HandleStraightens 0) (o : ManifoldOrientation (𝓡 3) M)
    (h : Space T ≃ₜ M) (t : T.Simplex 3) :
    ∃ d : Bool → E → Space T, (∀ b, IsOpenEmbedding (d b) ∧
        d b '' closedBall 0 1 = tetCell T t ∧
        ∀ z, d b z ∈ lowSet T (2 / 3) ∧ ∀ i, 0 < (d b z).1 (t i)) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) o (h ∘ d true) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (h ∘ d false) := by
  obtain ⟨d, hd, hcell, hin⟩ := exists_tetDisc t
  obtain ⟨R, hR₁, hR₂⟩ := exists_isometries H o h hd
  exact ⟨fun b => d ∘ R b, fun b => ⟨hd.comp (R b).toHomeomorph.isOpenEmbedding,
    (image_closedBall d (R b)).trans hcell, fun z => hin (R b z)⟩, hR₁, hR₂⟩

end Canon.ChainMail

end
