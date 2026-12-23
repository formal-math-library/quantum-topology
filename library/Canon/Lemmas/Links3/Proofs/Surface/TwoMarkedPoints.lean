import Canon.Lemmas.Links3.Proofs.Surface.MarkedSurface
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface
import Canon.Published3.Surface.TwoMarkedPoints

/-!
# Marked surfaces with at least two marked points
-/

open scoped Manifold ContDiff

namespace Published3.Links

/-- The marked surface of a punctured surface is 2P-marked exactly when the punctured surface is a
bordered surface with at least two marked points. -/
theorem is2PMarked_markedSurfaceOfPunctured_iff {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]
    (P : Manifold.PuncturedSurface (𝓡∂ 2) S) :
    (markedSurfaceOfPunctured P).Is2PMarked ↔ HasTwoMarkedPoints P := by
  constructor
  · rintro ⟨h1, h2, -, h3⟩
    exact ⟨h1, h2, Finset.one_lt_card_iff_nontrivial.1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, ⟨h3.nonempty, exists_mem_marked P⟩, Finset.one_lt_card_iff_nontrivial.2 h3⟩

/-- **Two marked points.**  A marked surface is 2P-marked exactly when it is the marked surface of a
bordered surface with at least two marked points. -/
theorem is2PMarked_iff_hasTwoMarkedPoints (M : Canon.MarkedSurface) :
    M.Is2PMarked ↔ ∃ P : Manifold.PuncturedSurface (𝓡∂ 2) M.carrier,
      markedSurfaceOfPunctured P = M ∧ HasTwoMarkedPoints P := by
  constructor
  · intro h
    exact ⟨puncturedSurfaceOfMarked M h.2.2.1.2, rfl,
      (is2PMarked_markedSurfaceOfPunctured_iff (puncturedSurfaceOfMarked M h.2.2.1.2)).1 h⟩
  · rintro ⟨P, hP, h⟩
    rw [← hP]
    exact (is2PMarked_markedSurfaceOfPunctured_iff P).2 h

end Published3.Links
