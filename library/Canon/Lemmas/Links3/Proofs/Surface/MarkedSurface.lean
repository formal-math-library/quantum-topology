/-
Marked surfaces and punctured surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Manifold.PuncturedSurface
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# Marked surfaces and punctured surfaces

A `Canon.MarkedSurface` is a compact oriented smooth surface, possibly with boundary, with a
finite set of marked points.  A `Manifold.PuncturedSurface` also asks that every component of the
boundary contains one of the points.  So the punctured surfaces are the marked surfaces with that
property: the two passages below keep the underlying surface, the orientation and the points, and
they are inverse to each other.

## Main definitions and results

* `Published3.Links.markedSurfaceOfPunctured`: the marked surface of a punctured surface.
* `Published3.Links.puncturedSurfaceOfMarked`: the punctured surface of a marked surface whose
  boundary components contain marked points.
* `Published3.Links.exists_markedSurfaceOfPunctured_eq_iff`: the marked surfaces that come from a
  punctured surface.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]

/-- The marked surface of a punctured surface: the same surface and orientation, marked at the
punctures. -/
def markedSurfaceOfPunctured (P : Manifold.PuncturedSurface (𝓡∂ 2) S) : Canon.MarkedSurface where
  carrier := S
  orientation := P.orientation.toOther
  marked := P.punctures

/-- The marked surface of a punctured surface has a marked point on every component of its
boundary. -/
theorem exists_mem_marked (P : Manifold.PuncturedSurface (𝓡∂ 2) S) :
    ∀ x ∈ (markedSurfaceOfPunctured P).boundary, ∃ p ∈ (markedSurfaceOfPunctured P).marked,
      p ∈ connectedComponentIn (markedSurfaceOfPunctured P).boundary x :=
  P.exists_mem_connectedComponentIn

end

/-- The punctured surface of a marked surface that has a marked point on every component of its
boundary: the same surface and orientation, punctured at the marked points. -/
def puncturedSurfaceOfMarked (M : Canon.MarkedSurface)
    (h : ∀ x ∈ M.boundary, ∃ p ∈ M.marked, p ∈ connectedComponentIn M.boundary x) :
    Manifold.PuncturedSurface (𝓡∂ 2) M.carrier where
  finrank_eq := finrank_euclideanSpace_fin
  orientation := Manifold.Orientation.ofOther M.orientation
  punctures := M.marked
  exists_mem_connectedComponentIn := h

/-- The marked surface of the punctured surface of `M` is `M`. -/
theorem markedSurfaceOfPunctured_puncturedSurfaceOfMarked (M : Canon.MarkedSurface)
    (h : ∀ x ∈ M.boundary, ∃ p ∈ M.marked, p ∈ connectedComponentIn M.boundary x) :
    markedSurfaceOfPunctured (puncturedSurfaceOfMarked M h) = M :=
  rfl

/-- The punctured surface of the marked surface of `P` is `P`. -/
theorem puncturedSurfaceOfMarked_markedSurfaceOfPunctured {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]
    (P : Manifold.PuncturedSurface (𝓡∂ 2) S) :
    puncturedSurfaceOfMarked (markedSurfaceOfPunctured P) (exists_mem_marked P) = P :=
  rfl

/-- **Marked and punctured surfaces.**  A marked surface is that of a punctured surface exactly
when every component of its boundary contains a marked point. -/
theorem exists_markedSurfaceOfPunctured_eq_iff (M : Canon.MarkedSurface) :
    (∃ P : Manifold.PuncturedSurface (𝓡∂ 2) M.carrier, markedSurfaceOfPunctured P = M) ↔
      ∀ x ∈ M.boundary, ∃ p ∈ M.marked, p ∈ connectedComponentIn M.boundary x := by
  refine ⟨?_, fun h => ⟨puncturedSurfaceOfMarked M h, rfl⟩⟩
  rintro ⟨P, hP⟩
  exact hP ▸ exists_mem_marked P

/-- The punctured bordered surfaces of the other part of the library are the punctured surfaces with at least
one puncture. -/
theorem isPuncturedBordered_iff (M : Canon.MarkedSurface) :
    M.IsPuncturedBordered ↔ ∃ P : Manifold.PuncturedSurface (𝓡∂ 2) M.carrier,
      P.punctures.Nonempty ∧ markedSurfaceOfPunctured P = M := by
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨puncturedSurfaceOfMarked M h, hne, rfl⟩
  · rintro ⟨P, hne, hP⟩
    rw [← hP]
    exact ⟨hne, exists_mem_marked P⟩

end Published3.Links

end
