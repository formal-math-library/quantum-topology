/-
Relative framed links in the complement of a closed set.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Reparam
import Canon.Lemmas.Skein.RelKauffman.Flagpole
import Canon.Lemmas.Skein.Relative.IsoDiff

/-!
# Relative framed links that miss a closed set

A relative framed link of a region `N` which does not meet a closed set `A` is a relative framed
link of the region `N \ A`, with the same framed points: off `A` the two regions have the same
boundary, so that the rectangles of the link are transverse to the boundary of both.

## Main results

* `Skein.IsRelLink.diff`, `Skein.IsDirectedRelLink.diff`: links in the complement of a closed set.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N A : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {L : Set W}

/-- A relative framed link of a region `N` that does not meet a closed set `A` is a relative framed
link of the region `N \ A`, with the same framed points. -/
theorem IsRelLink.diff (h : IsRelLink I N ξ L) (hA : IsClosed A) (hLA : Disjoint L A) :
    IsRelLink I (N \ A) ξ L := by
  obtain ⟨n, m, b, a, ⟨⟨δ, hδ, h⟩, ht⟩, rfl⟩ := h
  have h' := (isRelLinkParam_diff_iff hA).2 ⟨h, hLA⟩
  refine ⟨n, m, b, a, ⟨⟨δ, hδ, h'⟩, ht.of_inter_subset_of_ends h h' hA.isOpen_compl ?_
    (fun j q hq _ => Set.disjoint_left.1 hLA (Or.inr ?_)) inter_subset_left⟩, rfl⟩
  · rw [Set.sdiff_eq, inter_assoc, inter_self]
  · exact ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩

/-- If the link of `N` respects the directions of the framed points, then so does the link of
`N \ A`. -/
theorem IsDirectedRelLink.diff (h : IsDirectedRelLink I N ξ L) (hA : IsClosed A)
    (hLA : Disjoint L A) : IsDirectedRelLink I (N \ A) ξ L :=
  ⟨h.1.diff hA hLA, Directed.IsRelLink.diff h.2 hA hLA⟩

end Skein
