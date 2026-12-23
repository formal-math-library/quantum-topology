/-
A resolution of a crossing and the removal of a loop commute.
-/
import Canon.Lemmas.MarkedSurface.DiskBoundary
import Canon.Lemmas.MarkedSurface.PlanarLocal
import Canon.Lemmas.MarkedSurface.StateSum.ResolutionUnion
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts

/-!
# A resolution and a loop removal commute

Let `K` be a curve diagram with a crossing `p` and with a loop that bounds a disc `B` which
misses the rest `K'` of the diagram.  The crossing does not lie on the loop, because a circle is
not a cross, so it lies on `K'` and outside the disc.  Hence the crossing is resolved in a chart
whose domain does not meet the disc; in this chart the same smoothings resolve `K'`, and the
loop is removed from the two resolutions of `K` with the same disc.

## Main statements

* `MarkedSurface.IsDisk.notMem_of_planarAt_cross`: a point at which the union of a closed set
  and of the boundary circle of a disc that misses it is a cross does not lie in the disc.
* `MarkedSurface.IsResolution.exists_commute_isLoopRemoval`: a resolution and a loop removal
  commute, after the resolution is replaced by one in a chart off the disc.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

open Set

/-- A point at which the union of a closed set `K'` and of the boundary circle `C` of a disc `B`
that misses `K'` is two crossing lines in a planar chart does not lie in the disc: near a point
of the circle the union is the circle, and a circle is not a cross. -/
theorem IsDisk.notMem_of_planarAt_cross {B C K' : Set S} (hD : IsDisk B C)
    (hK' : IsClosed K') (hBK' : B ∩ K' = ∅) {p : S} (hp : PlanarAt (K' ∪ C) p cross) :
    p ∉ B := by
  intro hpB
  have hpK' : p ∉ K' := fun hpK' => (eq_empty_iff_forall_notMem.1 hBK') p ⟨hpB, hpK'⟩
  refine hD.not_planarAt_cross p (hp.of_inter_eq hK'.isOpen_compl hpK' ?_)
  ext x
  constructor
  · rintro ⟨hx | hx, hxU⟩
    · exact absurd hx hxU
    · exact ⟨hx, hxU⟩
  · rintro ⟨hx, hxU⟩
    exact ⟨Or.inr hx, hxU⟩

/-- **A resolution and a loop removal commute**, after the resolution is replaced by one in a
chart off the disc of the loop: if `K₁`, `K₂` resolve the curve diagram `K` at `p` and `K` is
`K'` together with a loop that bounds a disc, then some `L₁`, `L₂` resolve `K` at `p`, some
`K₁'`, `K₂'` resolve `K'` at `p`, and the loop is removed from `L₁` and from `L₂`, with the same
disc, leaving `K₁'` and `K₂'`. -/
theorem IsResolution.exists_commute_isLoopRemoval [T2Space S]
    {K K₁ K₂ K' P : Set S} {p : S} (hK : IsCurveDiagram M K) (hK' : IsCurveDiagram M K')
    (h : IsResolution M K p K₁ K₂) (h' : IsLoopRemoval M K K' P) :
    ∃ L₁ L₂ K₁' K₂' : Set S, IsResolution M K p L₁ L₂ ∧ IsResolution M K' p K₁' K₂' ∧
      IsLoopRemoval M L₁ K₁' P ∧ IsLoopRemoval M L₂ K₂' P ∧
      IsCurveDiagram M L₁ ∧ IsCurveDiagram M L₂ ∧ IsCurveDiagram M K₁' ∧
      IsCurveDiagram M K₂' := by
  obtain ⟨B, C, hD, rfl, hBK', hBM, hPC⟩ := h'
  have hCB : C ⊆ B := by
    obtain ⟨f, -, rfl, rfl⟩ := hD
    exact image_subset_range _ _
  have hBK : ∀ x ∈ B, x ∉ K' := fun x hxB hxK => (eq_empty_iff_forall_notMem.1 hBK') x ⟨hxB, hxK⟩
  -- the crossing is not in the disc
  have hpB : p ∉ B := by
    obtain ⟨e, hpe, hp0, -, -, hKe, -⟩ := h
    exact hD.notMem_of_planarAt_cross hK'.isCompact.isClosed hBK' ⟨e, hpe, hp0, hKe⟩
  -- so it is resolved in a chart off the disc
  obtain ⟨g, N₁, N₂, hgB, hpg, hg0, hsq, hgM, hgK, hgN₁, hgN₂, hN₁, hN₂⟩ :=
    h.exists_disjoint hD.isClosed_disc hpB
  have hres : IsResolution M (K' ∪ C) p N₁ N₂ :=
    ⟨g, hpg, hg0, hsq, hgM, hgK, hgN₁, hgN₂, hN₁, hN₂⟩
  have hBg : ∀ x ∈ B, x ∉ g.source := fun x hxB hxg => disjoint_left.1 hgB hxg hxB
  -- a set that agrees with the diagram outside the chart, without the loop
  have key : ∀ N : Set S, N \ g.source = (K' ∪ C) \ g.source →
      (N \ C) ∩ g.source = N ∩ g.source ∧ (N \ C) \ g.source = K' \ g.source ∧
        N = N \ C ∪ C ∧ B ∩ (N \ C) = ∅ := by
    intro N hN
    have hmem : ∀ x, x ∉ g.source → (x ∈ N ↔ x ∈ K' ∪ C) := by
      intro x hx
      have h1 : x ∈ N \ g.source ↔ x ∈ (K' ∪ C) \ g.source := by rw [hN]
      exact ⟨fun hxN => (h1.1 ⟨hxN, hx⟩).1, fun hxK => (h1.2 ⟨hxK, hx⟩).1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, fun hxC => hBg x (hCB hxC) hx.2⟩, hx.2⟩⟩
    · ext x
      constructor
      · rintro ⟨⟨hxN, hxC⟩, hxg⟩
        exact ⟨((hmem x hxg).1 hxN).resolve_right hxC, hxg⟩
      · rintro ⟨hxK, hxg⟩
        exact ⟨⟨(hmem x hxg).2 (Or.inl hxK), fun hxC => hBK x (hCB hxC) hxK⟩, hxg⟩
    · ext x
      constructor
      · intro hxN
        by_cases hxC : x ∈ C
        · exact Or.inr hxC
        · exact Or.inl ⟨hxN, hxC⟩
      · rintro (hx | hx)
        · exact hx.1
        · exact (hmem x (hBg x (hCB hx))).2 (Or.inr hx)
    · rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hxB, hxN, hxC⟩
      rcases (hmem x (hBg x hxB)).1 hxN with hx | hx
      · exact hBK x hxB hx
      · exact hxC hx
  obtain ⟨a₁, b₁, c₁, d₁⟩ := key N₁ hN₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := key N₂ hN₂
  have hK'g : K' ∩ g.source = (K' ∪ C) ∩ g.source := by
    ext x
    exact ⟨fun hx => ⟨Or.inl hx.1, hx.2⟩,
      fun hx => ⟨hx.1.resolve_right fun hxC => hBg x (hCB hxC) hx.2, hx.2⟩⟩
  have hres' : IsResolution M K' p (N₁ \ C) (N₂ \ C) :=
    ⟨g, hpg, hg0, hsq, hgM, by rw [hK'g]; exact hgK, by rw [a₁]; exact hgN₁,
      by rw [a₂]; exact hgN₂, b₁, b₂⟩
  exact ⟨N₁, N₂, N₁ \ C, N₂ \ C, hres, hres', ⟨B, C, hD, c₁, d₁, hBM, hPC⟩,
    ⟨B, C, hD, c₂, d₂, hBM, hPC⟩, hres.isCurveDiagram_left hK, hres.isCurveDiagram_right hK,
    hres'.isCurveDiagram_left hK', hres'.isCurveDiagram_right hK'⟩

end MarkedSurface
