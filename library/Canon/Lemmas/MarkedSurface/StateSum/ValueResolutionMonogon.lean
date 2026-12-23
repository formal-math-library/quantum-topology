/-
A monogon survives a resolution carried out away from its disc.
-/
import Canon.Lemmas.MarkedSurface.StateSum.Value
import Canon.Lemmas.MarkedSurface.StateSum.ResolutionUnion
import Canon.Lemmas.MarkedSurface.DiskBoundary
import Canon.Lemmas.MarkedSurface.ResolutionCharts

/-!
# A resolution and a monogon

Let `K` be a curve diagram with an embedded monogon and with a crossing `p`.  The crossing does
not lie in the disc of the monogon: the part of `K` in that disc is the boundary circle, which
has no crossing, and the marked point.  Hence `K` can be resolved at `p` in a chart whose domain
misses the disc, and both resolutions made in such a chart still have the monogon.

* `MarkedSurface.HasMonogon.of_diff_eq`: a closed set that agrees with a diagram with a monogon
  outside an open set whose closure misses the disc of the monogon has that monogon.
* `MarkedSurface.IsResolution.exists_hasMonogon`: a diagram with a monogon and a crossing has a
  resolution at that crossing both members of which are curve diagrams with a monogon.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A closed set `N` that agrees with `K = K' ∪ C` outside an open set `G`, where `G` lies in a
closed set `T` that misses the disc `B` of a monogon of `K` with circle `C`, has the same
monogon: the rest of `N` is what is left of `K'` outside `G` together with the part of `N` in
`T`. -/
theorem HasMonogon.of_diff_eq {K K' N B C G T : Set S} {m : S} (hD : IsDisk B C)
    (hK' : IsClosed K') (hK : K = K' ∪ C) (hBK' : B ∩ K' ⊆ {m}) (hBM : B ∩ M = {m}) (hm : m ∈ C)
    (hCB : C ⊆ B) (hN : IsClosed N) (hG : IsOpen G) (hGT : G ⊆ T) (hT : IsClosed T)
    (hTB : Disjoint T B) (hNK : N \ G = K \ G) : HasMonogon M N := by
  have hCG : ∀ x ∈ C, x ∉ G := fun x hx hxG => hTB.le_bot ⟨hGT hxG, hCB hx⟩
  refine ⟨B, C, K' \ G ∪ N ∩ T, m, hD, (hK'.sdiff hG).union (hN.inter hT), ?_, ?_, hBM, hm⟩
  · ext x
    constructor
    · intro hx
      by_cases hxG : x ∈ G
      · exact Or.inl (Or.inr ⟨hx, hGT hxG⟩)
      · have hxK : x ∈ K \ G := hNK ▸ (⟨hx, hxG⟩ : x ∈ N \ G)
        rcases (hK ▸ hxK.1 : x ∈ K' ∪ C) with h | h
        · exact Or.inl (Or.inl ⟨h, hxG⟩)
        · exact Or.inr h
    · rintro ((⟨hx, hxG⟩ | ⟨hx, -⟩) | hx)
      · exact ((hNK ▸ (⟨hK ▸ Or.inl hx, hxG⟩ : x ∈ K \ G) : x ∈ N \ G)).1
      · exact hx
      · exact ((hNK ▸ (⟨hK ▸ Or.inr hx, hCG x hx⟩ : x ∈ K \ G) : x ∈ N \ G)).1
  · rintro x ⟨hxB, ⟨hx, -⟩ | ⟨-, hxT⟩⟩
    · exact hBK' ⟨hxB, hx⟩
    · exact (hTB.le_bot ⟨hxT, hxB⟩).elim

/-- **A resolution and a monogon commute.**  A curve diagram with a monogon and a crossing has a
resolution at that crossing both members of which are curve diagrams with a monogon: the
crossing does not lie in the disc of the monogon, and the resolution is made in a chart whose
domain lies in a closed set that misses the disc. -/
theorem IsResolution.exists_hasMonogon [T2Space S] {K K₁ K₂ : Set S} {p : S}
    (hK : IsCurveDiagram M K) (h : IsResolution M K p K₁ K₂) (h' : HasMonogon M K) :
    ∃ L₁ L₂ : Set S, IsResolution M K p L₁ L₂ ∧ IsCurveDiagram M L₁ ∧ IsCurveDiagram M L₂ ∧
      HasMonogon M L₁ ∧ HasMonogon M L₂ := by
  obtain ⟨B, C, K', m, hD, hK', hKeq, hBK', hBM, hmC⟩ := h'
  -- the disc is compact, and its boundary circle lies in it
  have hBc : IsCompact B := by
    obtain ⟨f, hf, rfl, -⟩ := hD
    exact isCompact_range hf.continuous
  have hCB : C ⊆ B := by
    obtain ⟨f, -, rfl, rfl⟩ := hD
    exact image_subset_range _ _
  -- the crossing is not marked, and it is a crossing of `K`
  have hcr : IsCrossing M K p := by
    obtain ⟨e, hp, hp0, -, hMe, hKe, -⟩ := h
    have hpM : p ∉ M := fun hpM => by
      have := hMe p ⟨hp, hpM⟩
      rw [hp0] at this
      norm_num at this
    have hpK : p ∈ K := by
      have h0 : (0 : ℂ) ∈ e '' (K ∩ e.source) := by
        rw [hKe]
        exact ⟨Or.inl rfl, hp0 ▸ e.map_source hp⟩
      obtain ⟨x, ⟨hxK, hxs⟩, hx0⟩ := h0
      rwa [e.injOn hp hxs (hp0.trans hx0.symm)]
    exact ⟨hpK, hpM, e, hp, hp0, hKe⟩
  -- hence it does not lie in the disc
  have hpB : p ∉ B := fun hpB => by
    have hpK' : p ∉ K' := fun hpK' => by
      have hpm : p = m := hBK' ⟨hpB, hpK'⟩
      have hmM : m ∈ M := (hBM ▸ (rfl : m ∈ ({m} : Set S)) : m ∈ B ∩ M).2
      exact hcr.2.1 (hpm ▸ hmM)
    refine hD.not_isCrossing_of_inter_eq hK'.isOpen_compl hpK' ?_ M hcr
    rw [hKeq, union_inter_distrib_right, inter_compl_self, empty_union]
  -- a closed set around the disc that misses a neighbourhood of the crossing
  obtain ⟨U, V, hU, hV, hBU, hpV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hBc (isCompact_singleton (x := p))
      (disjoint_singleton_right.2 hpB)
  have hpV' : p ∈ V := hpV rfl
  obtain ⟨g, N₁, N₂, hgV, hpg, hg0, hgD, hgM, hgK, hg₁, hg₂, ho₁, ho₂⟩ :=
    h.exists_disjoint hV.isClosed_compl (fun hp => hp hpV')
  have hres : IsResolution M K p N₁ N₂ := ⟨g, hpg, hg0, hgD, hgM, hgK, hg₁, hg₂, ho₁, ho₂⟩
  have hN₁ : IsCurveDiagram M N₁ := hres.isCurveDiagram_left hK
  have hN₂ : IsCurveDiagram M N₂ := hres.isCurveDiagram_right hK
  have hgU : g.source ⊆ Uᶜ := fun x hx hxU =>
    hgV.le_bot ⟨hx, fun hxV => hUV.le_bot ⟨hxU, hxV⟩⟩
  have hTB : Disjoint Uᶜ B := disjoint_left.2 fun x hx hxB => hx (hBU hxB)
  exact ⟨N₁, N₂, hres, hN₁, hN₂,
    HasMonogon.of_diff_eq hD hK' hKeq hBK' hBM hmC hCB hN₁.isCompact.isClosed g.open_source hgU
      hU.isClosed_compl hTB ho₁,
    HasMonogon.of_diff_eq hD hK' hKeq hBK' hBM hmC hCB hN₂.isCompact.isClosed g.open_source hgU
      hU.isClosed_compl hTB ho₂⟩

end MarkedSurface
