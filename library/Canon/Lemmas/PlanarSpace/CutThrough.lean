/-
Crosscuts of a Jordan curve in a planar space through a given region.
-/
import Canon.Lemmas.PlanarSpace.PlanarCells

/-!
# Crosscuts through a region

Let `J` be a Jordan curve in a planar space and let `V` be a region inside `J`.  Then some crosscut
of `J` passes through `V` (`Jordan.IsPlanar.exists_crosscut_through`).

Moreover, if the inside of a Jordan curve `C` does not lie inside `J`, then at least two points of
`C` do not lie inside `J` (`Jordan.IsPlanar.nontrivial_sdiff_insideFrom`), and so the part of `C`
inside `J` consists of crosscuts of `J`.
-/

open Set Metric Topology

namespace Jordan

variable {Z : Type*} [MetricSpace Z] [ConnectedSpace Z] [LocallyPathConnectedSpace Z]
  [LocallyCompactSpace Z] [Nontrivial Z] {o : Z} {J C V : Set Z}

/-- **Crosscuts through a region.** Some crosscut of a Jordan curve passes through a given connected
open set inside the curve. -/
theorem IsPlanar.exists_crosscut_through (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J)
    (hV : IsOpen V) (hVc : IsConnected V) (hVJ : V ⊆ insideFrom o J) :
    ∃ p ∈ J, ∃ q ∈ J, ∃ L, IsArc L p q ∧ L ⊆ insideFrom o J ∪ {p, q} ∧ (L ∩ V).Nonempty := by
  have hJc : IsClosed J := (isCompact_of_isJordanCurve hJ).isClosed
  have hUJ := disjoint_left.1 (disjoint_insideFrom o J)
  obtain ⟨x₀, hx₀⟩ := hVc.nonempty
  obtain ⟨p, hp, q, hq, hpq⟩ := hJ.nontrivial_sdiff_singleton o
  obtain ⟨L₀, hL₀, hL₀U⟩ := hZ.exists_isArc_crosscut hJ ho hp.1 hq.1 hpq
  refine ⟨p, hp.1, q, hq.1, ?_⟩
  by_cases hLV : (L₀ ∩ V).Nonempty
  · exact ⟨L₀, hL₀, hL₀U, hLV⟩
  have hLV' : ∀ z ∈ L₀, z ∉ V := fun z hz hz' => hLV ⟨z, hz, hz'⟩
  -- an arc from the region to the first end
  obtain ⟨m, hm, hmp, hmq⟩ := hL₀.exists_mem_ne
  obtain ⟨A₁, A₂, hA₁, hA₂, hun, hint⟩ := hL₀.exists_isArc_isArc hm hmp hmq
  have hmU : m ∈ insideFrom o J := (hL₀U hm).resolve_right (by
    rintro (h | h)
    exacts [hmp h, hmq h])
  have hqA₁ : q ∉ A₁ := fun h => hmq (hint.subset ⟨h, hA₂.right_mem⟩).symm
  obtain ⟨B, hBU, hB⟩ := exists_isArc_subset
    (isOpen_insideFrom (o := o) hJc) (hZ.isConnected_insideFrom hJ ho).isPreconnected (hVJ hx₀) hmU
    fun h => hLV' m hm (h ▸ hx₀)
  obtain ⟨α, hαsub, hα⟩ := hB.exists_subset_union hA₁.symm fun h => hUJ (hVJ hx₀) (h ▸ hp.1)
  have hαU : α ⊆ insideFrom o J ∪ {p} := by
    intro z hz
    rcases hαsub hz with h | h
    · exact Or.inl (hBU h)
    · rcases hL₀U (hun.subset (Or.inl h)) with h' | h' | h'
      exacts [Or.inl h', Or.inr h', absurd (h' ▸ h) hqA₁]
  have hαJ : J ∩ α = {p} := by
    refine Subset.antisymm (fun z hz => (hαU hz.2).resolve_left fun h => hUJ h hz.1) ?_
    exact singleton_subset_iff.2 ⟨hp.1, hα.right_mem⟩
  have hqα : q ∉ α := fun h => hpq (hαJ.subset ⟨hq.1, h⟩).symm
  -- a point of the crosscut that is joined to the second end off this arc
  obtain ⟨a, ha, ha'⟩ := hL₀.symm.exists_first_mem hα.isClosed ⟨p, hL₀.left_mem, hα.right_mem⟩
  obtain ⟨D, hDL, hD, hDα⟩ := ha'.resolve_left fun h => hqα (h ▸ ha.2)
  obtain ⟨n, hn, hnq, hna⟩ := hD.exists_mem_ne
  obtain ⟨D₁, D₂, hD₁, hD₂, hDun, hDint⟩ := hD.exists_isArc_isArc hn hnq hna
  have hnα : n ∉ α := fun h => hna (hDα.subset ⟨hn, h⟩)
  have hD₁α : ∀ z ∈ D₁, z ∉ α := fun z hz hzα => by
    have h1 : z = a := hDα.subset ⟨hDun.subset (Or.inl hz), hzα⟩
    exact hna (hDint.subset ⟨hz, h1 ▸ hD₂.right_mem⟩ ▸ h1)
  have hnU : n ∈ insideFrom o J := (hL₀U (hDL hn)).resolve_right (by
    rintro (h | h)
    exacts [hnα (h ▸ hα.right_mem), hnq h])
  -- a point of the region off the arc, joined to that point off the arc
  obtain ⟨z, hzα, hzV⟩ : (αᶜ ∩ V).Nonempty := by
    rw [inter_comm]
    exact (hZ.dense_compl (Or.inr ⟨_, _, hα⟩)).inter_open_nonempty V hV hVc.nonempty
  have hzn : z ≠ n := fun h => hLV' n (hDL hn) (h ▸ hzV)
  have hW : n ∈ connectedComponentIn (J ∪ α)ᶜ z := by
    refine hZ.mem_connectedComponentIn_union (isCompact_of_isJordanCurve hJ) hα.isCompact
      (Or.inl ⟨p, hαJ⟩) ?_ ?_
    · exact (hZ.isConnected_insideFrom hJ ho).isPreconnected.subset_connectedComponentIn (hVJ hzV)
        (fun w hw => hUJ hw) hnU
    · exact (hZ.isPreconnected_compl (Or.inr ⟨_, _, hα⟩)).subset_connectedComponentIn hzα Subset.rfl
        hnα
  have hzW : z ∈ (J ∪ α)ᶜ := fun h => h.elim (hUJ (hVJ hzV)) hzα
  have hWsub := connectedComponentIn_subset (J ∪ α)ᶜ z
  obtain ⟨N, hNW, hN⟩ := exists_isArc_subset
    (hJc.union hα.isClosed).isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hzW) hW hzn
  have hNU : N ⊆ insideFrom o J := hNW.trans (subset_insideFrom isPreconnected_connectedComponentIn
    (disjoint_left.2 fun w hw hw' => hWsub hw (Or.inl hw')) (mem_connectedComponentIn hzW)
    (hVJ hzV))
  -- from there to the arc, in the region
  obtain ⟨M, hMV, hM⟩ := exists_isArc_subset hV hVc.isPreconnected hzV hx₀
    fun h => hzα (h ▸ hα.left_mem)
  obtain ⟨b, hb, hb'⟩ := hM.exists_first_mem hα.isClosed ⟨x₀, hM.right_mem, hα.left_mem⟩
  obtain ⟨M', hM'M, hM', hM'α⟩ := hb'.resolve_left fun h => hzα (h ▸ hb.2)
  have hbV : b ∈ V := hMV hb.1
  -- the crosscut
  obtain ⟨S, hSsub, hS⟩ := hM'.symm.exists_subset_union hN fun h => hnα (h ▸ hb.2)
  obtain ⟨T, hTsub, hT⟩ := hS.exists_subset_union hD₁.symm fun h => hqα (h ▸ hb.2)
  obtain ⟨α', hα'α, hα'⟩ := hα.exists_subarc hα.right_mem hb.2 fun h => hUJ (hVJ hbV) (h ▸ hp.1)
  have hTα : ∀ w ∈ T, w ∈ α → w = b := by
    intro w hw hwα
    rcases hTsub hw with h | h
    · rcases hSsub h with h' | h'
      · exact hM'α.subset ⟨h', hwα⟩
      · exact absurd (Or.inr hwα) (hWsub (hNW h'))
    · exact absurd hwα (hD₁α w h)
  refine ⟨α' ∪ T, hα'.union hT ?_, ?_, b, Or.inr hT.left_mem, hbV⟩
  · refine Subset.antisymm (fun w hw => hTα w hw.2 (hα'α hw.1)) ?_
    exact singleton_subset_iff.2 ⟨hα'.right_mem, hT.left_mem⟩
  · rintro w (hw | hw)
    · exact (hαU (hα'α hw)).imp_right Or.inl
    · rcases hTsub hw with h | h
      · rcases hSsub h with h' | h'
        exacts [Or.inl (hVJ (hMV (hM'M h'))), Or.inl (hNU h')]
      · exact hL₀U (hDL (hDun.subset (Or.inl h)))

omit [LocallyCompactSpace Z] in
/-- If a point inside the Jordan curve `C` does not lie inside `J`, then at least two points of `C`
do not lie inside `J`. -/
theorem IsPlanar.nontrivial_sdiff_insideFrom (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J)
    (hC : IsJordanCurve C) (hoC : o ∉ C) {x : Z} (hxC : x ∈ insideFrom o C)
    (hxJ : x ∉ insideFrom o J) : (C \ insideFrom o J).Nontrivial := by
  by_contra hcon
  rw [not_nontrivial_iff] at hcon
  obtain ⟨c, hcC, hc⟩ : ∃ c ∈ C, C \ insideFrom o J ⊆ {c} := by
    rcases (C \ insideFrom o J).eq_empty_or_nonempty with h | ⟨c, hc⟩
    · obtain ⟨c, hc, -⟩ := hC.nontrivial_sdiff_singleton o
      exact ⟨c, hc.1, h ▸ empty_subset _⟩
    · exact ⟨c, hc.1, fun z hz => hcon hz hc⟩
  have hJc : IsClosed J := (isCompact_of_isJordanCurve hJ).isClosed
  have hout : IsOpen (outsideFrom o J) := isOpen_outsideFrom hJc
  have hpre : IsPreconnected (outsideFrom o J \ {c}) := by
    by_cases h : c ∈ outsideFrom o J
    · exact hZ.isPreconnected_sdiff hout isPreconnected_connectedComponentIn (Or.inl ⟨c, rfl⟩)
        (singleton_subset_iff.2 h)
    · rw [sdiff_singleton_eq_self h]
      exact isPreconnected_connectedComponentIn
  -- the closed outside without the point is connected
  have hcl : (insideFrom o J)ᶜ ⊆ closure (outsideFrom o J \ {c}) := by
    have h1 : outsideFrom o J ⊆ closure (outsideFrom o J \ {c}) :=
      (dense_compl_singleton c).open_subset_closure_inter hout
    have h2 : (insideFrom o J)ᶜ ⊆ closure (outsideFrom o J) := by
      intro z hz
      rw [insideFrom, compl_compl] at hz
      rcases hz with h | h
      · rw [← hZ.frontier_outsideFrom hJ ho] at h
        exact frontier_subset_closure h
      · exact subset_closure h
    exact h2.trans (closure_minimal h1 isClosed_closure)
  have hpre' : IsPreconnected ((insideFrom o J)ᶜ \ {c}) := by
    refine hpre.subset_closure (sdiff_subset_sdiff_left ?_) (sdiff_subset.trans hcl)
    exact disjoint_right.1 (disjoint_insideFrom_outsideFrom o J)
  have hsub := hpre'.subset_connectedComponentIn (F := Cᶜ)
    ⟨notMem_insideFrom ho, fun h => hoC (h ▸ hcC)⟩ fun z hz hzC => hz.2 (hc ⟨hzC, hz.1⟩)
  exact hxC (Or.inr (hsub ⟨hxJ, fun h => hxC (Or.inl (h ▸ hcC))⟩))

end Jordan
