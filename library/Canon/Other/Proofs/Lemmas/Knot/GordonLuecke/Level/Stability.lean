import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.Transfer
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.SegmentFlow

/-!
# Trivial arcs persist along segments of pairs

If the component of one end of a trivial arc in the fibres outside the tube over a segment of
pairs is free of tangencies, a flow carries the arc to a trivial one over the other end of the
segment, with an end in the same component. Near a regular pair all components are free, so on a
connected set of regular pairs either all pairs have a trivial arc on a given level or none has.

## Main results

* `Canon.GordonLuecke.LevelWindow.IsKnotArcEnds.exists_along_segment`
* `Canon.GordonLuecke.LevelWindow.IsDualArcEnds.exists_along_segment`
* `Canon.GordonLuecke.LevelWindow.hasKnotArc_iff_of_isPreconnected`
* `Canon.GordonLuecke.LevelWindow.hasDualArc_iff_of_isPreconnected`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

/-- A component of a compact set that misses a closed set is in a closed part, open there, that
misses it. -/
private theorem exists_isClosed_piece {X : Type*} [TopologicalSpace X] [T2Space X] {F Z : Set X}
    (hF : IsCompact F) (hZ : IsClosed Z) {x : X} (hx : x ∈ F)
    (h : Disjoint (connectedComponentIn F x) Z) :
    ∃ K ⊆ F, IsClosed K ∧ Disjoint K Z ∧ (∀ y ∈ K, ∀ᶠ z in 𝓝 y, z ∈ F → z ∈ K) ∧
      connectedComponentIn F x ⊆ K := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  rw [connectedComponentIn_eq_image hx] at h ⊢
  have hZ' : IsClosed (Subtype.val ⁻¹' Z : Set F) := hZ.preimage continuous_subtype_val
  have hdisj : (Subtype.val ⁻¹' Z : Set F) ∩
      ⋂ s : { s : Set F // IsClopen s ∧ ⟨x, hx⟩ ∈ s }, s.1 = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen, eq_empty_iff_forall_notMem]
    exact fun u hu => disjoint_left.1 h (mem_image_of_mem _ hu.2) hu.1
  obtain ⟨J, hJ⟩ := hZ'.isCompact.elim_finite_subfamily_closed _ (fun s => s.2.1.1) hdisj
  set K := ⋂ s ∈ J, s.1
  have hK : IsClopen K := isClopen_biInter_finset fun s _ => s.2.1
  have hxK : (⟨x, hx⟩ : F) ∈ K := mem_iInter₂.2 fun s _ => s.2.2
  refine ⟨Subtype.val '' K, Subtype.coe_image_subset _ _,
    (hK.1.isCompact.image continuous_subtype_val).isClosed, ?_, ?_,
    image_mono (hK.connectedComponent_subset hxK)⟩
  · rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ huZ
    exact (eq_empty_iff_forall_notMem.1 hJ u) ⟨huZ, hu⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨O, hO, hOK⟩ := isOpen_induced_iff.1 hK.2
    filter_upwards [hO.mem_nhds (hOK.symm.subset hu)] with z hz hzF
    exact ⟨⟨z, hzF⟩, hOK.subset hz, rfl⟩

namespace SurgeryPair

variable {S : SurgeryPair}

private theorem isCompact_fibres {P : Set (ℝ × ℝ)} (hP : IsClosed P) :
    IsCompact (S.outside ∩ S.heights ⁻¹' P) :=
  S.isCompact_outside.of_isClosed_subset
    ((S.contMDiffOn_heights.continuousOn.mono fun _ h => S.notMem_core_of_mem_outside h)
      |>.preimage_isClosed_of_isClosed S.isCompact_outside.isClosed hP) inter_subset_left

/-- Near a regular pair there are no tangencies outside the tube. -/
private theorem exists_regular_ball {p : ℝ × ℝ} (hp : S.IsRegularPair p) {U : Set (ℝ × ℝ)}
    (hU : U ∈ 𝓝 p) :
    ∃ δ > 0, ball p δ ⊆ U ∧ Disjoint (S.outside ∩ S.heights ⁻¹' ball p δ) S.tangencies := by
  have hcl : IsClosed (S.heights ''
      (S.outside \ {x | x ∉ coreCircle S.tube ∧ x ∉ S.tangencies})) :=
    ((S.isCompact_outside.diff isOpen_compl_tangencies).image_of_continuousOn
      (S.contMDiffOn_heights.continuousOn.mono
        fun x hx => S.notMem_core_of_mem_outside hx.1)).isClosed
  have hpn : p ∉ S.heights '' (S.outside \ {x | x ∉ coreCircle S.tube ∧ x ∉ S.tangencies}) :=
    fun ⟨x, ⟨hxo, hxR⟩, hx⟩ => hxR ⟨S.notMem_core_of_mem_outside hxo,
      fun h => h.2 (hp x (S.notMem_core_of_mem_outside hxo) hx)⟩
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem hU (hcl.isOpen_compl.mem_nhds hpn))
  exact ⟨δ, hδ, fun r hr => (hsub hr).1, disjoint_left.2 fun x hx ht =>
    (hsub hx.2).2 ⟨x, ⟨hx.1, fun h => h.2 ht⟩, rfl⟩⟩

end SurgeryPair

namespace LevelWindow

variable {S : SurgeryPair} {W : LevelWindow S}

/-- An arc trivial on the level of the knot moves along a segment of pairs to one with an end in
the same component of the fibres over the segment, if that component has no tangency. -/
theorem IsDualArcEnds.exists_along_segment {q q' : ℝ × ℝ} {x x' : SphereThree}
    (h : W.IsDualArcEnds q x x') (hsub : segment ℝ q q' ⊆ W.pairs)
    (hreg : Disjoint (connectedComponentIn (S.outside ∩ S.heights ⁻¹' segment ℝ q q') x)
      S.tangencies) :
    ∃ y y', W.IsDualArcEnds q' y y' ∧
      y ∈ connectedComponentIn (S.outside ∩ S.heights ⁻¹' segment ℝ q q') x := by
  obtain ⟨ha, hb, D, hD, rfl, rfl⟩ := h
  set F := S.outside ∩ S.heights ⁻¹' segment ℝ q q'
  have hside : ∀ w ∈ closedBall (0 : ℂ) 1, (D w).1 3 = q.1 := fun w hw => by
    have := hD.side_eq_zero w hw
    rwa [IsLevelInterval.level_side, sub_eq_zero] at this
  have hup : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → D w ∈ S.outside ∧ S.heights (D w) = q := by
    intro w hn hi
    obtain ⟨-, hs⟩ := hD.upper w hn hi
    have hw : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hn.le
    simp only [mem_ofPred_eq, IsLevelInterval.level_side] at hs
    refine ⟨fun hb' => ?_, Prod.ext (hside w hw) (sub_eq_zero.1 hs)⟩
    exact ((hD.mem_tube_iff w hw).1
      (image_mono (prod_mono subset_rfl ball_subset_closedBall) hb')).2.not_gt hi
  have hfib := mapsTo_upperHalf_component
    (hD.continuousOn.mono fun u hu => mem_closedBall_zero_iff.2 hu.1.le) hup
  have h1 : D 1 ∈ S.outside ∩ S.heights ⁻¹' {q} :=
    connectedComponentIn_subset _ _ (hfib (show (1 : ℂ) ∈ _ by simp))
  have hqF : S.outside ∩ S.heights ⁻¹' {q} ⊆ F :=
    inter_subset_inter_right _ (preimage_mono (singleton_subset_iff.2 (left_mem_segment ℝ q q')))
  have hF : IsCompact F := SurgeryPair.isCompact_fibres
    (segment_eq_image' ℝ q q' ▸ (isCompact_Icc.image (by fun_prop)).isClosed)
  obtain ⟨K, hKF, hK, hKt, hKo, hcK⟩ := exists_isClosed_piece hF
    (SurgeryPair.isOpen_compl_tangencies (S := S)).isClosed_compl (hqF h1)
    (disjoint_left.2 fun z hz hzt => hzt
      ⟨S.notMem_core_of_mem_outside (connectedComponentIn_subset F _ hz).1,
        disjoint_left.1 hreg hz⟩)
  obtain ⟨φ, hφc, hφi, hφC, hφg, hφK⟩ := SurgeryPair.exists_map_along_segment W.knot_interval
    W.dual_interval hsub hK hKF
    (hKt.mono_right (subset_compl_iff_disjoint_left.2 (disjoint_left.2 fun _ h hz => h.2 hz))) hKo
  have hφup : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ w.im →
      S.heights (φ (D w)) = q' ∧ φ (D w) ∈ connectedComponentIn F (D w) := fun w hn hi =>
    hφK _ (hcK (connectedComponentIn_mono _ hqF (hfib ⟨hn, hi⟩)))
      (connectedComponentIn_subset _ _ (hfib ⟨hn, hi⟩)).2
  obtain ⟨ha', hb'⟩ := hsub (right_mem_segment ℝ q q')
  refine ⟨φ (D 1), φ (D (-1)), ⟨Ioo_subset_Icc_self ha', Ioo_subset_Icc_self hb', φ ∘ D,
    ⟨hφc.comp_continuousOn hD.continuousOn, hφi.injOn.comp hD.injOn (mapsTo_univ _ _),
      fun w hw => ?_, fun w hw => (hφC (D w)).trans (hD.mem_tube_iff w hw), fun w hn hi => ?_⟩,
    rfl, rfl⟩, (hφup 1 (by simp) (by simp)).2⟩
  · rw [IsLevelInterval.level_side, sub_eq_zero]
    exact hφg _ (hside w hw)
  · obtain ⟨he, hc⟩ := hφup w hn hi.le
    refine ⟨S.notMem_core_of_mem_outside (connectedComponentIn_subset F _ hc).1, ?_⟩
    rw [mem_ofPred_eq, IsLevelInterval.level_side, sub_eq_zero]
    exact congrArg Prod.snd he

/-- An arc trivial on the level of the dual knot moves along a segment of pairs to one with an end
in the same component of the fibres over the segment, if that component has no tangency. -/
theorem IsKnotArcEnds.exists_along_segment {q q' : ℝ × ℝ} {x x' : SphereThree}
    (h : W.IsKnotArcEnds q x x') (hsub : segment ℝ q q' ⊆ W.pairs)
    (hreg : Disjoint (connectedComponentIn (S.outside ∩ S.heights ⁻¹' segment ℝ q q') x)
      S.tangencies) :
    ∃ y y', W.IsKnotArcEnds q' y y' ∧
      y ∈ connectedComponentIn (S.outside ∩ S.heights ⁻¹' segment ℝ q q') x := by
  have hswap : Prod.swap '' segment ℝ q q' = segment ℝ q.swap q'.swap :=
    image_segment ℝ (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap q q'
  have hxo : x ∈ S.outside := S.isCompact_outside.isClosed.frontier_subset h.coreOf_eq.1
  obtain ⟨hx, -, hD⟩ := isKnotArcEnds_iff.1 h
  obtain ⟨z, z', hz, hzc⟩ := hD.exists_along_segment
    (hswap ▸ image_subset_iff.2 fun r hr => W.swap_mem_pairs (hsub hr))
    (hswap ▸ S.disjoint_component_symm hxo hreg)
  rw [← hswap] at hzc
  obtain ⟨hzf, hzf', -, -⟩ := hz.coreOf_eq
  obtain ⟨w, hw, rfl⟩ := S.exists_map_eq (S.symm.notMem_core_of_mem_outside
    (S.symm.isCompact_outside.isClosed.frontier_subset hzf))
  obtain ⟨w', hw', rfl⟩ := S.exists_map_eq (S.symm.notMem_core_of_mem_outside
    (S.symm.isCompact_outside.isClosed.frontier_subset hzf'))
  refine ⟨w, w', isKnotArcEnds_iff.2 ⟨hw, hw', hz⟩, ?_⟩
  simpa [S.invMap_map hw] using S.invMap_mem_component hxo hzc

variable (W)

/-- Trivial arcs on the level of the dual knot are stable among regular pairs. -/
theorem eventually_hasKnotArc_iff {p : ℝ × ℝ} (hp : p ∈ W.pairs) (hR : S.IsRegularPair p) :
    ∀ᶠ q in 𝓝 p, W.HasKnotArc q ↔ W.HasKnotArc p := by
  obtain ⟨δ, hδ, hδW, hδt⟩ :=
    SurgeryPair.exists_regular_ball hR ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  have key : ∀ q ∈ ball p δ, ∀ q' ∈ ball p δ, W.HasKnotArc q → W.HasKnotArc q' := by
    intro q hq q' hq' h
    have hsub := (convex_ball p δ).segment_subset hq hq'
    obtain ⟨x, x', hx⟩ := h.exists_ends
    obtain ⟨y, y', ⟨-, -, ha, hb, D, hD, -⟩, -⟩ := hx.exists_along_segment (hsub.trans hδW)
      (hδt.mono_left ((connectedComponentIn_subset _ _).trans
        (inter_subset_inter_right _ (preimage_mono hsub))))
    exact ⟨ha, hb, D, hD⟩
  filter_upwards [ball_mem_nhds p hδ] with q hq
  exact ⟨key q hq p (mem_ball_self hδ), key p (mem_ball_self hδ) q hq⟩

/-- Trivial arcs on the level of the knot are stable among regular pairs. -/
theorem eventually_hasDualArc_iff {p : ℝ × ℝ} (hp : p ∈ W.pairs) (hR : S.IsRegularPair p) :
    ∀ᶠ q in 𝓝 p, W.HasDualArc q ↔ W.HasDualArc p := by
  filter_upwards [(continuous_swap.tendsto p).eventually
    (W.symm.eventually_hasKnotArc_iff (W.swap_mem_pairs hp) hR.symm)] with q hq
  simp only [hasDualArc_iff, hq]

private theorem iff_of_eventually_iff {P : ℝ × ℝ → Prop} {s : Set (ℝ × ℝ)}
    (hs : IsPreconnected s) (h : ∀ r ∈ s, ∀ᶠ r' in 𝓝 r, P r' ↔ P r) {p q : ℝ × ℝ}
    (hp : p ∈ s) (hq : q ∈ s) : P p ↔ P q :=
  hs.induction₂' (fun p q => P p ↔ P q)
    (fun p hp => ((h p hp).filter_mono nhdsWithin_le_nhds).mono fun _ hq => ⟨hq.symm, hq⟩)
    (fun _ _ _ _ _ _ => Iff.trans) hp hq

/-- On a connected set of regular pairs trivial arcs on the level of the dual knot are constant. -/
theorem hasKnotArc_iff_of_isPreconnected {s : Set (ℝ × ℝ)} (hs : IsPreconnected s)
    (hsub : s ⊆ W.pairs) (hR : ∀ p ∈ s, S.IsRegularPair p) {p q : ℝ × ℝ} (hp : p ∈ s)
    (hq : q ∈ s) : W.HasKnotArc p ↔ W.HasKnotArc q :=
  iff_of_eventually_iff hs (fun r hr => W.eventually_hasKnotArc_iff (hsub hr) (hR r hr)) hp hq

/-- On a connected set of regular pairs trivial arcs on the level of the knot are constant. -/
theorem hasDualArc_iff_of_isPreconnected {s : Set (ℝ × ℝ)} (hs : IsPreconnected s)
    (hsub : s ⊆ W.pairs) (hR : ∀ p ∈ s, S.IsRegularPair p) {p q : ℝ × ℝ} (hp : p ∈ s)
    (hq : q ∈ s) : W.HasDualArc p ↔ W.HasDualArc q :=
  iff_of_eventually_iff hs (fun r hr => W.eventually_hasDualArc_iff (hsub hr) (hR r hr)) hp hq

end LevelWindow

end Canon.GordonLuecke

end
