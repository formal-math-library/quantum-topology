import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Regions
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Discs
import Canon.Other.Proofs.Lemmas.Topology.BandMerge
import Canon.Other.Proofs.Lemmas.Topology.FlowTubeCut
import Canon.Other.Proofs.Lemmas.Topology.LoopsOfComponents

/-!
# The regions after a rerouting

The shift carries the new regions to the old ones cut along the open patches, with the open part
that goes filled in. Cut along patches without essential loops the regions keep simply connected
components, and filling in joins one that is swept to one that is not, so the new regions are
simply connected and two points off what is swept share one only if they shared one before.

## Main results

* `Canon.Sutured.Frame.Smoothed.mem_region_iff`
* `Canon.Sutured.Frame.IsReroute.isSimplyConnected_component_opened`
* `Canon.Sutured.Frame.IsReroute.component_eq_of_notMem`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}

/-- The regions cut along the patches, with the open part that goes filled in. -/
def openedSet (F : Frame O P) (D B G : Set N) : Set N :=
  F.regionSet \ G ∪ (D \ B) ∩ {y | 0 < P.height y}

/-- The points strictly off the edge, the cores and the new discs are those that the shift carries
to the opened set. -/
theorem Smoothed.mem_region_iff (σ : F.Smoothed b s D B G X) (h : F.IsReroute b s D B G X)
    {y : N} :
    (0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ σ.disc y ≠ 1) ↔
      σ.shift y ∈ F.openedSet D B G := by
  have hh : 0 < P.height (σ.shift y) ↔ 0 < P.height y := by
    obtain ⟨h1, h2, -⟩ := σ.shift_keeps y
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, h1, ne_comm, ne_eq, h2, ← ne_eq, ne_comm]
  have hk : (∀ i, F.core i (σ.shift y) < 0) ↔ ∀ i, F.core i y < 0 := by
    by_cases hy : σ.shift y = y
    · rw [hy]
    · have h1 := σ.shift_moves y
      exact iff_of_true (fun i => ((h1.2.2 hy).1 i).2) fun i => ((h1.2.2 hy).1 i).1
  set z := σ.shift y with hz
  constructor
  · rintro ⟨h0, hc, h1⟩
    have hoff : y ∈ offCores P F.core := ⟨h0.le, fun i => (hc i).le⟩
    have hnot : z ∉ discSet P F.core F.disc \ D ∪ B ∪ G := fun hm =>
      h1 (σ.mem_iff.2 hm).2
    by_cases hd : F.disc z = 1
    · have hzd : z ∈ discSet P F.core F.disc := ⟨(σ.shift_keeps y).2.2.2 hoff, hd⟩
      exact .inr ⟨⟨by_contra fun hn => hnot (.inl (.inl ⟨hzd, hn⟩)),
        fun hB => hnot (.inl (.inr hB))⟩, hh.2 h0⟩
    · exact .inl ⟨⟨hh.2 h0, hk.2 hc, hd⟩, fun hG => hnot (.inr hG)⟩
  · intro hm
    have hc : ∀ i, F.core i z < 0 :=
      hm.elim (fun h' => h'.1.2.1) fun h' i => h.core_neg z (.inl h'.1) i
    have h0 : 0 < P.height z := hm.elim (fun h' => h'.1.1) fun h' => h'.2
    refine ⟨hh.1 h0, hk.1 hc, fun h1 => ?_⟩
    have hs := σ.mem_iff.1 (⟨(σ.shift_keeps y).2.2.1 ⟨h0.le, fun i => (hc i).le⟩, h1⟩ :
      y ∈ discSet P F.core σ.disc)
    rcases hm with hm | hm
    · rcases hs with (h2 | h2) | h2
      exacts [hm.1.2.2 h2.1.2, hm.1.2.2 (F.subset_discSet h.mem_discs (h.subset_disc h2)).2,
        hm.2 h2]
    · rcases hs with (h2 | h2) | h2
      exacts [h2.2 hm.1.1, hm.1.2 h2,
        hm.1.2 (h.inter_discSet ⟨h2, F.subset_discSet h.mem_discs hm.1.1⟩)]

/-- The regions cut along the patches are apart from what moves. -/
theorem IsReroute.disjoint_cut_moved (h : F.IsReroute b s D B G X) :
    Disjoint (F.regionSet \ G) (D \ B ∪ G) :=
  disjoint_left.2 fun _ hy hm =>
    hm.elim (fun hd => hy.1.2.2 (F.subset_discSet h.mem_discs hd.1).2) hy.2

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The open patches are the middle of a tube in the regions, so cutting along them leaves regions
without essential loops. -/
private theorem IsReroute.subsingleton_cut (h : F.IsReroute b s D B G X)
    (x : (F.regionSet \ G : Set N)) :
    Subsingleton (FundamentalGroup (F.regionSet \ G : Set N) x) := by
  obtain ⟨β, -⟩ := h.exists_box isOpen_univ (subset_univ G)
  have hDd := F.subset_discSet h.mem_discs
  have hb := h.contMDiff.continuous
  set L := (G \ B) ∩ {y | 0 < P.height y}
  set T : Set N := {x | |b x| < β.width} ∩
    β.foot ⁻¹' (interior β.outer ∩ ({p | 0 < P.height p} ∩ {p | 0 < β.level p}))
  have hT : IsOpen T := (isOpen_lt hb.abs continuous_const).inter
    ((isOpen_interior.inter ((isOpen_lt continuous_const P.continuous_height).inter
      (isOpen_lt continuous_const β.contMDiff_level.continuous))).preimage (β.continuous_foot hb))
  have hfoot : ∀ y ∈ T, β.foot y ∈ β.outer ∧ b (β.foot y) = 0 := fun y hy =>
    ⟨interior_subset hy.2.1, β.b_foot (le_of_lt hy.1) (interior_subset hy.2.1)⟩
  have hTR : T ⊆ F.regionSet := fun y hy => by
    obtain ⟨hp, hp0⟩ := hfoot y hy
    have hby : |b y| ≤ β.width := le_of_lt hy.1
    obtain ⟨e1, e2⟩ := β.height_orbit hp hby
    have ho := (β.off_orbit hp hby).1
    rw [β.flow_foot] at e1 e2 ho
    have h0 : 0 < P.height y := lt_of_le_of_ne (e1.2 (le_of_lt hy.2.2.1)) fun he =>
      (ne_of_gt (show 0 < P.height (β.foot y) from hy.2.2.1)) (e2.1 he.symm)
    refine ⟨h0, ho, fun hd => ?_⟩
    obtain ⟨hd', -⟩ := β.reading_orbit hp hp0 hby (by rw [β.flow_foot]; exact h0.le)
    rw [β.flow_foot] at hd'
    exact (ne_of_gt (show 0 < β.level (β.foot y) from hy.2.2.2))
      (hd'.1 ⟨⟨h0.le, fun i => (ho i).le⟩, hd⟩)
  have hL : L = {y ∈ T | b y = 0} := by
    ext y
    constructor
    · intro hy
      have hy0 := h.eq_zero_of_mem_patches hy.1.1
      refine ⟨⟨show |b y| < β.width by rw [hy0, abs_zero]; exact β.width_pos, ?_⟩, hy0⟩
      rw [mem_preimage, β.foot_of_eq_zero hy0]
      exact ⟨β.inner_subset (interior_subset (β.subset_inner hy.1.1)), hy.2,
        β.level_pos y hy.1.1 fun hd => hy.1.2 (h.inter_discSet ⟨hy.1.1, hd⟩)⟩
    · rintro ⟨hy, hy0⟩
      obtain ⟨hp, hp0⟩ := hfoot y hy
      have hy2 := hy.2
      rw [mem_preimage, β.foot_of_eq_zero hy0] at hy2
      rw [β.foot_of_eq_zero hy0] at hp
      obtain ⟨hd, -, hG, -⟩ := β.reading_orbit (t := 0) hp hy0 (by simpa using β.width_pos.le)
        (by rw [β.flow_zero]; exact (show 0 < P.height y from hy2.2.1).le)
      rw [β.flow_zero] at hd
      exact ⟨⟨hG.2 (le_of_lt hy2.2.2), fun hB => (ne_of_gt (show 0 < β.level y from hy2.2.2))
        (hd.1 (hDd (h.subset_disc hB)))⟩, hy2.2.1⟩
  have htube : IsFlowTube β.flow b β.width L T :=
    ⟨β.contMDiff_flow.continuous, β.flow_zero, β.flow_add, hb.continuousOn, hL, fun y hy => hy.1,
      fun y hy t ht => by
        obtain ⟨hp, hp0⟩ := hfoot y hy
        have e : β.flow t y = β.flow (b y + t) (β.foot y) := by
          rw [add_comm, β.flow_add, β.flow_foot]
        have eb := β.b_orbit hp hp0 ht.le
        rw [← e] at eb
        refine ⟨⟨show |b (β.flow t y)| < β.width by rwa [eb], ?_⟩, eb⟩
        rw [mem_preimage, e, β.foot_orbit hp hp0 ht.le]
        exact hy.2⟩
  have he : F.regionSet \ G = F.regionSet \ L := by
    ext y
    exact ⟨fun hy => ⟨hy.1, fun hl => hy.2 hl.1.1⟩, fun hy => ⟨hy.1, fun hG => hy.2
      ⟨⟨hG, fun hB => hy.1.2.2 (hDd (h.subset_disc hB)).2⟩, hy.1.1⟩⟩⟩
  revert x
  rw [he]
  exact htube.subsingleton_fundamentalGroup_diff hT hTR
    (he ▸ F.isOpen_regionSet.sdiff h.isCompact_patches.isClosed)
    (fun y _ => exists_simplyConnected_nhds y)
    (subsingleton_fundamentalGroup_of_components fun y hy =>
      F.simplyConnected y hy.1 hy.2.1 hy.2.2)
    h.subsingleton_patches

/-- The opened set is the cut regions with the band about the part that goes. -/
private theorem IsReroute.exists_filling (h : F.IsReroute b s D B G X) :
    ∃ W w₁ w₂, IsOpen W ∧ F.openedSet D B G = (F.regionSet \ G) ∪ W ∧ IsSimplyConnected W ∧
      W ∩ (F.regionSet \ G) =
        W ∩ (F.regionSet \ G) ∩ X ∪ (W ∩ (F.regionSet \ G)) \ X ∧
      IsPathConnected (W ∩ (F.regionSet \ G) ∩ X) ∧
      IsPathConnected ((W ∩ (F.regionSet \ G)) \ X) ∧
      w₁ ∈ W ∩ (F.regionSet \ G) ∩ X ∧ w₂ ∈ (W ∩ (F.regionSet \ G)) \ X := by
  obtain ⟨W, hW, hKW, hWU, hWs, hp, hn⟩ := h.exists_bridge (R := F.regionSet \ G) rfl
  obtain ⟨w₁, hw₁⟩ := hp.nonempty
  obtain ⟨w₂, hw₂⟩ := hn.nonempty
  exact ⟨W, w₁, w₂, hW, Subset.antisymm (union_subset_union_right _ hKW)
    (union_subset subset_union_left hWU), hWs, (inter_union_sdiff _ X).symm, hp, hn, hw₁, hw₂⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A component of the cut regions is swept wholly or not at all. -/
private theorem IsReroute.component_cut_swept (h : F.IsReroute b s D B G X) {y z : N}
    (hz : z ∈ connectedComponentIn (F.regionSet \ G) y) : z ∈ X ↔ y ∈ X := by
  have hsub := connectedComponentIn_subset (F.regionSet \ G) y
  have hy : y ∈ connectedComponentIn (F.regionSet \ G) y :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩)
  rcases h.subset_or_disjoint_swept (isPreconnected_connectedComponentIn (F := F.regionSet \ G)
    (x := y)) (fun w hw => le_of_lt (hsub hw).1.1) (h.disjoint_cut_moved.mono_left hsub)
    with h' | h'
  · exact iff_of_true (h' hz) (h' hy)
  · exact iff_of_false (disjoint_left.1 h' hz) (disjoint_left.1 h' hy)

/-- The new regions are simply connected. -/
theorem IsReroute.isSimplyConnected_component_opened (h : F.IsReroute b s D B G X) {x : N}
    (hx : x ∈ F.openedSet D B G) :
    IsSimplyConnected (connectedComponentIn (F.openedSet D B G) x) := by
  have : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨W, w₁, w₂, hW, he, hWs, hcap, hp, hn, hw₁, hw₂⟩ := h.exists_filling
  have hR := F.isOpen_regionSet.sdiff h.isCompact_patches.isClosed
  rw [he] at hx ⊢
  refine isSimplyConnected_component_union_band hR hW hcap hWs hp hn hw₁ hw₂
    (fun heq => hw₂.2 ?_) (fun y hy => ?_) hx
  · exact (h.component_cut_swept (heq ▸ mem_connectedComponentIn hw₂.1.2 :
      w₂ ∈ connectedComponentIn (F.regionSet \ G) w₁)).2 hw₁.2
  · exact simplyConnectedSpace_connectedComponentIn h.subsingleton_cut
      ((hR.connectedComponentIn).isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 hy))

/-- Two points off what is swept share a new region only if they shared an old one. -/
theorem IsReroute.component_eq_of_notMem (h : F.IsReroute b s D B G X) {a a' : N}
    (ha : a ∈ F.regionSet \ G) (ha' : a' ∈ F.regionSet \ G) (haX : a ∉ X) (ha'X : a' ∉ X)
    (he : a' ∈ connectedComponentIn (F.openedSet D B G) a) :
    connectedComponentIn F.regionSet a = connectedComponentIn F.regionSet a' := by
  have : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨W, w₁, w₂, hW, hU, -, -, hp, hn, hw₁, hw₂⟩ := h.exists_filling
  have hR := F.isOpen_regionSet.sdiff h.isCompact_patches.isClosed
  set R₁ := F.regionSet \ G
  suffices hs : a' ∈ connectedComponentIn R₁ a from
    connectedComponentIn_eq (connectedComponentIn_mono a sdiff_subset hs)
  set C := connectedComponentIn R₁ a
  have hCX : ∀ z ∈ C, z ∉ X := fun z hz hzX => haX ((h.component_cut_swept hz).1 hzX)
  set E := connectedComponentIn R₁ w₁
  have hEX : ∀ z ∈ E, z ∈ X := fun z hz => (h.component_cut_swept hz).2 hw₁.2
  -- what is left of the cut regions
  set R := R₁ \ (C ∪ E)
  have hback : ∀ {w y z : N}, y ∈ R₁ → z ∈ connectedComponentIn R₁ y →
      z ∈ connectedComponentIn R₁ w → y ∈ connectedComponentIn R₁ w := fun hy hz hzw => by
    rw [connectedComponentIn_eq hzw, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy
  have hRo : IsOpen R := isOpen_iff_forall_mem_open.2 fun y hy =>
    ⟨connectedComponentIn R₁ y, fun z hz => ⟨connectedComponentIn_subset _ _ hz, fun hzC =>
      hy.2 (hzC.imp (hback hy.1 hz) (hback hy.1 hz))⟩, hR.connectedComponentIn,
      mem_connectedComponentIn hy.1⟩
  rw [hU] at he
  by_cases hCW : w₂ ∈ C
  · -- the band joins it to a swept one
    have hsub : connectedComponentIn (R₁ ∪ W) a ⊆ C ∪ E ∪ W := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        ((hR.connectedComponentIn.union hR.connectedComponentIn).union hW) hRo ?_ ?_
        ⟨a, mem_connectedComponentIn (.inl ha), .inl (.inl (mem_connectedComponentIn ha))⟩
      · refine disjoint_left.2 fun z hz hzR => hz.elim hzR.2 fun hzW => hzR.2 ?_
        by_cases hzX : z ∈ X
        · exact .inr (hp.isConnected.isPreconnected.subset_connectedComponentIn hw₁
            (fun y hy => hy.1.2) ⟨⟨hzW, hzR.1⟩, hzX⟩)
        · refine .inl ?_
          show z ∈ connectedComponentIn R₁ a
          rw [connectedComponentIn_eq hCW]
          exact hn.isConnected.isPreconnected.subset_connectedComponentIn hw₂
            (fun y hy => hy.1.2) ⟨⟨hzW, hzR.1⟩, hzX⟩
      · exact (connectedComponentIn_subset _ _).trans fun z hz => hz.elim
          (fun h' => (em (z ∈ C ∪ E)).imp (fun h'' => .inl h'') fun h'' => ⟨h', h''⟩)
          fun h' => .inl (.inr h')
    rcases hsub he with (h' | h') | h'
    · exact h'
    · exact absurd (hEX _ h') ha'X
    · show a' ∈ connectedComponentIn R₁ a
      rw [connectedComponentIn_eq hCW]
      exact hn.isConnected.isPreconnected.subset_connectedComponentIn hw₂ (fun y hy => hy.1.2)
        ⟨⟨h', ha'⟩, ha'X⟩
  · -- the band does not meet it
    have hdis : ∀ z ∈ C, z ∉ W := fun z hz hzW => hCW (by
      show w₂ ∈ connectedComponentIn R₁ a
      rw [connectedComponentIn_eq hz, ← connectedComponentIn_eq
        (hn.isConnected.isPreconnected.subset_connectedComponentIn hw₂ (fun y hy => hy.1.2)
          ⟨⟨hzW, connectedComponentIn_subset _ _ hz⟩, hCX z hz⟩)]
      exact mem_connectedComponentIn hw₂.1.2)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hR.connectedComponentIn
      ((hRo.union hR.connectedComponentIn).union hW)
      (disjoint_left.2 fun z hz hz' => hz'.elim (fun h' => h'.elim (fun h'' => h''.2 (.inl hz))
        fun h'' => hCX z hz (hEX z h'')) (hdis z hz))
      ((connectedComponentIn_subset _ _).trans fun z hz => hz.elim
        (fun h' => (em (z ∈ C)).imp id fun hC => (em (z ∈ E)).elim (fun hE => .inl (.inr hE))
          fun hE => .inl (.inl ⟨h', fun h'' => h''.elim hC hE⟩)) fun h' => .inr (.inr h'))
      ⟨a, mem_connectedComponentIn (.inl ha), mem_connectedComponentIn ha⟩ he

end Canon.Sutured.Frame

end
