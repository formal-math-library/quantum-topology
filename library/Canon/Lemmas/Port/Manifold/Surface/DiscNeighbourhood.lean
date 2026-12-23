/-
A disc in a surface has a plane as a neighbourhood.
-/
import Canon.Lemmas.Port.Manifold.Surface.OpenPlane
import Canon.Lemmas.Port.Topology.CoveringSecondCountable
import Canon.Lemmas.Port.Topology.Plane.EmbeddingExtension
import Canon.Lemmas.Port.Topology.UniversalCover
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A disc in a surface has a neighbourhood which is a plane

An embedded closed disc in a surface without boundary lies in an open set of the surface which is
homeomorphic to the plane and as small as prescribed: the disc lifts to the universal cover of a
connected non-compact part of the surface, which is a plane, and there it extends to an embedded
open disc on which the projection is injective.

## Main results

* `Port.IsDiscMap.exists_isOpenEmbedding_plane`
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace

namespace Port

variable {S : Type*} [TopologicalSpace S]

/-- An open part of a surface without boundary is one. -/
theorem HasPlaneCharts.subtype (hS : HasPlaneCharts S) {U : Set S} (hU : IsOpen U) :
    HasPlaneCharts U := fun x => by
  obtain ⟨e, he⟩ := hS x
  have : Nonempty (⟨U, hU⟩ : Opens S) := ⟨x⟩
  exact ⟨e.subtypeRestr this, by simpa [OpenPartialHomeomorph.subtypeRestr_source] using he⟩

/-- A disc in a connected surface that is not compact has a plane as a neighbourhood. -/
theorem IsDiscMap.exists_isOpenEmbedding_plane_of_noncompact [T2Space S]
    [SecondCountableTopology S] [ConnectedSpace S] (hS : HasPlaneCharts S)
    (hnc : ¬ CompactSpace S) {g : ℂ → S} (hg : IsDiscMap g) {W : Set S} (hW : IsOpen W)
    (hgW : g '' closedBall 0 1 ⊆ W) :
    ∃ Ψ : ℂ → S, IsOpenEmbedding Ψ ∧ g '' closedBall 0 1 ⊆ range Ψ ∧ range Ψ ⊆ W := by
  classical
  have := hS.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨V, _, q, hq, hqs, hV, hVl⟩ :=
    exists_simplyConnected_covering hS.exists_nhds_loops_nullhomotopic
  have : T2Space V := t2Space_of_isCoveringMap hq
  have : SecondCountableTopology V := secondCountableTopology_of_isCoveringMap hq
  have hVp : HasPlaneCharts V := fun v => by
    obtain ⟨φ, hv, -⟩ := hq.isLocalHomeomorph v
    obtain ⟨c, hc⟩ := hS (φ v)
    exact ⟨φ.trans c, hv, hc⟩
  have : LocallyCompactSpace V := by
    choose e he using hVp
    let _ : ChartedSpace ℂ V :=
      { atlas := range e
        chartAt := e
        mem_chart_source := he
        chart_mem_atlas := mem_range_self }
    exact ChartedSpace.locallyCompactSpace ℂ V
  obtain ⟨e⟩ := hVp.nonempty_homeomorph_complex fun _ =>
    hnc (hqs.compactSpace hq.continuous)
  -- lift the disc
  have hc : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall _ _
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    hc.contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) := hc.locallyPathConnectedSpace
  let o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨v₀, hv₀⟩ := hqs (g 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := hq.existsUnique_continuousMap_lifts
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hg.continuousOn⟩ o v₀ hv₀
  let G : ℂ → ℂ := fun z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then e.symm (L ⟨z, h⟩) else 0
  have hG : ∀ z ∈ closedBall (0 : ℂ) 1, q (e (G z)) = g z := fun z hz => by
    simp only [G, dif_pos hz, Homeomorph.apply_symm_apply]
    exact congrFun hL ⟨z, hz⟩
  have hGc : ContinuousOn G (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (e.symm.continuous.comp L.continuous).congr fun z => ?_
    rw [Set.domRestrict_apply]
    simp only [G, dif_pos z.2, comp_apply]
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_isOpenEmbedding_eqOn_closedBall hGc fun z hz w hw h =>
    hg.injOn hz hw (by rw [← hG z hz, ← hG w hw, h])
  -- the projection is injective near the disc
  set π : ℂ → S := fun z => q (e (Φ z))
  have hπ : IsLocalHomeomorph π :=
    hq.isLocalHomeomorph.comp (e.isLocalHomeomorph.comp hΦ.isLocalHomeomorph)
  have hπg : EqOn π g (closedBall 0 1) := fun z hz => by rw [← hG z hz, ← hΦG hz]
  obtain ⟨O, hO, hsO, hinj⟩ :=
    Set.InjOn.exists_isOpen_superset (f := π) (hπg.injOn_iff.2 hg.injOn)
      (isCompact_closedBall _ _) (fun z _ => hπ.continuous.continuousAt) fun z _ =>
        let ⟨φ, hz, hφ⟩ := hπ z
        ⟨φ.source, φ.open_source.mem_nhds hz, hφ ▸ φ.injOn⟩
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (hO.inter (hW.preimage hπ.continuous)) fun z hz =>
      ⟨hsO hz, show π z ∈ W from hπg hz ▸ hgW (mem_image_of_mem g hz)⟩
  rw [cthickening_closedBall hδ.le zero_le_one] at hδO
  let b := OpenPartialHomeomorph.univBall (0 : ℂ) (δ + 1)
  have hbt : b.target = ball 0 (δ + 1) :=
    OpenPartialHomeomorph.univBall_target 0 (by linarith)
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source 0 (δ + 1)
  have hbm : ∀ z, b z ∈ O ∩ π ⁻¹' W := fun z => hδO (ball_subset_closedBall
    (hbt ▸ b.map_source (hbs ▸ mem_univ z)))
  have hb : IsOpenEmbedding b := b.isOpenEmbedding hbs
  refine ⟨π ∘ b, .of_continuous_injective_isOpenMap (hπ.continuous.comp hb.continuous)
    (fun z w h => hb.injective (hinj (hbm z).1 (hbm w).1 h))
    (hπ.isOpenMap.comp hb.isOpenMap), ?_, range_subset_iff.2 fun z => (hbm z).2⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzt : z ∈ b.target := hbt ▸ closedBall_subset_ball (by linarith) hz
  exact ⟨b.symm z, by rw [comp_apply, b.right_inv hzt, hπg hz]⟩

/-- **A disc in a surface without boundary has a plane as a neighbourhood**, as small as
prescribed. -/
theorem IsDiscMap.exists_isOpenEmbedding_plane [T2Space S] [SecondCountableTopology S]
    (hS : HasPlaneCharts S) {g : ℂ → S} (hg : IsDiscMap g) {W : Set S} (hW : IsOpen W)
    (hgW : g '' closedBall 0 1 ⊆ W) :
    ∃ Ψ : ℂ → S, IsOpenEmbedding Ψ ∧ g '' closedBall 0 1 ⊆ range Ψ ∧ range Ψ ⊆ W := by
  have := hS.locallyPathConnectedSpace
  set D := g '' closedBall 0 1
  have hDc : IsPreconnected D :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected.image g hg.continuousOn
  have h0 : g 0 ∈ D := mem_image_of_mem g (mem_closedBall_self zero_le_one)
  -- the disc is not a whole component
  set C := connectedComponentIn W (g 0)
  have hCo : IsOpen C := hW.connectedComponentIn
  obtain ⟨x, hxC, hxD⟩ : (C \ D).Nonempty := by
    by_contra h
    have hCD : C ⊆ D := fun y hy => by_contra fun hyD => h ⟨y, hy, hyD⟩
    exact hg.notMem_interior hS (z := 1) norm_one (interior_maximal hCD hCo
      (hDc.subset_connectedComponentIn h0 hgW (mem_image_of_mem g (by simp))))
  have hgx : D ⊆ C \ {x} := fun y hy =>
    ⟨hDc.subset_connectedComponentIn h0 hgW hy, fun e => hxD (e ▸ hy)⟩
  set U := connectedComponentIn (C \ {x}) (g 0)
  have hUo : IsOpen U := (hCo.sdiff isClosed_singleton).connectedComponentIn
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 (hgx h0)
  have hDU : D ⊆ U := hDc.subset_connectedComponentIn h0 hgx
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hUc
  have hnc : ¬ CompactSpace U := fun h => by
    have hcl : IsClosed U := (isCompact_iff_compactSpace.2 h).isClosed
    exact ((connectedComponentIn_subset _ _) ((isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hUo hcl.isOpen_compl disjoint_compl_right (fun y _ => em (y ∈ U))
      ⟨g 0, mem_connectedComponentIn (hgW h0), hDU h0⟩) hxC)).2 rfl
  classical
  have hgU : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ U := fun z hz => hDU (mem_image_of_mem g hz)
  let g' : ℂ → U := fun z => if h : g z ∈ U then ⟨g z, h⟩ else ⟨g 0, hDU h0⟩
  have hg' : ∀ z ∈ closedBall (0 : ℂ) 1, (g' z : S) = g z := fun z hz => by
    simp [g', dif_pos (hgU z hz)]
  obtain ⟨Ψ, hΨ, hsub, hΨW⟩ := IsDiscMap.exists_isOpenEmbedding_plane_of_noncompact
    (hS.subtype hUo) hnc (g := g')
    ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hg.continuousOn.congr hg'),
      fun z hz w hw h => hg.injOn hz hw (by rw [← hg' z hz, ← hg' w hw, h])⟩
    (W := Subtype.val ⁻¹' W) (hW.preimage continuous_subtype_val) (by
      rintro _ ⟨z, hz, rfl⟩
      show (g' z : S) ∈ W
      rw [hg' z hz]
      exact hgW (mem_image_of_mem g hz))
  refine ⟨Subtype.val ∘ Ψ, hUo.isOpenEmbedding_subtypeVal.comp hΨ, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw⟩ := hsub (mem_image_of_mem g' hz)
    exact ⟨w, by rw [comp_apply, hw, hg' z hz]⟩
  · rintro _ ⟨w, rfl⟩
    exact hΨW (mem_range_self w)

end Port

end
