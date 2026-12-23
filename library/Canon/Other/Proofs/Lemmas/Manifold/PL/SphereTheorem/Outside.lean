import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Setting
import Canon.Other.Proofs.Lemmas.Manifold.PL.StarConnected
import Canon.Other.Proofs.Lemmas.Manifold.PL.ThreeManifoldComplex
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The components over the outside of a covered polyhedron

The outside of the interior of a polyhedron in a 3-manifold is closed and locally connected, so
its components in a covering are relatively open, each has a vertex of a lifted tetrahedron, and
one is compact only if it reaches the boundary of the manifold. A set of lifted tetrahedra closed
under sharing a triangle and under touching the same component is empty or all of them.
-/

open Set Topology Geometry Filter
open scoped Manifold Classical

noncomputable section

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] {p : X → M}
  {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsCoveredPolyhedron

variable (h : IsCoveredPolyhedron p K K₂ ρ coord)

include h

omit [T2Space M] in
/-- The polyhedron is compact. -/
theorem isCompact_image_space : IsCompact (ρ '' K.space) := by
  have hK : IsCompact K.space := by
    rw [show K.space = ⋃ s ∈ K.faces, convexHull ℝ (s : Set E) from rfl]
    exact h.finite_K.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ
  exact hK.image_of_continuousOn (h.isPLMapOn.1.mono h.space_subset)

omit [T2Space M] in
/-- The outside is closed. -/
theorem isClosed_outside : IsClosed (outside K ρ) :=
  h.isOpen_interior.isClosed_compl

omit h [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace M]
  [TopologicalSpace X] in
/-- Off the polyhedron is outside. -/
theorem _root_.Canon.SphereTheorem.mem_outside_of_notMem {x : M} (hx : x ∉ ρ '' K.space) :
    x ∈ outside K ρ :=
  fun hx' ↦ hx (image_mono sdiff_subset hx')

/-- The outside is locally connected. -/
theorem exists_isPreconnected_outside {x : M} (hx : x ∈ outside K ρ) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ C, x ∈ C ∧ C ⊆ U ∩ outside K ρ ∧ IsPreconnected C ∧ C ∈ 𝓝[outside K ρ] x := by
  by_cases hxK : x ∈ ρ '' K.space
  · obtain ⟨y, hy, rfl⟩ := hxK
    have hy₂ := h.space_subset hy
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K₂ hy₂
    obtain ⟨V, hV, hyV, hVs⟩ := exists_star_nhds h.finite hs hys
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.1
      (inter_mem (h.isPLMapOn.1 y hy₂ hU) (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV)))
    let T : Set (Finset E) := {t ∈ K₂.faces | y ∈ convexHull ℝ (t : Set E) ∧
      ρ '' convexHull ℝ (t : Set E) ⊆ outside K ρ}
    let S : Set E := ⋃₀ ((fun t : Finset E ↦ Metric.ball y δ ∩ convexHull ℝ (t : Set E)) '' T)
    have hS : IsPreconnected S := isPreconnected_sUnion y _
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨Metric.mem_ball_self hδ, ht.2.1⟩)
      (by rintro _ ⟨t, -, rfl⟩
          exact ((convex_ball y δ).inter (convex_convexHull ℝ _)).isPreconnected)
    have hS₂ : S ⊆ Metric.ball y δ ∩ K₂.space := by
      rintro w ⟨_, ⟨t, ht, rfl⟩, hw⟩
      exact ⟨hw.1, K₂.convexHull_subset_space ht.1 hw.2⟩
    obtain ⟨t₀, ht₀, hyt₀, ht₀o⟩ := h.exists_outer_face y hy₂ hx
    refine ⟨ρ '' S, ⟨y, mem_sUnion.2 ⟨_, ⟨t₀, ⟨ht₀, hyt₀, ht₀o⟩, rfl⟩, Metric.mem_ball_self hδ,
      hyt₀⟩, rfl⟩, ?_, hS.image _ (h.isPLMapOn.1.mono (hS₂.trans inter_subset_right)), ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨(hδU (hS₂ hw)).1, ?_⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, hwt⟩ := hw
      exact ht.2.2 (mem_image_of_mem ρ hwt.2)
    · have hcoord : coord ⁻¹' Metric.ball y δ ∈ 𝓝 (ρ y) :=
        h.continuous_coord.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (by rw [h.coord_apply y hy₂]; exact Metric.mem_ball_self hδ))
      refine mem_of_superset (inter_mem_nhdsWithin _ (inter_mem (h.nhds y hy) hcoord)) ?_
      rintro _ ⟨hwo, ⟨w, hw, rfl⟩, hwδ⟩
      rw [mem_preimage, h.coord_apply w hw] at hwδ
      obtain ⟨r, hr, hsr, hwr⟩ := hVs w ⟨hw, (hδU ⟨hwδ, hw⟩).2⟩
      obtain ⟨t, ht, hwt, hto⟩ := h.exists_outer_face w hw hwo
      refine mem_image_of_mem ρ (mem_sUnion.2 ⟨_, ⟨t, ⟨ht, ?_, hto⟩, rfl⟩, hwδ, hwt⟩)
      exact convexHull_mono (Finset.coe_subset.2 (hsr.trans (face_subset_of_mem hr ht hwr hwt)))
        (openFace_subset_convexHull s hys)
  · have hnhds : U ∩ (ρ '' K.space)ᶜ ∈ 𝓝 x :=
      inter_mem hU (h.isCompact_image_space.isClosed.isOpen_compl.mem_nhds hxK)
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
    refine ⟨connectedComponentIn (U ∩ (ρ '' K.space)ᶜ) x,
      mem_connectedComponentIn (mem_of_mem_nhds hnhds), fun w hw ↦ ?_,
      isPreconnected_connectedComponentIn,
      mem_nhdsWithin_of_mem_nhds (connectedComponentIn_mem_nhds hnhds)⟩
    have hw' := connectedComponentIn_subset _ _ hw
    exact ⟨hw'.1, mem_outside_of_notMem hw'.2⟩

/-- A component over the outside is a neighbourhood in the preimage of each of its points. -/
theorem component_mem_nhdsWithin {z w : X}
    (hw : w ∈ connectedComponentIn (p ⁻¹' outside K ρ) z) :
    connectedComponentIn (p ⁻¹' outside K ρ) z ∈ 𝓝[p ⁻¹' outside K ρ] w := by
  rw [connectedComponentIn_eq hw]
  obtain ⟨e, hwe, rfl⟩ := h.isCoveringMap.isLocalHomeomorph w
  have hwo : e w ∈ outside K ρ := connectedComponentIn_subset (e ⁻¹' outside K ρ) _ hw
  obtain ⟨C, hwC, hCsub, hC, hCn⟩ :=
    h.exists_isPreconnected_outside hwo (e.open_target.mem_nhds (e.map_source hwe))
  have hsub : e.symm '' C ⊆ connectedComponentIn (e ⁻¹' outside K ρ) w := by
    refine (hC.image _ (e.continuousOn_symm.mono fun c hc ↦ (hCsub hc).1)
      ).subset_connectedComponentIn ⟨e w, hwC, e.left_inv hwe⟩ ?_
    rintro _ ⟨c, hc, rfl⟩
    rw [mem_preimage, e.right_inv (hCsub hc).1]
    exact (hCsub hc).2
  obtain ⟨O, hO, hwO, hOC⟩ := mem_nhdsWithin.1 hCn
  refine mem_nhdsWithin.2 ⟨e.source ∩ e ⁻¹' O, e.isOpen_inter_preimage hO, ⟨hwe, hwO⟩, ?_⟩
  rintro v ⟨⟨hve, hvO⟩, hvo⟩
  exact hsub ⟨e v, hOC ⟨hvO, hvo⟩, e.left_inv hve⟩

omit [T2Space M] in
/-- A component over the outside is closed. -/
theorem isClosed_component (z : X) : IsClosed (connectedComponentIn (p ⁻¹' outside K ρ) z) := by
  by_cases hz : z ∈ p ⁻¹' outside K ρ
  · exact isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hz))
      (closure_minimal (connectedComponentIn_subset _ _)
        (h.isClosed_outside.preimage h.isCoveringMap.continuous)))
  · rw [connectedComponentIn_eq_empty hz]
    exact isClosed_empty

/-- A compact component over the outside has a point over the boundary of the manifold. -/
theorem exists_mem_boundary_of_isCompact {z : X} (hz : p z ∈ outside K ρ)
    (hc : IsCompact (connectedComponentIn (p ⁻¹' outside K ρ) z)) :
    ∃ w ∈ connectedComponentIn (p ⁻¹' outside K ρ) z, p w ∈ (𝓡∂ 3).boundary M := by
  set C := connectedComponentIn (p ⁻¹' outside K ρ) z
  set D := connectedComponentIn (outside K ρ) (p z)
  have hCD : p '' C ⊆ D :=
    (isPreconnected_connectedComponentIn.image _ h.isCoveringMap.continuous.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem p (mem_connectedComponentIn hz))
      ((image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset _ _))
  have hV : ∀ x ∈ p '' C, ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ outside K ρ ⊆ p '' C := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨O, hO, hwO, hOC⟩ := mem_nhdsWithin.1 (h.component_mem_nhdsWithin hw)
    refine ⟨p '' O, h.isCoveringMap.isOpenMap O hO, mem_image_of_mem p hwO, ?_⟩
    rintro _ ⟨⟨v, hv, rfl⟩, hvo⟩
    exact mem_image_of_mem p (hOC ⟨hv, hvo⟩)
  choose O hO hxO hOC using hV
  have hDC : D ⊆ p '' C := by
    by_contra hne
    obtain ⟨d, hd, hdC⟩ := not_subset.1 hne
    obtain ⟨v, hvD, hvV, hvC⟩ := isPreconnected_connectedComponentIn
      (⋃ x, ⋃ hx, O x hx) (p '' C)ᶜ (isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hO x hx)
      (hc.image h.isCoveringMap.continuous).isClosed.isOpen_compl
      (fun v _ ↦ (em (v ∈ p '' C)).imp (fun hv ↦ mem_iUnion₂.2 ⟨v, hv, hxO v hv⟩) id)
      ⟨p z, mem_connectedComponentIn hz,
        mem_iUnion₂.2 ⟨_, mem_image_of_mem p (mem_connectedComponentIn hz), hxO _ _⟩⟩
      ⟨d, hd, hdC⟩
    obtain ⟨x, hx, hvx⟩ := mem_iUnion₂.1 hvV
    exact hvC (hOC x hx ⟨hvx, connectedComponentIn_subset _ _ hvD⟩)
  have hDc : IsCompact D := by
    rw [hDC.antisymm hCD]
    exact hc.image h.isCoveringMap.continuous
  obtain ⟨x, hxD, hx⟩ := h.inter_boundary_nonempty _ hz (mem_range_self z) hDc
  obtain ⟨w, hw, rfl⟩ := hDC hxD
  exact ⟨w, hw, hx⟩

omit h [T2Space M] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The lift of a simplex outside lies in one component over the outside. -/
theorem _root_.Canon.SphereTheorem.mem_component_of_lift {t : Finset E} {τ : E → X}
    (hτ : IsSimplexLift p ρ t τ)
    (hto : ρ '' convexHull ℝ (t : Set E) ⊆ outside K ρ) {a b : E}
    (ha : a ∈ convexHull ℝ (t : Set E)) (hb : b ∈ convexHull ℝ (t : Set E)) :
    τ b ∈ connectedComponentIn (p ⁻¹' outside K ρ) (τ a) := by
  refine ((convex_convexHull ℝ _).isPreconnected.image τ hτ.1).subset_connectedComponentIn
    (mem_image_of_mem τ ha) ?_ (mem_image_of_mem τ hb)
  rintro _ ⟨c, hc, rfl⟩
  rw [mem_preimage, hτ.2 c hc]
  exact hto (mem_image_of_mem ρ hc)

omit [T2Space M] in
/-- A lift of a simplex whose point is over the outside has its vertices in that component. -/
theorem vertex_mem_component {s : Finset E} (hs : s ∈ K.faces) {σ : E → X}
    (hσ : IsSimplexLift p ρ s σ) {y : E} (hy : y ∈ openFace s) (hyo : p (σ y) ∈ outside K ρ)
    {v : E} (hv : v ∈ s) : σ v ∈ connectedComponentIn (p ⁻¹' outside K ρ) (σ y) := by
  have hy' := openFace_subset_convexHull s hy
  have hy₂ : y ∈ K₂.space := K₂.convexHull_subset_space (h.subset hs) hy'
  rw [hσ.2 y hy'] at hyo
  obtain ⟨t, ht, hyt, hto⟩ := h.exists_outer_face y hy₂ hyo
  have hst := face_subset_of_mem (h.subset hs) ht hy hyt
  refine mem_component_of_lift hσ (fun x hx ↦ hto ?_) hy' (subset_convexHull ℝ _ hv)
  exact image_mono (convexHull_mono (Finset.coe_subset.2 hst)) hx

omit [T2Space M] in
/-- A point over the polyhedron is on one lifted open simplex only. -/
theorem carrier_unique {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {σ τ : E → X}
    (hσ : IsSimplexLift p ρ s σ) (hτ : IsSimplexLift p ρ t τ) {a b : E} (ha : a ∈ openFace s)
    (hb : b ∈ openFace t) (e : σ a = τ b) : s.image σ = t.image τ := by
  have ha' := openFace_subset_convexHull s ha
  have hb' := openFace_subset_convexHull t hb
  have hab : a = b := by
    rw [← h.coord_lift (h.subset hs) hσ ha', e, h.coord_lift (h.subset ht) hτ hb']
  subst hab
  obtain rfl := face_eq_of_mem_openFace hs ht ha hb
  exact Finset.image_congr fun v hv ↦ h.eqOn_lift hσ hτ ha' e (subset_convexHull ℝ _ hv)

omit [T2Space M] in
/-- Near a point over the polyhedron the points over it lie on the lifts, through that point, of
the simplices around it. -/
theorem exists_nhds_lift_through {s : Finset E} (hs : s ∈ K.faces) {σ : E → X}
    (hσ : IsSimplexLift p ρ s σ) {y : E} (hy : y ∈ openFace s) :
    ∃ W ∈ 𝓝 (σ y), ∀ w ∈ W, p w ∈ ρ '' K.space → ∃ t ∈ K.faces, s ⊆ t ∧
      ∃ τ, IsSimplexLift p ρ t τ ∧ τ y = σ y ∧ s.image σ ⊆ t.image τ ∧
        ∃ y' ∈ openFace t, τ y' = w := by
  have hy' := openFace_subset_convexHull s hy
  have hyK := K.convexHull_subset_space hs hy'
  have hpy := hσ.2 y hy'
  have hy₂ := h.space_subset hyK
  obtain ⟨e, hze, hpe⟩ := h.isCoveringMap.isLocalHomeomorph (σ y)
  subst hpe
  obtain ⟨V, hV, hyV, hVs⟩ := exists_star_nhds h.finite_K hs hy
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (h.isPLMapOn.1 y hy₂ (e.open_target.mem_nhds (hpy ▸ e.map_source hze)))
      (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV)))
  have hcoord : e.source ∩ (fun w ↦ coord (e w)) ⁻¹' Metric.ball y δ ∈ 𝓝 (σ y) :=
    inter_mem (e.open_source.mem_nhds hze)
      ((h.continuous_coord.comp h.isCoveringMap.continuous).continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by
          rw [Function.comp_apply, hpy, h.coord_apply y hy₂]; exact Metric.mem_ball_self hδ)))
  refine ⟨_, hcoord, ?_⟩
  rintro w ⟨hwe, hwδ⟩ ⟨y', hy'K, hy'w⟩
  have hy'2 := h.space_subset hy'K
  rw [mem_preimage, ← hy'w, h.coord_apply y' hy'2] at hwδ
  obtain ⟨t, ht, hst, hy't⟩ := hVs y' ⟨hy'K, (hδV ⟨hwδ, hy'2⟩).2⟩
  have hyt : y ∈ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.2 hst) hy'
  obtain ⟨τ, hτ, hτy⟩ := h.exists_lift (h.subset ht) hyt hpy
  have hτy' : τ y' = w := by
    let C : Set E := Metric.ball y δ ∩ convexHull ℝ (t : Set E)
    have := Subtype.preconnectedSpace
      (((convex_ball y δ).inter (convex_convexHull ℝ (t : Set E))).isPreconnected : IsPreconnected C)
    have hC : ∀ c ∈ C, ρ c ∈ e.target := fun c hc ↦
      (hδV ⟨hc.1, h.space_subset (K.convexHull_subset_space ht hc.2)⟩).1
    have hρ : ContinuousOn ρ C := h.isPLMapOn.1.mono fun c hc ↦
      h.space_subset (K.convexHull_subset_space ht hc.2)
    have hfun := h.isCoveringMap.eq_of_comp_eq (g₁ := fun c : C ↦ τ c)
      (g₂ := fun c : C ↦ e.symm (ρ c))
      (continuousOn_iff_continuous_domRestrict.1 (hτ.1.mono inter_subset_right))
      (continuousOn_iff_continuous_domRestrict.1 (e.continuousOn_symm.comp hρ hC))
      (funext fun c ↦ (hτ.2 c c.2.2).trans (e.right_inv (hC c c.2)).symm)
      ⟨y, Metric.mem_ball_self hδ, hyt⟩ (by rw [← hpy, hτy]; exact (e.left_inv hze).symm)
    have := congrFun hfun ⟨y', hwδ, openFace_subset_convexHull t hy't⟩
    simp only at this
    rw [this, hy'w, e.left_inv hwe]
  refine ⟨t, ht, hst, τ, hτ, hτy, ?_, y', hy't, hτy'⟩
  rw [Finset.image_congr fun v hv ↦ h.eqOn_lift hσ (hτ.mono hst) hy' hτy.symm
    (subset_convexHull ℝ _ hv)]
  exact Finset.image_subset_image hst

variable [FiniteDimensional ℝ E]

omit [T2Space M] in
/-- Every lifted face lies in a lifted tetrahedron. -/
theorem exists_mem_tetrahedra {a : Finset X} (ha : a ∈ liftedFaces p K ρ) :
    ∃ q ∈ tetrahedra p K ρ, a ⊆ q := by
  obtain ⟨t, ht, hat⟩ := exists_topFace_superset h.finite_K h.manifold (h.image_coord_mem ha)
  rw [mem_topFaces] at ht
  obtain ⟨b, ⟨hb, hab, hbt⟩, -⟩ := h.exists_unique_above ha ht.1 hat
  refine ⟨b, ⟨hb, ?_⟩, hab⟩
  rw [← Finset.card_image_of_injOn (h.injOn_coord hb), hbt, ht.2]

/-- Every component over the outside has a vertex of a lifted tetrahedron. -/
theorem exists_vertex_mem_component [PreconnectedSpace X] (hne : K.faces.Nonempty) {z : X}
    (hz : p z ∈ outside K ρ) : ∃ q ∈ tetrahedra p K ρ, ∃ v ∈ q,
      v ∈ connectedComponentIn (p ⁻¹' outside K ρ) z := by
  by_contra hcon
  push Not at hcon
  have hoff : ∀ w ∈ connectedComponentIn (p ⁻¹' outside K ρ) z, p w ∉ ρ '' K.space := by
    intro w hw hwK
    obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through hwK
    obtain ⟨q, hq, hsq⟩ := h.exists_mem_tetrahedra ⟨s, hs, σ, hσ, rfl⟩
    obtain ⟨v, hv⟩ := SimplicialComplex.nonempty_of_mem_faces hs
    refine hcon q hq _ (hsq (Finset.mem_image_of_mem σ hv)) ?_
    have hwo : σ y ∈ p ⁻¹' outside K ρ := connectedComponentIn_subset _ _ hw
    rw [connectedComponentIn_eq hw]
    exact h.vertex_mem_component hs hσ hy hwo hv
  have hopen : IsOpen (connectedComponentIn (p ⁻¹' outside K ρ) z) := isOpen_iff_mem_nhds.2
    fun w hw ↦ by
      have hn : p ⁻¹' outside K ρ ∈ 𝓝 w := mem_of_superset
        (h.isCoveringMap.continuous.continuousAt.preimage_mem_nhds
          (h.isCompact_image_space.isClosed.isOpen_compl.mem_nhds (hoff w hw)))
        fun v hv ↦ mem_outside_of_notMem hv
      simpa [nhdsWithin_eq_nhds.2 hn] using h.component_mem_nhdsWithin hw
  have huniv := IsClopen.eq_univ ⟨h.isClosed_component z, hopen⟩ ⟨z, mem_connectedComponentIn hz⟩
  obtain ⟨s, hs⟩ := hne
  obtain ⟨y, hy⟩ := openFace_nonempty (SimplicialComplex.nonempty_of_mem_faces hs)
  have hyK := openFace_subset_space hs hy
  obtain ⟨w, hw⟩ := h.image_subset_range (mem_image_of_mem ρ hyK)
  exact hoff w (huniv ▸ mem_univ w) (hw ▸ mem_image_of_mem ρ hyK)

omit [T2Space M] in
/-- Sharing triangles joins the lifted tetrahedra around a lifted face. -/
theorem mem_of_superset_face {A : Set (Finset X)} {a : Finset X}
    (hA : ∀ q ∈ tetrahedra p K ρ, ∀ q' ∈ tetrahedra p K ρ, a ⊆ q → a ⊆ q' →
      (q ∩ q').card = 3 → q ∈ A → q' ∈ A)
    (ha : a ∈ liftedFaces p K ρ) {q q' : Finset X} (hq : q ∈ tetrahedra p K ρ)
    (hq' : q' ∈ tetrahedra p K ρ) (haq : a ⊆ q) (haq' : a ⊆ q') (hqA : q ∈ A) : q' ∈ A := by
  set s := a.image (coord ∘ p) with hsdef
  have hs := h.image_coord_mem ha
  obtain ⟨y, hy⟩ := openFace_nonempty (SimplicialComplex.nonempty_of_mem_faces hs)
  obtain ⟨U, f, hf, hyU⟩ := h.manifold y (openFace_subset_space hs hy)
  have hcard : ∀ b ∈ tetrahedra p K ρ, (b.image (coord ∘ p)).card = 3 + 1 := fun b hb ↦ by
    rw [Finset.card_image_of_injOn (h.injOn_coord hb.1), hb.2]
  have key : ∀ b, Relation.ReflTransGen (AdjAround K 3 s) (q.image (coord ∘ p)) b →
      ∀ q₂ ∈ tetrahedra p K ρ, a ⊆ q₂ → q₂.image (coord ∘ p) = b → q₂ ∈ A := by
    intro b hb
    induction hb with
    | refl =>
      intro q₂ hq₂ haq₂ heq
      rwa [(h.exists_unique_above ha (h.image_coord_mem hq.1)
        (Finset.image_subset_image haq)).unique ⟨hq₂.1, haq₂, heq⟩ ⟨hq.1, haq, rfl⟩]
    | @tail c d _ hcd ih =>
      intro q₂ hq₂ haq₂ heq
      obtain ⟨⟨hc, hsc, hcc⟩, ⟨hd, hsd, hdc⟩, hcap⟩ := hcd
      obtain ⟨b₁, ⟨hb₁, hab₁, hb₁c⟩, -⟩ := h.exists_unique_above ha hc hsc
      have hb₁t : b₁ ∈ tetrahedra p K ρ := ⟨hb₁, by
        rw [← Finset.card_image_of_injOn (h.injOn_coord hb₁), hb₁c, hcc]⟩
      refine hA b₁ hb₁t q₂ hq₂ hab₁ haq₂ ?_ (ih b₁ hb₁t hab₁ hb₁c)
      let u := b₁.filter fun v ↦ coord (p v) ∈ c ∩ d
      have hau : a ⊆ u := fun v hv ↦ Finset.mem_filter.2 ⟨hab₁ hv, Finset.mem_inter.2
        ⟨hsc (Finset.mem_image_of_mem _ hv), hsd (Finset.mem_image_of_mem _ hv)⟩⟩
      have huimg : u.image (coord ∘ p) = c ∩ d := by
        ext v
        simp only [u, Finset.mem_image, Finset.mem_filter, Function.comp_apply]
        refine ⟨?_, fun hv ↦ ?_⟩
        · rintro ⟨w, ⟨-, hw⟩, rfl⟩; exact hw
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1
            (hb₁c.symm ▸ (Finset.mem_inter.1 hv).1 : v ∈ b₁.image (coord ∘ p))
          exact ⟨w, ⟨hw, hv⟩, rfl⟩
      have hucard : u.card = 3 := by
        rw [← Finset.card_image_of_injOn ((h.injOn_coord hb₁).mono (Finset.filter_subset _ _)),
          huimg, hcap]
      have hu : u ∈ liftedFaces p K ρ :=
        down_closed hb₁ (Finset.filter_subset _ _) (Finset.card_pos.1 (by omega))
      obtain ⟨b₂, ⟨hb₂, hub₂, hb₂d⟩, -⟩ :=
        h.exists_unique_above hu hd (huimg ▸ Finset.inter_subset_right)
      obtain rfl : b₂ = q₂ := (h.exists_unique_above ha hd hsd).unique
        ⟨hb₂, hau.trans hub₂, hb₂d⟩ ⟨hq₂.1, haq₂, heq⟩
      refine le_antisymm ?_ (hucard ▸ Finset.card_le_card
        (Finset.subset_inter (Finset.filter_subset _ _) hub₂))
      rw [← Finset.card_image_of_injOn ((h.injOn_coord hb₁).mono Finset.inter_subset_left), ← hcap]
      refine Finset.card_le_card ((Finset.image_inter_subset _ _ _).trans ?_)
      rw [hb₁c, hb₂d]
  exact key _ (reflTransGen_adjAround h.finite_K hf hs hy hyU (h.image_coord_mem hq.1)
    (Finset.image_subset_image haq) (hcard q hq) (h.image_coord_mem hq'.1)
    (Finset.image_subset_image haq') (hcard q' hq')) q' hq' haq' rfl

/-- A set of lifted tetrahedra closed under sharing a triangle and under touching the same
component over the outside is empty or consists of all of them. -/
theorem eq_empty_or_eq_tetrahedra [PreconnectedSpace X] {A : Set (Finset X)}
    (hsub : A ⊆ tetrahedra p K ρ)
    (hshare : ∀ q ∈ tetrahedra p K ρ, ∀ q' ∈ tetrahedra p K ρ, (q ∩ q').card = 3 →
      q ∈ A → q' ∈ A)
    (htouch : ∀ q ∈ tetrahedra p K ρ, ∀ q' ∈ tetrahedra p K ρ, ∀ v ∈ q, ∀ v' ∈ q',
      p v ∈ outside K ρ → v' ∈ connectedComponentIn (p ⁻¹' outside K ρ) v → q ∈ A → q' ∈ A) :
    A = ∅ ∨ A = tetrahedra p K ρ := by
  rcases A.eq_empty_or_nonempty with hA | ⟨q₀, hq₀⟩
  · exact .inl hA
  refine .inr (hsub.antisymm fun q₁ hq₁ ↦ ?_)
  have hne : K.faces.Nonempty := ⟨_, h.image_coord_mem hq₁.1⟩
  let B := tetrahedra p K ρ \ A
  let P : Set (Finset X) → Set X := fun A ↦ {z | ∃ q ∈ A,
    (∃ s ∈ K.faces, ∃ σ, IsSimplexLift p ρ s σ ∧ (∃ y ∈ openFace s, σ y = z) ∧ s.image σ ⊆ q) ∨
      (p z ∈ outside K ρ ∧ ∃ v ∈ q, v ∈ connectedComponentIn (p ⁻¹' outside K ρ) z)}
  have hcover : ∀ z, z ∈ P A ∨ z ∈ P B := fun z ↦ by
    by_cases hz : p z ∈ outside K ρ
    · obtain ⟨q, hq, v, hv, hvz⟩ := h.exists_vertex_mem_component hne hz
      exact (em (q ∈ A)).imp (fun hqA ↦ ⟨q, hqA, .inr ⟨hz, v, hv, hvz⟩⟩)
        fun hqA ↦ ⟨q, ⟨hq, hqA⟩, .inr ⟨hz, v, hv, hvz⟩⟩
    · obtain ⟨s, hs, σ, hσ, hy⟩ := h.exists_lift_through
        (by_contra fun hzK ↦ hz (mem_outside_of_notMem hzK))
      obtain ⟨q, hq, hsq⟩ := h.exists_mem_tetrahedra ⟨s, hs, σ, hσ, rfl⟩
      exact (em (q ∈ A)).imp (fun hqA ↦ ⟨q, hqA, .inl ⟨s, hs, σ, hσ, hy, hsq⟩⟩)
        fun hqA ↦ ⟨q, ⟨hq, hqA⟩, .inl ⟨s, hs, σ, hσ, hy, hsq⟩⟩
  have hmix : ∀ {q q' : Finset X} {s : Finset E} {σ : E → X} {y : E} {z : X}, s ∈ K.faces →
      IsSimplexLift p ρ s σ → y ∈ openFace s → σ y = z → s.image σ ⊆ q → p z ∈ outside K ρ →
      ∀ v' ∈ q', v' ∈ connectedComponentIn (p ⁻¹' outside K ρ) z →
      ∃ v ∈ q, p v ∈ outside K ρ ∧ v' ∈ connectedComponentIn (p ⁻¹' outside K ρ) v ∧
        v ∈ connectedComponentIn (p ⁻¹' outside K ρ) v' := by
    intro q q' s σ y z hs hσ hy hyz hsq hzo v' _ hvz
    subst hyz
    obtain ⟨v, hv⟩ := SimplicialComplex.nonempty_of_mem_faces hs
    have hvc := h.vertex_mem_component hs hσ hy hzo hv
    refine ⟨_, hsq (Finset.mem_image_of_mem σ hv),
      (connectedComponentIn_subset _ _ hvc : σ v ∈ p ⁻¹' outside K ρ), ?_, ?_⟩
    · rwa [← connectedComponentIn_eq hvc]
    · rwa [← connectedComponentIn_eq hvz]
  have hdisj : ∀ z, z ∈ P A → z ∉ P B := by
    rintro z ⟨q, hq, hz⟩ ⟨q', ⟨hq', hq'A⟩, hz'⟩
    refine hq'A ?_
    rcases hz with ⟨s, hs, σ, hσ, ⟨y, hy, hyz⟩, hsq⟩ | ⟨hzo, v, hv, hvz⟩ <;>
      rcases hz' with ⟨s', hs', σ', hσ', ⟨y', hy', hyz'⟩, hsq'⟩ | ⟨hzo', v', hv', hvz'⟩
    · exact h.mem_of_superset_face (fun a ha b hb _ _ ↦ hshare a ha b hb)
        ⟨s, hs, σ, hσ, rfl⟩ (hsub hq) hq' hsq
        (h.carrier_unique hs' hs hσ' hσ hy' hy (hyz'.trans hyz.symm) ▸ hsq') hq
    · obtain ⟨v, hv, hvo, hvc, -⟩ := hmix hs hσ hy hyz hsq hzo' v' hv' hvz'
      exact htouch q (hsub hq) q' hq' v hv v' hv' hvo hvc hq
    · obtain ⟨v', hv', -, -, hvc⟩ := hmix hs' hσ' hy' hyz' hsq' hzo v hv hvz
      exact htouch q (hsub hq) q' hq' v hv v' hv'
        (connectedComponentIn_subset _ _ hvz : v ∈ p ⁻¹' outside K ρ) hvc hq
    · refine htouch q (hsub hq) q' hq' v hv v' hv'
        (connectedComponentIn_subset _ _ hvz : v ∈ p ⁻¹' outside K ρ) ?_ hq
      rwa [← connectedComponentIn_eq hvz]
  have hopen : ∀ A₁ A₂, (∀ z, z ∈ P A₁ → z ∉ P A₂) →
      (∀ q ∈ tetrahedra p K ρ, q ∈ A₁ ∨ q ∈ A₂) → IsOpen (P A₁) := by
    refine fun A₁ A₂ hd hc ↦ isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
    have h₁ : ∃ N ∈ 𝓝 z, ∀ w ∈ N, p w ∈ ρ '' K.space → w ∈ P A₁ := by
      by_cases hzK : p z ∈ ρ '' K.space
      · obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through hzK
        obtain ⟨W, hW, hWl⟩ := h.exists_nhds_lift_through hs hσ hy
        refine ⟨W, hW, fun w hw hwK ↦ ?_⟩
        obtain ⟨t, ht, -, τ, hτ, -, hst, y', hy', hy'w⟩ := hWl w hw hwK
        obtain ⟨q, hq, htq⟩ := h.exists_mem_tetrahedra ⟨t, ht, τ, hτ, rfl⟩
        refine ⟨q, (hc q hq).resolve_right fun hq₂ ↦ hd _ hz
          ⟨q, hq₂, .inl ⟨s, hs, σ, hσ, ⟨y, hy, rfl⟩, hst.trans htq⟩⟩,
          .inl ⟨t, ht, τ, hτ, ⟨y', hy', hy'w⟩, htq⟩⟩
      · exact ⟨p ⁻¹' (ρ '' K.space)ᶜ, h.isCoveringMap.continuous.continuousAt.preimage_mem_nhds
          (h.isCompact_image_space.isClosed.isOpen_compl.mem_nhds hzK),
          fun w hw hwK ↦ absurd hwK hw⟩
    have h₂ : ∃ N ∈ 𝓝 z, ∀ w ∈ N, p w ∈ outside K ρ → w ∈ P A₁ := by
      by_cases hzo : p z ∈ outside K ρ
      · obtain ⟨O, hO, hzO, hOD⟩ := mem_nhdsWithin.1 (h.component_mem_nhdsWithin
          (mem_connectedComponentIn (x := z) (F := p ⁻¹' outside K ρ) hzo))
        obtain ⟨q, hq, v, hv, hvz⟩ := h.exists_vertex_mem_component hne hzo
        refine ⟨O, hO.mem_nhds hzO, fun w hw hwo ↦ ⟨q, (hc q hq).resolve_right fun hq₂ ↦ hd _ hz
          ⟨q, hq₂, .inr ⟨hzo, v, hv, hvz⟩⟩, .inr ⟨hwo, v, hv, ?_⟩⟩⟩
        rwa [← connectedComponentIn_eq (hOD ⟨hw, hwo⟩)]
      · exact ⟨p ⁻¹' (outside K ρ)ᶜ, h.isCoveringMap.continuous.continuousAt.preimage_mem_nhds
          (h.isClosed_outside.isOpen_compl.mem_nhds hzo), fun w hw hwo ↦ absurd hwo hw⟩
    obtain ⟨N₁, hN₁, h₁⟩ := h₁
    obtain ⟨N₂, hN₂, h₂⟩ := h₂
    refine mem_of_superset (inter_mem hN₁ hN₂) fun w ⟨hw₁, hw₂⟩ ↦ ?_
    exact (em (p w ∈ ρ '' K.space)).elim (h₁ w hw₁) fun hwK ↦
      h₂ w hw₂ (mem_outside_of_notMem hwK)
  have hmem : ∀ A' : Set (Finset X), ∀ q ∈ A', q ∈ tetrahedra p K ρ → (P A').Nonempty := by
    intro A' q hqA hq
    obtain ⟨s, hs, σ, hσ, rfl⟩ := hq.1
    obtain ⟨y, hy⟩ := openFace_nonempty (SimplicialComplex.nonempty_of_mem_faces hs)
    exact ⟨σ y, _, hqA, .inl ⟨s, hs, σ, hσ, ⟨y, hy, rfl⟩, subset_rfl⟩⟩
  by_contra hq₁A
  obtain ⟨z, hz⟩ := hmem B q₁ ⟨hq₁, hq₁A⟩ hq₁
  have hclopen : IsClopen (P A) := by
    refine ⟨⟨?_⟩, hopen A B hdisj fun q hq ↦ (em (q ∈ A)).imp id fun hqA ↦ ⟨hq, hqA⟩⟩
    rw [show (P A)ᶜ = P B from Set.ext fun w ↦
      ⟨(hcover w).resolve_left, fun hw hwA ↦ hdisj w hwA hw⟩]
    exact hopen B A (fun w hwB hwA ↦ hdisj w hwA hwB) fun q hq ↦
      (em (q ∈ A)).elim .inr fun hqA ↦ .inl ⟨hq, hqA⟩
  exact hdisj z ((hclopen.eq_univ (hmem A q₀ hq₀ (hsub hq₀))) ▸ mem_univ z) hz

end IsCoveredPolyhedron

end Canon.SphereTheorem
