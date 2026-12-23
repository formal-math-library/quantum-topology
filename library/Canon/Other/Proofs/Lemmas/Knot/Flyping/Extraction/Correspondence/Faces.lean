import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsDrawing
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence.Graph
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Parts

/-!
# The white paths in the faces of a second frame

A surface made of the white faces of a second frame on the same link, cut by the first frame,
has its white part in both white surfaces. So in each white face of the second frame it holds the
chords drawn by the first white surface, and reaches the boundary of the face with one edge at
most.

## Main definitions

* `Canon.Flyping.FrameCells.facePaths`: the white edges in a face of the second frame.

## Main results

* `Canon.Flyping.FrameCells.IsDrawn.linked_facePaths`: the chords of the second system run there.
* `Canon.Flyping.FrameCells.card_facePaths_boundary`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Relation Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C₁ C₂ : Type} {F₁ : Frame C₁} {F₂ : Frame C₂} {S₁ : FrameCells F₁ E}
  {S₂ : FrameCells F₂ E} {R : Finset (Finset E)} {l : C₂ × Bool}

open Classical in
/-- The white edges of a cut in the part of a face of a second frame. -/
def facePaths (S₁ : FrameCells F₁ E) (S₂ : FrameCells F₂ E) (R : Finset (Finset E))
    (l : C₂ × Bool) : Finset (Finset E) :=
  (S₁.whiteGraph R).filter (· ∈ edges (surfacePart R (S₂.white l)))

/-- The membership in the paths of a face. -/
theorem mem_facePaths {e : Finset E} :
    e ∈ facePaths S₁ S₂ R l ↔ e ∈ S₁.whiteGraph R ∧ e ∈ edges (surfacePart R (S₂.white l)) := by
  classical exact mem_filter

/-- The paths of a face are white. -/
theorem facePaths_subset : facePaths S₁ S₂ R l ⊆ S₁.whiteGraph R :=
  fun _ he => (mem_facePaths.1 he).1

/-- An edge with an inner point in a face is in its part. -/
theorem mem_edges_part (hR : IsEmbedded R id)
    (hl : IsSurfaceRefinement (surfacePart R (S₂.white l)) (S₂.white l)) {e : Finset E}
    (he : e ∈ edges R) {z : E} (hz : z ∈ openFace e) {t : Finset E} (ht : t ∈ S₂.white l)
    (hzt : z ∈ convexHull ℝ (t : Set E)) : e ∈ edges (surfacePart R (S₂.white l)) := by
  obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 (hl.subset_space t ht hzt)
  obtain ⟨he2, s', hs', hes'⟩ := mem_edges.1 he
  exact mem_edges.2 ⟨he2, s, hs,
    hR.subset_of_mem_openFace hs' (surfacePart_subset hs) hes' subset_rfl hz hzs⟩

/-- The hull of an edge of the paths of a face lies in a white cell of each frame. -/
theorem exists_cells_of_mem_facePaths {e : Finset E} (he : e ∈ facePaths S₁ S₂ R l) :
    (∃ τ ∈ S₁.whiteTriangles, convexHull ℝ (e : Set E) ⊆ convexHull ℝ (τ : Set E)) ∧
      ∃ t ∈ S₂.white l, convexHull ℝ (e : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨heZ, hep⟩ := mem_facePaths.1 he
  obtain ⟨-, τ, hτ, heτ⟩ := mem_filter.1 heZ
  obtain ⟨-, s, hs, hes⟩ := mem_edges.1 hep
  obtain ⟨-, t, ht, hst⟩ := mem_surfacePart.1 hs
  exact ⟨⟨τ, hτ, convexHull_min heτ (convex_convexHull ℝ _)⟩, t, ht,
    (convexHull_mono (coe_subset.2 hes)).trans hst⟩

/-- A point of a vertical arc of the second frame on a white edge is one of its ends. -/
theorem mem_of_mem_axis (h : S₁.IsCut S₂.whiteTriangles R) {c : C₂} {ε : Finset E}
    (hε : ε ∈ chainEdges (S₂.axis c) (S₂.axisLength c)) {x : E} (hx : x ∈ openFace ε)
    {g : Finset E} (hg : g ∈ S₁.whiteGraph R) (hxg : x ∈ convexHull ℝ (g : Set E)) : x ∈ g := by
  obtain ⟨f, hfg, hf0, hxf⟩ := exists_mem_openFace hxg
  by_cases hfe : f = g
  · exfalso
    subst hfe
    obtain ⟨hgG, hgb⟩ := mem_sdiff.1 (whiteGraph_subset hg)
    obtain ⟨-, a, ha, -, -, hxa, -, -, -, -⟩ := h.exists_openFace hgG hgb hxf
    obtain ⟨hε2, τ, hτw, -, hετ⟩ := exists_white_of_mem_axis hε false
    have hsub := h.isTransverse.isEmbedded.subset_of_mem_openFace ha
      (mem_whiteTriangles.2 ⟨_, hτw⟩) subset_rfl hετ hxa (openFace_subset_convexHull _ hx)
    have := card_le_card hsub
    rw [h.isTransverse.isEmbedded.card_eq a ha] at this
    omega
  · have hlt := card_lt_card (hfg.ssubset_of_ne hfe)
    rw [(mem_edges.1 (whiteGraph_subset_edges hg)).1] at hlt
    obtain ⟨v, rfl⟩ := card_eq_one.1 (show f.card = 1 by have := hf0.card_pos; omega)
    rw [openFace_singleton, Set.mem_singleton_iff] at hxf
    exact hxf ▸ hfg (mem_singleton_self v)

/-- An inner point of a vertical arc of the second frame has mark zero in the first. -/
theorem axisMark_of_mem_axis (hT : S₁.IsTransverse S₂.whiteTriangles) (hred : F₂.IsReduced)
    (hlink : S₂.linkSet = S₁.linkSet) {c : C₂} {ε : Finset E}
    (hε : ε ∈ chainEdges (S₂.axis c) (S₂.axisLength c)) {x : E} (hx : x ∈ openFace ε) :
    S₁.axisMark x = 0 := by
  refine axisMark_eq_zero fun c' ε' hε' hx' => ?_
  obtain ⟨hε'2, τ, -, hτ, hετ⟩ := exists_white_of_mem_axis hε' false
  obtain ⟨hε2, t, htw, -, hεt⟩ := exists_white_of_mem_axis hε false
  have := (hT.transversal t (mem_whiteTriangles.2 ⟨_, htw⟩) τ hτ ε hεt ε' hετ x hx hx'
    (hlink ▸ notMem_linkSet_of_mem_axis hred hε hx)).1
  omega

/-- A white edge is inside the part of a face, when it is in it. -/
theorem mem_interior_of_mem_facePaths (h : S₁.IsCut S₂.whiteTriangles R)
    (hl : IsSurfaceRefinement (surfacePart R (S₂.white l)) (S₂.white l))
    (hlink : S₂.linkSet = S₁.linkSet) {e : Finset E} (he : e ∈ facePaths S₁ S₂ R l) :
    e ∈ interior (surfacePart R (S₂.white l)) := by
  obtain ⟨heZ, hep⟩ := mem_facePaths.1 he
  refine mem_sdiff.2 ⟨hep, fun hb => ?_⟩
  obtain ⟨f, hf, hef⟩ := hl.boundary_exists_superset e hb
  obtain ⟨hgG, hgb⟩ := mem_sdiff.1 (whiteGraph_subset heZ)
  obtain ⟨m, hm⟩ := openFace_nonempty (s := e)
    (card_pos.1 (by rw [(mem_edges.1 hep).1]; norm_num))
  obtain ⟨hml, a, ha, -, -, hma, -, -, -, -⟩ := h.exists_openFace hgG hgb hm
  have hmf := hef (openFace_subset_convexHull _ hm)
  rcases (mem_boundary_white l f).1 hf with ⟨k, -, hk⟩ | ⟨k, -, hk⟩
  · obtain ⟨hf2, τ, hτw, -, hfτ⟩ := exists_white_of_mem_axis hk false
    have := card_le_card (h.isTransverse.isEmbedded.subset_of_mem_openFace ha
      (mem_whiteTriangles.2 ⟨_, hτw⟩) subset_rfl hfτ hma hmf)
    rw [h.isTransverse.isEmbedded.card_eq a ha] at this
    omega
  · exact hml (hlink ▸ Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2 ⟨f, hk, hmf⟩⟩)

variable {M₁ : Marks F₁}

/-- **At the boundary of a face** its paths have one edge at most. -/
theorem card_facePaths_boundary {R₂ : Finset (Finset E)} (h : S₁.IsCut S₂.whiteTriangles R)
    (h₂ : S₂.IsCut S₁.whiteTriangles R₂) (hred₂ : F₂.IsReduced)
    (Tr₁ : S₁.Trace S₂.whiteTriangles M₁)
    (hl : IsSurfaceRefinement (surfacePart R (S₂.white l)) (S₂.white l))
    (hlink : S₂.linkSet = S₁.linkSet) {v : E}
    (hv : v ∈ vertices (boundary (surfacePart R (S₂.white l)))) :
    ((facePaths S₁ S₂ R l).filter (v ∈ ·)).card ≤ 1 := by
  classical
  rcases ((facePaths S₁ S₂ R l).filter (v ∈ ·)).eq_empty_or_nonempty with h0 | ⟨e, he⟩
  · simp [h0]
  obtain ⟨he, hve⟩ := mem_filter.1 he
  by_cases hvl : v ∈ S₁.linkSet
  · obtain ⟨p, rfl⟩ := h.exists_end_of_mem_linkSet Tr₁ (facePaths_subset he) hve hvl
    exact (card_le_card (filter_subset_filter _ facePaths_subset)).trans
      (h.card_whiteGraph_end Tr₁ p).le
  -- the point is inside an edge of a vertical arc
  obtain ⟨b, hb, hvb⟩ := mem_vertices.1 hv
  obtain ⟨f, hf, hbf⟩ := hl.boundary_exists_superset b hb
  have hvf := hbf (subset_convexHull ℝ _ hvb)
  obtain ⟨⟨τ, hτ, heτ⟩, -⟩ := exists_cells_of_mem_facePaths he
  have hvτ := heτ (subset_convexHull ℝ _ hve)
  obtain ⟨k, hkl, hk⟩ : ∃ k, EqvGen (fun a b => F₂.whiteNext a = b) k l ∧
      f ∈ chainEdges (S₂.axis k.1) (S₂.axisLength k.1) := by
    rcases (mem_boundary_white l f).1 hf with hk | ⟨k, -, hk⟩
    · exact hk
    · exact absurd (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2 ⟨f, hk, hvf⟩⟩) (hlink ▸ hvl)
  obtain ⟨g, hgf, hg0, hvg⟩ := exists_mem_openFace hvf
  obtain ⟨hf2, t, htw, htt, hft⟩ := exists_white_of_mem_axis hk false
  obtain rfl : g = f := by
    by_contra hne
    obtain ⟨a, haτ, -, hva⟩ := exists_mem_openFace hvτ
    have h5 := (h₂.isTransverse.transversal τ hτ t htt a haτ g (hgf.trans hft) v hva hvg
      (hlink ▸ hvl)).1
    have := card_lt_card (hgf.ssubset_of_ne hne)
    have := card_le_card haτ
    rw [h₂.isTransverse.isEmbedded.card_eq τ hτ] at this
    omega
  obtain ⟨g₀, hg₀⟩ := card_eq_one.1 ((h₂.card_axis hred₂ hk hvg ⟨τ, hτ, hvτ⟩).2.2 k.2).1
  obtain ⟨hg₀W, hvg₀⟩ := mem_filter.1 (hg₀ ▸ mem_singleton_self g₀)
  obtain ⟨q₀, hq₀⟩ := card_eq_one.1 (show (g₀.erase v).card = 1 by
    rw [card_erase_of_mem hvg₀, (mem_edges.1 (whiteEdges_subset_edges _ hg₀W)).1])
  have hg₀eq : g₀ = {v, q₀} := by rw [← insert_erase hvg₀, hq₀]
  have hvR₂ : v ∈ vertices R₂ := by
    obtain ⟨-, s, hs, hgs⟩ := mem_edges.1 (whiteEdges_subset_edges _ hg₀W)
    exact mem_vertices.2 ⟨s, hs, hgs hvg₀⟩
  -- so each edge there starts in one direction
  have hdir : ∀ d ∈ facePaths S₁ S₂ R l, v ∈ d →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, v + ε • (q₀ - v) ∈ openFace d := by
    intro d hd hvd
    have hd' := facePaths_subset hd
    obtain ⟨hd2, -⟩ := mem_edges.1 (whiteGraph_subset_edges hd')
    obtain ⟨q, hq⟩ := card_eq_one.1 (show (d.erase v).card = 1 by
      rw [card_erase_of_mem hvd, hd2])
    have hdeq : d = {v, q} := by rw [← insert_erase hvd, hq]
    have hvq : v ≠ q := fun e => by
      have : q ∈ d.erase v := hq ▸ mem_singleton_self q
      exact (mem_erase.1 this).1 e.symm
    obtain ⟨⟨τ', hτ', hdτ'⟩, t', ht', hdt'⟩ := exists_cells_of_mem_facePaths hd
    have hcov : segment ℝ v q ⊆ ⋃ g ∈ S₂.whiteEdges R₂ k, convexHull ℝ (g : Set E) := by
      refine h₂.segment_subset_whiteEdges hvq fun z hz => ?_
      have hzo : z ∈ openFace d := by
        rw [openSegment_eq_image'] at hz
        obtain ⟨θ, hθ, rfl⟩ := hz
        exact hdeq ▸ add_smul_mem_openFace_pair hvq hθ.1 hθ.2
      exact ⟨hlink ▸ h.notMem_linkSet (whiteGraph_subset_edges hd')
          (mem_sdiff.1 (whiteGraph_subset hd')).2 hzo,
        ⟨τ', hτ', hdτ' (openFace_subset_convexHull _ hzo)⟩, t', (white_eq (S := S₂) hkl).symm ▸ ht',
        hdt' (openFace_subset_convexHull _ hzo)⟩
    obtain ⟨ε, hεm, hε0, hε1⟩ := ((eventually_nhdsGT_add_smul
      (h₂.refinement.isEmbedded.eventually_mem_face hvR₂) (q - v)).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    obtain ⟨g, hg, hzg⟩ := Set.mem_iUnion₂.1 (hcov
      ((convex_segment v q).add_smul_sub_mem (left_mem_segment ℝ v q) (right_mem_segment ℝ v q)
        ⟨hε0.le, hε1.le⟩))
    obtain ⟨-, s, hs, hgs⟩ := mem_edges.1 (whiteEdges_subset_edges _ hg)
    obtain rfl : g = g₀ :=
      mem_singleton.1 (hg₀ ▸ mem_filter.2 ⟨hg, hεm s hs g hgs hzg⟩)
    rw [hg₀eq, coe_pair, convexHull_pair, segment_eq_image'] at hzg
    obtain ⟨θ, hθ, hθeq⟩ := hzg
    have hθeq : θ • (q₀ - v) = ε • (q - v) := add_left_cancel hθeq
    have hθ0 : 0 < θ := hθ.1.lt_of_ne fun h0 => by
      rw [← h0, zero_smul] at hθeq
      exact hvq (sub_eq_zero.1 ((smul_eq_zero.1 hθeq.symm).resolve_left hε0.ne')).symm
    filter_upwards [Ioo_mem_nhdsGT (div_pos hθ0 hε0)] with r hr
    have : r • (q₀ - v) = (r / θ * ε) • (q - v) := by
      rw [← smul_smul, ← hθeq, smul_smul, div_mul_cancel₀ _ hθ0.ne']
    rw [this, hdeq]
    refine add_smul_mem_openFace_pair hvq (mul_pos (div_pos hr.1 hθ0) hε0) ?_
    calc r / θ * ε < θ / ε / θ * ε :=
          mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hr.2 hθ0) hε0
      _ = 1 := by field_simp
  refine card_le_one.2 fun d₁ hd₁ d₂ hd₂ => ?_
  obtain ⟨hd₁, hv₁⟩ := mem_filter.1 hd₁
  obtain ⟨hd₂, hv₂⟩ := mem_filter.1 hd₂
  exact h.refinement.isEmbedded.eq_of_germ (whiteGraph_subset_edges (facePaths_subset hd₁))
    (whiteGraph_subset_edges (facePaths_subset hd₂)) (hdir d₁ hd₁ hv₁)
    ((hdir d₂ hd₂ hv₂).mono fun _ h => openFace_subset_convexHull _ h)

namespace IsDrawn

variable {R₂ : Finset (Finset E)} {A₂ : ArcSystem F₂} {Tr₂ : S₂.Trace S₁.whiteTriangles A₂.toMarks}
  {node : A₂.FaceItem → E} (hA : S₂.IsDrawn R₂ A₂ Tr₂ node)
  (h : S₁.IsCut S₂.whiteTriangles R)
  (hparts : ∀ l, IsSurfaceRefinement (surfacePart R (S₂.white l)) (S₂.white l))
  (hlink : S₂.linkSet = S₁.linkSet) (hred₂ : F₂.IsReduced)

include hA h hlink in
/-- An item on a white edge is one of its ends. -/
theorem node_mem_of_mem_hull (i : A₂.FaceItem) {g : Finset E} (hg : g ∈ S₁.whiteGraph R)
    (hig : node i ∈ convexHull ℝ (g : Set E)) : node i ∈ g := by
  rcases i with p | v
  · obtain ⟨f, hfg, hf0, hxf⟩ := exists_mem_openFace hig
    by_cases hfe : f = g
    · subst hfe
      refine absurd ?_ (h.notMem_linkSet (whiteGraph_subset_edges hg)
        (mem_sdiff.1 (whiteGraph_subset hg)).2 hxf)
      rw [hA.node_end, ← hlink]
      exact Tr₂.rim_mem_linkSet (Tr₂.endPlace_mem p).2.le
    · have hlt := card_lt_card (hfg.ssubset_of_ne hfe)
      rw [(mem_edges.1 (whiteGraph_subset_edges hg)).1] at hlt
      obtain ⟨v, rfl⟩ := card_eq_one.1 (show f.card = 1 by have := hf0.card_pos; omega)
      rw [openFace_singleton, Set.mem_singleton_iff] at hxf
      exact hxf ▸ hfg (mem_singleton_self v)
  · obtain ⟨ε, hε, hx, -⟩ := hA.exists_axis v
    exact mem_of_mem_axis h hε hx hg hig

include hA h hparts hlink in
/-- A white edge of the second system lies on the paths of its face. -/
theorem subset_facePaths {l : C₂ × Bool} {e : Finset E} (he : e ∈ S₂.whiteEdges R₂ l) :
    convexHull ℝ (e : Set E) ⊆ ⋃ g ∈ facePaths S₁ S₂ R l, convexHull ℝ (g : Set E) := by
  classical
  obtain ⟨-, t, ht, het⟩ := mem_filter.1 he
  obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 (whiteEdges_subset_edges l he)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
  rw [coe_pair, convexHull_pair]
  refine segment_subset_edgeSpace hab (vertices R).finite_toSet ?_
  rintro z ⟨hz, hv⟩
  have hzo : z ∈ openFace ({a, b} : Finset E) := by
    rw [openSegment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    exact add_smul_mem_openFace_pair hab hθ.1 hθ.2
  have hzl : z ∉ S₁.linkSet := hlink ▸ hA.isCut.notMem_linkSet (whiteEdges_subset_edges l he)
    (mem_sdiff.1 (whiteEdges_subset l he)).2 hzo
  obtain ⟨τ, hτ, hsτ⟩ := hA.isCut.refinement.exists_superset s hs
  obtain ⟨k, hk⟩ := mem_whiteTriangles.1 hτ
  have hzt := convexHull_min het (convex_convexHull ℝ _) (openFace_subset_convexHull _ hzo)
  obtain ⟨g, hg, hzg, -⟩ := h.exists_whiteEdge_of_mem (fun hv' => hv (mem_coe.2 hv')) hzl
    ⟨t, mem_whiteTriangles.2 ⟨l, ht⟩, hzt⟩ hk
    (hsτ (convexHull_mono (coe_subset.2 hes) (openFace_subset_convexHull _ hzo)))
  exact Set.mem_biUnion (mem_facePaths.2 ⟨whiteEdges_subset_whiteGraph k hg,
    mem_edges_part h.refinement.isEmbedded (hparts l) (whiteEdges_subset_edges k hg) hzg ht hzt⟩)
    (openFace_subset_convexHull _ hzg)

include hA h hparts hlink hred₂ in
/-- **The chords of the second system run in the paths of their faces.** -/
theorem linked_facePaths (i : A₂.FaceItem) :
    (∃ g ∈ facePaths S₁ S₂ R (A₂.faceCorner i), node i ∈ g) ∧
    ReflTransGen (EdgeLinked (facePaths S₁ S₂ R (A₂.faceCorner i))) (node i)
      (node (A₂.faceMate i)) := by
  classical
  set l := A₂.faceCorner i
  set B := facePaths S₁ S₂ R l
  have hB : B ⊆ edges R := facePaths_subset.trans whiteGraph_subset_edges
  obtain ⟨e₀, he₀⟩ := card_eq_one.1 (hA.card_at_node hred₂ hA.isCut i)
  obtain ⟨he₀W, hie₀⟩ := mem_filter.1 (he₀ ▸ mem_singleton_self e₀)
  obtain ⟨g₀, hg₀, hig₀⟩ :=
    Set.mem_iUnion₂.1 (hA.subset_facePaths h hparts hlink he₀W (subset_convexHull ℝ _ hie₀))
  have hig₀' := hA.node_mem_of_mem_hull h hlink i (facePaths_subset hg₀) hig₀
  refine ⟨⟨g₀, hg₀, hig₀'⟩, ?_⟩
  suffices key : ∀ u, ReflTransGen (EdgeLinked (S₂.whiteEdges R₂ l)) (node i) u →
      ∃ g ∈ B, u ∈ convexHull ℝ (g : Set E) ∧ ∀ w ∈ g, ReflTransGen (EdgeLinked B) (node i) w by
    obtain ⟨g, hg, hmg, hlk⟩ := key _ (hA.chord i)
    exact hlk _ (hA.node_mem_of_mem_hull h hlink _ (facePaths_subset hg) hmg)
  intro u hu
  induction hu with
  | refl => exact ⟨g₀, hg₀, hig₀, fun w hw => .single ⟨g₀, hg₀, hig₀', hw⟩⟩
  | @tail x y _ hxy ih =>
    obtain ⟨e, he, hxe, hye⟩ := hxy
    obtain ⟨g, hg, hxg, hlk⟩ := ih
    have hcov := hA.subset_facePaths h hparts hlink he
    obtain ⟨g', hg', hyg'⟩ := Set.mem_iUnion₂.1 (hcov (subset_convexHull ℝ _ hye))
    obtain ⟨v, hv⟩ : g.Nonempty := card_pos.1 (by rw [(mem_edges.1 (hB hg)).1]; norm_num)
    exact ⟨g', hg', hyg', fun w hw => (hlk v hv).trans
      (h.refinement.isEmbedded.linked_of_preconnected hB (convex_convexHull ℝ _).isPreconnected
        hcov hg hg' (subset_convexHull ℝ _ hxe) (subset_convexHull ℝ _ hye) hxg hyg' hv hw)⟩

end IsDrawn

end Canon.Flyping.FrameCells
