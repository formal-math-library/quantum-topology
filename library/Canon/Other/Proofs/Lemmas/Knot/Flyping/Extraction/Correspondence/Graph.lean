import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsPosition
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.WhiteSurface
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.ConnectedEdges
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Germ

/-!
# The white part of the graph of a cut surface

The white part of the graph of a cut surface is made of paths from endpoint to endpoint and of
circles, two edges meeting at each other vertex. It contains the white part of any other cut of
the same surface, so a drawn system of arcs runs in it.

## Main definitions

* `Canon.Flyping.FrameCells.whiteGraph`: the edges in white faces.
* `Canon.Flyping.FrameCells.axisMark`: one on the vertical arcs.
* `Canon.Flyping.FrameCells.IsDrawn`: a system of arcs drawn by a transverse surface.

## Main results

* `Canon.Flyping.FrameCells.IsCut.segment_subset_whiteEdges`
* `Canon.Flyping.FrameCells.IsCut.card_whiteGraph_le`
* `Canon.Flyping.FrameCells.IsDrawn.linked_chord`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Relation

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C : Type} {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)}
  {M : Marks F}

open Classical in
/-- The edges of the graph in white faces. -/
def whiteGraph (S : FrameCells F E) (R : Finset (Finset E)) : Finset (Finset E) :=
  (S.cutGraph R \ boundary R).filter fun e : Finset E =>
    ∃ τ ∈ S.whiteTriangles, (e : Set E) ⊆ convexHull ℝ (τ : Set E)

open Classical in
/-- One at the inner points of the vertical arcs, zero elsewhere. -/
def axisMark (S : FrameCells F E) (x : E) : ZMod 2 :=
  if ∃ c, ∃ ε ∈ chainEdges (S.axis c) (S.axisLength c), x ∈ openFace ε then 1 else 0

/-- An edge is in the white part when it is in the part of some corner. -/
theorem mem_whiteGraph {e : Finset E} : e ∈ S.whiteGraph R ↔ ∃ k, e ∈ S.whiteEdges R k := by
  simp only [whiteGraph, whiteEdges, mem_filter, mem_whiteTriangles]
  grind

/-- The edges of a white face are in the white part. -/
theorem whiteEdges_subset_whiteGraph (k : C × Bool) :
    S.whiteEdges R k ⊆ S.whiteGraph R :=
  fun _ he => mem_whiteGraph.2 ⟨k, he⟩

/-- The white part consists of inner edges. -/
theorem whiteGraph_subset : S.whiteGraph R ⊆ S.cutGraph R \ boundary R :=
  fun _ he => let ⟨k, hk⟩ := mem_whiteGraph.1 he; whiteEdges_subset k hk

/-- The white part consists of edges. -/
theorem whiteGraph_subset_edges : S.whiteGraph R ⊆ edges R := fun _ he =>
  ((mem_cutGraph.1 (mem_sdiff.1 (whiteGraph_subset he)).1).resolve_left
    (mem_sdiff.1 (whiteGraph_subset he)).2).1

/-- An edge of a face is an edge. -/
theorem whiteEdges_subset_edges (k : C × Bool) : S.whiteEdges R k ⊆ edges R :=
  (whiteEdges_subset_whiteGraph k).trans whiteGraph_subset_edges

/-- An inner point of a vertical arc has mark one. -/
theorem axisMark_of_mem_axisPoints {c : C} {x : E} (hx : x ∈ S.axisPoints R c) :
    S.axisMark x = 1 := by
  classical exact if_pos ⟨c, (mem_filter.1 hx).2⟩

/-- Off the vertical arcs the mark is zero. -/
theorem axisMark_eq_zero {x : E}
    (hx : ∀ c, ∀ ε ∈ chainEdges (S.axis c) (S.axisLength c), x ∉ openFace ε) :
    S.axisMark x = 0 := by
  classical exact if_neg fun ⟨c, ε, hε, h⟩ => hx c ε hε h

/-- An edge at a vertical arc in the white part is the one of one of the corners there. -/
theorem exists_eq_axisEdge {c : C} {ε : Finset E}
    (hε : ε ∈ chainEdges (S.axis c) (S.axisLength c)) {x : E} (hx : x ∈ openFace ε) {e : Finset E}
    (he : e ∈ S.whiteGraph R) (hxe : x ∈ e) : ∃ b, e ∈ S.whiteEdges R (c, b) := by
  classical
  obtain ⟨k, hk⟩ := mem_whiteGraph.1 he
  obtain ⟨b, hb⟩ := (eqvGen_axis hε hx hxe k).1 hk
  exact ⟨b, whiteEdges_eq hb ▸ hk⟩

namespace IsCut

variable (h : S.IsCut T R)

include h in
/-- An inner point of the common part that is no vertex lies inside a white edge. -/
theorem exists_whiteEdge_of_mem {z : E} (hv : z ∉ vertices R) (hlink : z ∉ S.linkSet)
    (hzT : ∃ t ∈ T, z ∈ convexHull ℝ (t : Set E)) {k : C × Bool} {τ : Finset E}
    (hτ : τ ∈ S.white k) (hzτ : z ∈ convexHull ℝ (τ : Set E)) :
    ∃ g ∈ S.whiteEdges R k, z ∈ openFace g ∧ (g : Set E) ⊆ convexHull ℝ (τ : Set E) := by
  classical
  obtain ⟨t, ht, hzt⟩ := hzT
  obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 (h.refinement.subset_space t ht hzt)
  obtain ⟨g, hgs, hg0, hzg⟩ := exists_mem_openFace hzs
  have hτ' : τ ∈ S.triangles := (S.mem_triangles τ).2 (.inl ⟨k, hτ⟩)
  have hgτ : (g : Set E) ⊆ convexHull ℝ (τ : Set E) :=
    h.subset_of_mem hs hgs hzg hτ' subset_rfl hzτ
  have hle := card_le_card hgs
  rw [h.refinement.isEmbedded.card_eq s hs] at hle
  have h1 : g.card ≠ 1 := fun h1 => by
    obtain ⟨v, rfl⟩ := card_eq_one.1 h1
    rw [openFace_singleton, Set.mem_singleton_iff] at hzg
    exact hv (hzg ▸ mem_vertices.2 ⟨s, hs, hgs (mem_singleton_self v)⟩)
  have h3 : g.card ≠ 3 := fun h3 => h.not_subset_convexHull hs hτ'
    (eq_of_subset_of_card_le hgs (by rw [h3, h.refinement.isEmbedded.card_eq s hs]) ▸ hgτ)
  have := hg0.card_pos
  have hgE : g ∈ edges R := mem_edges.2 ⟨by omega, s, hs, hgs⟩
  have hgb : g ∉ boundary R := fun hb => hlink (h.boundary_space ▸
    Set.mem_biUnion hb (openFace_subset_convexHull _ hzg))
  exact ⟨g, mem_filter.2 ⟨mem_sdiff.2 ⟨mem_cutGraph.2 (.inr ⟨hgE, τ, hτ', hgτ⟩), hgb⟩, τ, hτ, hgτ⟩,
    hzg, hgτ⟩

include h in
/-- **Covering.** A segment of the surface in a white face, off the link inside, lies on the white
edges of that face. -/
theorem segment_subset_whiteEdges {a b : E} (hab : a ≠ b) {k : C × Bool}
    (hT : ∀ z ∈ openSegment ℝ a b, z ∉ S.linkSet ∧ (∃ t ∈ T, z ∈ convexHull ℝ (t : Set E)) ∧
      ∃ τ ∈ S.white k, z ∈ convexHull ℝ (τ : Set E)) :
    segment ℝ a b ⊆ ⋃ e ∈ S.whiteEdges R k, convexHull ℝ (e : Set E) := by
  refine segment_subset_edgeSpace hab (vertices R).finite_toSet ?_
  rintro z ⟨hz, hv⟩
  obtain ⟨hlink, hzT, τ, hτ, hzτ⟩ := hT z hz
  obtain ⟨g, hg, hzg, -⟩ :=
    h.exists_whiteEdge_of_mem (fun hv' => hv (mem_coe.2 hv')) hlink hzT hτ hzτ
  exact Set.mem_biUnion hg (openFace_subset_convexHull _ hzg)

include h in
/-- On the link the white part has only endpoints. -/
theorem exists_end_of_mem_linkSet (Tr : S.Trace T M) {e : Finset E} (he : e ∈ S.whiteGraph R)
    {x : E} (hxe : x ∈ e) (hx : x ∈ S.linkSet) : ∃ p, Tr.rim p.1 (Tr.endPlace p) = x := by
  classical
  obtain ⟨k, hk⟩ := mem_whiteGraph.1 he
  obtain ⟨heG, heb⟩ := mem_sdiff.1 (whiteGraph_subset he)
  by_contra! hp
  by_cases hl : ∃ l, Tr.rim l.1 (Tr.letterPlace l) = x
  · obtain ⟨l, rfl⟩ := hl
    obtain ⟨-, -, d, hd, -, huniq⟩ := h.card_letter Tr l
    exact disjoint_left.1 (h.disjoint_whiteEdges_blackEdges k l.1) hk
      (huniq e heG hxe heb ▸ hd)
  · push Not at hl
    exact heb ((h.card_plain Tr (mem_vertices.2 ⟨e, heG, hxe⟩) hx hp hl).2 e heG hxe)

include h in
/-- At an endpoint the white part has one edge. -/
theorem card_whiteGraph_end (Tr : S.Trace T M) (p : M.Endpoint) :
    ((S.whiteGraph R).filter (Tr.rim p.1 (Tr.endPlace p) ∈ ·)).card = 1 := by
  classical
  obtain ⟨-, -, d, hd, hxd, huniq⟩ := h.card_end Tr p
  refine card_eq_one.2 ⟨d, eq_singleton_iff_unique_mem.2
    ⟨mem_filter.2 ⟨whiteEdges_subset_whiteGraph _ hd, hxd⟩, fun e he => ?_⟩⟩
  obtain ⟨he, hxe⟩ := mem_filter.1 he
  obtain ⟨heG, heb⟩ := mem_sdiff.1 (whiteGraph_subset he)
  exact huniq e heG hxe heb

include h in
/-- A point of an edge is in the surface. -/
theorem exists_triangle_of_edge {e : Finset E} (he : e ∈ S.whiteGraph R) {x : E} (hxe : x ∈ e) :
    ∃ t ∈ T, x ∈ convexHull ℝ (t : Set E) :=
  h.exists_mem_of_mem_edge (whiteGraph_subset_edges he) hxe

include h in
/-- **At an event** the white part has two edges, one in each corner. -/
theorem card_whiteGraph_axis (hred : F.IsReduced) {c : C} {ε : Finset E}
    (hε : ε ∈ chainEdges (S.axis c) (S.axisLength c)) {x : E} (hx : x ∈ openFace ε)
    (hmem : ∃ t ∈ T, x ∈ convexHull ℝ (t : Set E)) :
    ((S.whiteGraph R).filter (x ∈ ·)).card = 2 := by
  classical
  obtain ⟨hlink, -, hW⟩ := h.card_axis hred hε hx hmem
  choose e he using fun b => card_eq_one.1 (hW b).1
  have heb : ∀ b, e b ∈ S.whiteEdges R (c, b) ∧ x ∈ e b := fun b =>
    mem_filter.1 (he b ▸ mem_singleton_self (e b))
  have hne : e false ≠ e true := fun heq => (hred (c, false)).2 (by
    simpa using h.eqvGen_of_mem_whiteEdges (heb false).1 (heq ▸ (heb true).1))
  refine card_eq_two.2 ⟨e false, e true, hne, ?_⟩
  ext g
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hg, hxg⟩
    obtain ⟨b, hb⟩ := exists_eq_axisEdge hε hx hg hxg
    have : g = e b := mem_singleton.1 (he b ▸ mem_filter.2 ⟨hb, hxg⟩)
    cases b <;> simp [this]
  · rintro (rfl | rfl) <;> exact ⟨whiteEdges_subset_whiteGraph _ (heb _).1, (heb _).2⟩

include h in
/-- Off the link and the vertical arcs the white part has two edges or none. -/
theorem card_whiteGraph_inner {e : Finset E} (he : e ∈ S.whiteGraph R) {x : E} (hxe : x ∈ e)
    (hlink : x ∉ S.linkSet)
    (hax : ∀ c, ∀ ε ∈ chainEdges (S.axis c) (S.axisLength c), x ∉ openFace ε) :
    (S.whiteGraph R).filter (x ∈ ·) = (S.cutGraph R).filter (x ∈ ·) ∧
      ((S.whiteGraph R).filter (x ∈ ·)).card = 2 := by
  classical
  obtain ⟨heG, -⟩ := mem_sdiff.1 (whiteGraph_subset he)
  obtain ⟨k, hk⟩ := mem_whiteGraph.1 he
  obtain ⟨htwo, hsame⟩ := h.card_inner (mem_vertices.2 ⟨e, heG, hxe⟩) hlink hax
  have heq : (S.whiteGraph R).filter (x ∈ ·) = (S.cutGraph R).filter (x ∈ ·) := by
    ext g
    simp only [mem_filter]
    exact ⟨fun hg => ⟨(mem_sdiff.1 (whiteGraph_subset hg.1)).1, hg.2⟩, fun hg =>
      ⟨whiteEdges_subset_whiteGraph k ((hsame e heG g hg.1 hxe hg.2 k).1 hk), hg.2⟩⟩
  exact ⟨heq, heq ▸ htwo⟩

include h in
/-- **The white part is made of paths and circles.** -/
theorem card_whiteGraph_le (hred : F.IsReduced) (Tr : S.Trace T M) (x : E) :
    ((S.whiteGraph R).filter (x ∈ ·)).card ≤ 2 := by
  classical
  rcases ((S.whiteGraph R).filter (x ∈ ·)).eq_empty_or_nonempty with h0 | ⟨e, he⟩
  · simp [h0]
  obtain ⟨he, hxe⟩ := mem_filter.1 he
  by_cases hlink : x ∈ S.linkSet
  · obtain ⟨p, rfl⟩ := h.exists_end_of_mem_linkSet Tr he hxe hlink
    rw [h.card_whiteGraph_end Tr p]
    norm_num
  by_cases hax : ∃ c, ∃ ε ∈ chainEdges (S.axis c) (S.axisLength c), x ∈ openFace ε
  · obtain ⟨c, ε, hε, hx⟩ := hax
    exact (h.card_whiteGraph_axis hred hε hx (h.exists_triangle_of_edge he hxe)).le
  · push Not at hax
    exact (h.card_whiteGraph_inner he hxe hlink hax).2.le

end IsCut

/-- A system of arcs drawn by a cut transverse surface: the points of endpoints, the points of
events on the vertical arcs counted from the over end, and chords in the white faces. -/
structure IsDrawn (S : FrameCells F E) {T : Finset (Finset E)} (R : Finset (Finset E))
    (A : ArcSystem F) (Tr : S.Trace T A.toMarks) (node : A.FaceItem → E) : Prop where
  isCut : S.IsCut T R
  node_end : ∀ p, node (.inl p) = Tr.rim p.1 (Tr.endPlace p)
  node_mem : ∀ v : A.Event, node (.inr v) ∈ S.axisPoints R v.1.1
  node_flip : ∀ v, node (.inr (A.eventFlip v)) = node (.inr v)
  node_mono : ∀ k : C × Bool, StrictMono fun i => S.axisPlace k.1 (node (.inr ⟨k, i⟩))
  chord : ∀ i, ReflTransGen (EdgeLinked (S.whiteEdges R (A.faceCorner i)))
    (node i) (node (A.faceMate i))

namespace IsDrawn

variable {A : ArcSystem F} {Tr : S.Trace T A.toMarks} {node : A.FaceItem → E}
  {R₀ : Finset (Finset E)} (hA : S.IsDrawn R₀ A Tr node) (h : S.IsCut T R)

include hA in
/-- An event is on its vertical arc and in the surface. -/
theorem exists_axis (v : A.Event) : ∃ ε ∈ chainEdges (S.axis v.1.1) (S.axisLength v.1.1),
    node (.inr v) ∈ openFace ε ∧ ∃ t ∈ T, node (.inr v) ∈ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨hv, ε, hε, hx⟩ := mem_filter.1 (hA.node_mem v)
  obtain ⟨d, hd, hxd⟩ := mem_vertices.1 hv
  refine ⟨ε, hε, hx, hA.isCut.exists_mem_of_mem_edge ?_ hxd⟩
  rcases mem_cutGraph.1 (mem_hanging.1 hd).1 with hb | hb
  exacts [boundary_subset_edges hb, hb.1]

open Classical in
include hA in
/-- At each item there is one white edge in its face. -/
theorem card_at_node (hred : F.IsReduced) {R : Finset (Finset E)} (h : S.IsCut T R)
    (i : A.FaceItem) : ((S.whiteEdges R (A.faceCorner i)).filter (node i ∈ ·)).card = 1 := by
  rcases i with p | v
  · rw [hA.node_end]
    obtain ⟨-, -, d, hd, hxd, huniq⟩ := h.card_end Tr p
    refine card_eq_one.2 ⟨d, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hd, hxd⟩, fun e he => ?_⟩⟩
    obtain ⟨he, hxe⟩ := mem_filter.1 he
    obtain ⟨heG, heb⟩ := mem_sdiff.1 (whiteEdges_subset _ he)
    exact huniq e heG hxe heb
  · obtain ⟨ε, hε, hx, hmem⟩ := hA.exists_axis v
    exact ((h.card_axis hred hε hx hmem).2.2 v.1.2).1

include hA in
/-- The items are vertices of every cut. -/
theorem node_mem_vertices (hred : F.IsReduced) {R : Finset (Finset E)} (h : S.IsCut T R)
    (i : A.FaceItem) : node i ∈ vertices R := by
  classical
  obtain ⟨e, he⟩ := card_pos.1 ((hA.card_at_node hred h i).symm ▸ Nat.one_pos)
  obtain ⟨he, hie⟩ := mem_filter.1 he
  obtain ⟨-, s, hs, hes⟩ := mem_edges.1 (whiteEdges_subset_edges _ he)
  exact mem_vertices.2 ⟨s, hs, hes hie⟩

include hA h in
/-- **The chords run in every cut.** -/
theorem linked_chord (hred : F.IsReduced) (i : A.FaceItem) :
    ReflTransGen (EdgeLinked (S.whiteEdges R (A.faceCorner i))) (node i)
      (node (A.faceMate i)) := by
  classical
  set k := A.faceCorner i
  set B := S.whiteEdges R k
  have hB : B ⊆ edges R := whiteEdges_subset_edges k
  have hcover : ∀ e ∈ S.whiteEdges R₀ k, convexHull ℝ (e : Set E) ⊆
      ⋃ g ∈ B, convexHull ℝ (g : Set E) := fun e he => by
    obtain ⟨heG, heb⟩ := mem_sdiff.1 (whiteEdges_subset k he)
    obtain ⟨-, τ, hτ, heτ⟩ := mem_filter.1 he
    obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 (whiteEdges_subset_edges k he)
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
    rw [coe_pair, convexHull_pair]
    refine h.segment_subset_whiteEdges hab fun z hz => ?_
    have hzo : z ∈ openFace ({a, b} : Finset E) := by
      rw [openSegment_eq_image'] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      exact add_smul_mem_openFace_pair hab hθ.1 hθ.2
    obtain ⟨t, ht, hst⟩ := hA.isCut.refinement.exists_superset s hs
    exact ⟨hA.isCut.notMem_linkSet (whiteEdges_subset_edges k he) heb hzo,
      ⟨t, ht, hst (convexHull_mono (coe_subset.2 hes) (openFace_subset_convexHull _ hzo))⟩,
      τ, hτ, convexHull_min heτ (convex_convexHull ℝ _) (openFace_subset_convexHull _ hzo)⟩
  suffices key : ∀ u, ReflTransGen (EdgeLinked (S.whiteEdges R₀ k)) (node i) u →
      ∃ g ∈ B, u ∈ convexHull ℝ (g : Set E) ∧ ∀ w ∈ g, ReflTransGen (EdgeLinked B) (node i) w by
    obtain ⟨g, hg, hmg, hlk⟩ := key _ (hA.chord i)
    obtain ⟨-, s, hs, hgs⟩ := mem_edges.1 (hB hg)
    exact hlk _ (h.refinement.isEmbedded.mem_of_mem_face hs hgs
      (hA.node_mem_vertices hred h _) hmg)
  intro u hu
  induction hu with
  | refl =>
    obtain ⟨g, hg⟩ := card_pos.1 ((hA.card_at_node hred h i).symm ▸ Nat.one_pos)
    obtain ⟨hg, hig⟩ := mem_filter.1 hg
    exact ⟨g, hg, subset_convexHull ℝ _ hig, fun w hw => .single ⟨g, hg, hig, hw⟩⟩
  | @tail x y _ hxy ih =>
    obtain ⟨e, he, hxe, hye⟩ := hxy
    obtain ⟨g, hg, hxg, hlk⟩ := ih
    obtain ⟨g', hg', hyg'⟩ := Set.mem_iUnion₂.1 (hcover e he (subset_convexHull ℝ _ hye))
    obtain ⟨v, hv⟩ : g.Nonempty := card_pos.1 (by rw [(mem_edges.1 (hB hg)).1]; norm_num)
    exact ⟨g', hg', hyg', fun w hw => (hlk v hv).trans
      (h.refinement.isEmbedded.linked_of_preconnected hB (convex_convexHull ℝ _).isPreconnected
        (hcover e he) hg hg' (subset_convexHull ℝ _ hxe) (subset_convexHull ℝ _ hye) hxg hyg' hv
        hw)⟩

end IsDrawn

end Canon.Flyping.FrameCells
