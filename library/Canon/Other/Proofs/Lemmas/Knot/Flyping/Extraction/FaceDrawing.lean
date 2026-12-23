import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.SegmentChain

/-!
# Charts from chords drawn in a face

A face is an embedded disc in space and its chords are the paths of an embedded graph in it that
meets the boundary only at the points of the chords. Cutting the disc at the edges of the graph
and at marked points of the boundary makes the chords chains of edges, so that the face has a
chart. The gaps are given by marked points and connected parts of the boundary.

## Main definitions

* `Canon.Flyping.FaceDrawing`: chords drawn in a face.

## Main results

* `Canon.Flyping.FaceDrawing.nonempty_discChart`: a drawing gives a chart.
-/

noncomputable section

namespace Canon.Flyping

open TriangleSurface PLDisc Finset

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The space of the edges of a set. -/
def edgeSpace (B : Finset (Finset E)) : Set E := ⋃ e ∈ B, convexHull ℝ (e : Set E)

variable [DecidableEq E] {G ι : Type*}

/-- Chords drawn in a disc in space. The points `back p` and `front p` lie next to the point `p`
on either side of it on the boundary, and connected parts of the boundary free of points lead from
them to the marks of their gaps. -/
structure FaceDrawing (before after : ι → G) (seam : G → G → Prop) (mate : ι → ι)
    (onFace : ι → Prop) (gapOn : G → Prop) where
  /-- The triangles of the face. -/
  face : Finset (Finset E)
  /-- The edges of the chords. -/
  graph : Finset (Finset E)
  /-- The place of each point. -/
  node : ι → E
  /-- A mark in each gap. -/
  mid : G → E
  /-- A place next to each point towards the gap before it. -/
  back : ι → E
  /-- A place next to each point towards the gap after it. -/
  front : ι → E
  isEmbedded : IsEmbedded face id
  isDisc : IsDisc face
  onFace_mate : ∀ p, onFace (mate p) ↔ onFace p
  mate_ne : ∀ p, onFace p → mate p ≠ p
  gapOn_before : ∀ p, gapOn (before p) ↔ onFace p
  gapOn_after : ∀ p, gapOn (after p) ↔ onFace p
  gapOn_seam : ∀ g g', seam g g' → (gapOn g ↔ gapOn g')
  graph_card : ∀ e ∈ graph, e.card = 2
  graph_inter : ∀ e ∈ graph, ∀ f ∈ graph,
    convexHull ℝ (e : Set E) ∩ convexHull ℝ (f : Set E) ⊆ convexHull ℝ ((e ∩ f : Finset E) : Set E)
  graph_le : ∀ v, (graph.filter (v ∈ ·)).card ≤ 2
  graph_ends : ∀ v, (graph.filter (v ∈ ·)).card = 1 ↔ ∃ p, onFace p ∧ node p = v
  graph_space : ∀ e ∈ graph, convexHull ℝ (e : Set E) ⊆ ⋃ t ∈ face, convexHull ℝ (t : Set E)
  graph_boundary : ∀ e ∈ graph, ∀ z ∈ convexHull ℝ (e : Set E), z ∈ edgeSpace (boundary face) →
    z ∈ e ∧ ∃ p, onFace p ∧ node p = z
  node_injective : ∀ p q, onFace p → onFace q → node p = node q → p = q
  linked : ∀ p, onFace p → Relation.ReflTransGen (EdgeLinked graph) (node p) (node (mate p))
  mid_mem : ∀ g, gapOn g → mid g ∈ edgeSpace (boundary face) ∧ ∀ q, onFace q → node q ≠ mid g
  back_segment : ∀ p, onFace p → back p ≠ node p ∧
    segment ℝ (back p) (node p) ⊆ edgeSpace (boundary face) ∧
    ∀ q, onFace q → node q ∈ segment ℝ (back p) (node p) → q = p
  front_segment : ∀ p, onFace p → front p ≠ node p ∧
    segment ℝ (front p) (node p) ⊆ edgeSpace (boundary face) ∧
    ∀ q, onFace q → node q ∈ segment ℝ (front p) (node p) → q = p
  segments_inter : ∀ p, onFace p →
    segment ℝ (back p) (node p) ∩ segment ℝ (front p) (node p) ⊆ {node p}
  path_before : ∀ p, onFace p → ∃ K : Set E, IsPreconnected K ∧
    K ⊆ edgeSpace (boundary face) ∧ (∀ q, onFace q → node q ∉ K) ∧
    mid (before p) ∈ K ∧ back p ∈ K
  path_after : ∀ p, onFace p → ∃ K : Set E, IsPreconnected K ∧
    K ⊆ edgeSpace (boundary face) ∧ (∀ q, onFace q → node q ∉ K) ∧
    mid (after p) ∈ K ∧ front p ∈ K
  path_seam : ∀ g g', seam g g' → gapOn g → ∃ K : Set E, IsPreconnected K ∧
    K ⊆ edgeSpace (boundary face) ∧ (∀ q, onFace q → node q ∉ K) ∧ mid g ∈ K ∧ mid g' ∈ K

/-- A connected part of a graph of boundary edges free of some points joins its vertices by steps
that avoid these points. -/
private theorem joined_of_preconnected {D : Finset (Finset E)} (hD : IsEmbedded D id)
    {N : E → Prop} {K : Set E} (hK : IsPreconnected K) (hsub : K ⊆ edgeSpace (boundary D))
    (hN : ∀ z ∈ K, ¬N z) {v w : E} (hv : v ∈ K) (hw : w ∈ K)
    (hvb : v ∈ vertices (boundary D)) (hwb : w ∈ vertices (boundary D)) :
    Relation.ReflTransGen
      (fun a b => ¬N a ∧ ¬N b ∧ ∃ e ∈ boundary D, a ∈ e ∧ b ∈ e) v w := by
  classical
  set R := Relation.ReflTransGen
    (fun a b => ¬N a ∧ ¬N b ∧ ∃ e ∈ boundary D, a ∈ e ∧ b ∈ e) v
  have hRN : ∀ a, R a → ¬N a := fun a ha => by
    rcases ha.cases_tail with rfl | ⟨b, -, -, h, -⟩
    exacts [hN _ hv, h]
  set B₁ := (boundary D).filter fun e => ∃ a ∈ e, R a
  set B₂ := (boundary D).filter fun e => ¬∃ a ∈ e, R a
  have hclosed : ∀ B : Finset (Finset E), IsClosed (edgeSpace B) := fun B =>
    B.finite_toSet.isClosed_biUnion fun e _ => e.finite_toSet.isClosed_convexHull ℝ
  have hcover : K ⊆ edgeSpace B₁ ∪ edgeSpace B₂ := fun z hz => by
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 (hsub hz)
    by_cases hR : ∃ a ∈ e, R a
    · exact .inl (Set.mem_iUnion₂.2 ⟨e, mem_filter.2 ⟨he, hR⟩, hze⟩)
    · exact .inr (Set.mem_iUnion₂.2 ⟨e, mem_filter.2 ⟨he, hR⟩, hze⟩)
  have hfirst : v ∈ edgeSpace B₁ := by
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hvb
    exact Set.mem_iUnion₂.2 ⟨e, mem_filter.2 ⟨he, v, hve, .refl⟩, subset_convexHull ℝ _ hve⟩
  by_contra hnot
  have hsecond : w ∈ edgeSpace B₂ := by
    obtain ⟨e, he, hwe⟩ := mem_vertices.1 hwb
    refine Set.mem_iUnion₂.2 ⟨e, mem_filter.2 ⟨he, fun ⟨a, ha, hRa⟩ => hnot ?_⟩,
      subset_convexHull ℝ _ hwe⟩
    exact hRa.tail ⟨hRN a hRa, hN w hw, e, he, ha, hwe⟩
  obtain ⟨z, hzK, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hK _ _ (hclosed B₁) (hclosed B₂)
    hcover ⟨v, hv, hfirst⟩ ⟨w, hw, hsecond⟩
  obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz₁
  obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.1 hz₂
  obtain ⟨he, a, hae, hRa⟩ := mem_filter.1 he
  obtain ⟨hf, hfn⟩ := mem_filter.1 hf
  have hee := boundary_subset_edges he
  have hfe := boundary_subset_edges hf
  obtain ⟨hz_e, hz_f⟩ := mem_of_mem_convexHull_inter (mem_edges.1 hee).1 (mem_edges.1 hfe).1
    (fun h => hfn ⟨a, h ▸ hae, hRa⟩) (hD.edge_inter hee hfe hze hzf)
  exact hfn ⟨z, hz_f, hRa.tail ⟨hRN a hRa, hN z hzK, e, he, hae, hz_e⟩⟩

namespace FaceDrawing

variable {before after : ι → G} {seam : G → G → Prop} {mate : ι → ι} {onFace : ι → Prop}
  {gapOn : G → Prop}

/-- **A drawing gives a chart.** -/
theorem nonempty_discChart [Finite ι] [Finite G]
    (F : FaceDrawing before after seam mate onFace gapOn) :
    Nonempty (DiscChart before after seam mate onFace gapOn E) := by
  classical
  let U : Set (Finset E) := (F.graph : Set (Finset E)) ∪
    Set.range (fun p => {F.back p, F.node p}) ∪ Set.range (fun p => {F.front p, F.node p}) ∪
    Set.range (fun g => {F.mid g})
  have hU : U.Finite := (((F.graph.finite_toSet.union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _))
  obtain ⟨D, hD, -, hcarry⟩ :=
    exists_isSurfaceRefinement_convexHull_inter F.isEmbedded F.isDisc.toIsSurface ∅ hU
  have hdisc : IsDisc D := hD.isDisc F.isDisc
  -- the space and the boundary stay
  have hspace : (⋃ t ∈ F.face, convexHull ℝ (t : Set E)) ⊆ ⋃ s ∈ D, convexHull ℝ (s : Set E) :=
    Set.iUnion₂_subset fun t ht => hD.subset_space t ht
  have hbd : edgeSpace (boundary F.face) ⊆ edgeSpace (boundary D) :=
    Set.iUnion₂_subset fun f hf => hD.boundary_subset_space f hf
  have hbd' : edgeSpace (boundary D) ⊆ edgeSpace (boundary F.face) :=
    Set.iUnion₂_subset fun e he => by
      obtain ⟨f, hf, hef⟩ := hD.boundary_exists_superset e he
      exact hef.trans
        (Set.subset_biUnion_of_mem (u := fun e : Finset E => convexHull ℝ (e : Set E)) hf)
  have hbvert : ∀ x ∈ vertices (boundary D), x ∈ edgeSpace (boundary F.face) := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_vertices.1 hx
    exact hbd' (Set.mem_iUnion₂.2 ⟨e, he, subset_convexHull ℝ _ hxe⟩)
  have hcutseg : ∀ a b : E, a ≠ b → ({a, b} : Finset E) ∈ U →
      segment ℝ a b ⊆ (⋃ s ∈ D, convexHull ℝ (s : Set E)) → IsCutSegment D a b :=
    fun a b hne hab hsub => ⟨hne, hsub, fun s hs W hW hz v hv => by
      have := hcarry s hs _ hab W hW (by rwa [coe_pair, convexHull_pair]) v hv
      rwa [coe_pair, convexHull_pair] at this⟩
  have hbdspace : edgeSpace (boundary D) ⊆ ⋃ s ∈ D, convexHull ℝ (s : Set E) :=
    Set.iUnion₂_subset fun e he z hz => by
      obtain ⟨t, ht, het⟩ := (mem_edges.1 (boundary_subset_edges he)).2
      exact Set.mem_iUnion₂.2 ⟨t, ht, convexHull_mono (coe_subset.2 het) hz⟩
  -- an edge inside the boundary is a boundary edge
  have hbedge : ∀ f ∈ edges D, (∀ z ∈ convexHull ℝ (f : Set E), z ∈ edgeSpace (boundary D)) →
      f ∈ boundary D := by
    intro f hf hsub
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (mem_edges.1 hf).1
    have hm : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v ∈ convexHull ℝ (({u, v} : Finset E) : Set E) := by
      rw [coe_pair, convexHull_pair]
      exact ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    obtain ⟨g, hg, hmg⟩ := Set.mem_iUnion₂.1 (hsub _ hm)
    rwa [hD.isEmbedded.edge_eq_of_midpoint_mem hf (boundary_subset_edges hg) hmg]
  have hsubseg : ∀ {a b : E} {f : Finset E}, f ∈ subedges D a b →
      convexHull ℝ (f : Set E) ⊆ segment ℝ a b :=
    fun hf => convexHull_min (mem_subedges.1 hf).2 (convex_segment _ _)
  -- the pieces of an edge of the graph
  let sub : Finset E → Finset (Finset E) := fun e =>
    (edges D).filter fun f => (f : Set E) ⊆ convexHull ℝ (e : Set E)
  have hgraph : ∀ e ∈ F.graph, ∃ a b, e = {a, b} ∧ IsCutSegment D a b ∧
      sub e = subedges D a b := fun e he => by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (F.graph_card e he)
    refine ⟨a, b, rfl, hcutseg a b hab (.inl (.inl (.inl he))) ?_, ?_⟩
    · rw [← convexHull_pair, ← coe_pair]
      exact (F.graph_space _ he).trans hspace
    · ext f
      simp [sub, mem_subedges, convexHull_pair]
  have hend : ∀ e ∈ F.graph, ∀ x ∈ e, ((sub e).filter (x ∈ ·)).card = 1 := by
    intro e he x hx
    obtain ⟨a, b, rfl, hc, hs⟩ := hgraph e he
    rw [hs]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hc.card_subedges_at_end hD.isEmbedded
    · rw [← subedges_comm]
      exact hc.symm.card_subedges_at_end hD.isEmbedded
  have heven : ∀ e ∈ F.graph, ∀ x ∉ e, Even ((sub e).filter (x ∈ ·)).card := by
    intro e he x hx
    obtain ⟨a, b, rfl, hc, hs⟩ := hgraph e he
    rw [hs]
    rcases ((subedges D a b).filter (x ∈ ·)).eq_empty_or_nonempty with h0 | ⟨f, hf⟩
    · simp [h0]
    · obtain ⟨hf, hxf⟩ := mem_filter.1 hf
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [hc.card_subedges_at_inner hD.isEmbedded hf hxf hx.1 hx.2]
      exact even_two
  -- the graph edges of a chord
  let reach : ι → Finset (Finset E) := fun p => F.graph.filter fun e =>
    ∃ v ∈ e, Relation.ReflTransGen (EdgeLinked F.graph) (F.node p) v
  let chord : ι → Finset (Finset E) := fun p => (reach p).biUnion sub
  have hreach : ∀ p, ∀ e ∈ reach p, e ∈ F.graph ∧
      ∀ x ∈ e, Relation.ReflTransGen (EdgeLinked F.graph) (F.node p) x := fun p e he => by
    obtain ⟨he, v, hve, hv⟩ := mem_filter.1 he
    exact ⟨he, fun x hx => hv.tail ⟨e, he, hve, hx⟩⟩
  have hchord : ∀ p, ∀ x ∈ vertices (chord p), ∃ e ∈ reach p, x ∈ convexHull ℝ (e : Set E) :=
    fun p x hx => by
    obtain ⟨f, hf, hxf⟩ := mem_vertices.1 hx
    obtain ⟨e, he, hfe⟩ := mem_biUnion.1 hf
    exact ⟨e, he, (mem_filter.1 hfe).2 hxf⟩
  have hchordbd : ∀ p, ∀ x ∈ vertices (boundary D), (∀ q, onFace q → F.node q ≠ x) →
      x ∉ vertices (chord p) := fun p x hx hn hxc => by
    obtain ⟨e, he, hxe⟩ := hchord p x hxc
    obtain ⟨-, q, hq, hqx⟩ := F.graph_boundary e (hreach p e he).1 x hxe (hbvert x hx)
    exact hn q hq hqx
  have hsubne : ∀ e ∈ F.graph, ∀ e' ∈ F.graph, e ≠ e' → Disjoint (sub e) (sub e') := by
    intro e he e' he' hne
    refine disjoint_left.2 fun f hf hf' => ?_
    obtain ⟨hfE, hfe⟩ := mem_filter.1 hf
    have hfe' := (mem_filter.1 hf').2
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (mem_edges.1 hfE).1
    have hmem : ∀ z ∈ ({u, v} : Finset E), z ∈ e ∧ z ∈ e' := fun z hz =>
      mem_of_mem_convexHull_inter (F.graph_card e he) (F.graph_card e' he') hne
        (F.graph_inter e he e' he' ⟨hfe hz, hfe' hz⟩)
    refine hne ((eq_of_subset_of_card_le (fun z hz => (hmem z hz).1)
      (by rw [F.graph_card e he, card_pair huv])).symm.trans
      (eq_of_subset_of_card_le (fun z hz => (hmem z hz).2)
        (by rw [F.graph_card e' he', card_pair huv])))
  have hcount : ∀ p x, (Even ((chord p).filter (x ∈ ·)).card ↔
      Even ((reach p).filter (x ∈ ·)).card) := by
    intro p x
    rw [filter_biUnion, card_biUnion fun e he e' he' hne => disjoint_filter_filter
      (hsubne e (hreach p e he).1 e' (hreach p e' he').1 hne),
      ← sum_filter_add_sum_filter_not (reach p) (x ∈ ·), sum_congr rfl fun e he =>
        hend e (hreach p e (mem_filter.1 he).1).1 x (mem_filter.1 he).2]
    rw [Nat.even_add, ← card_eq_sum_ones]
    have hev : Even (∑ e ∈ (reach p).filter (fun e => ¬x ∈ e),
        ((sub e).filter (x ∈ ·)).card) := even_sum _ fun e he =>
      heven e (hreach p e (mem_filter.1 he).1).1 x (mem_filter.1 he).2
    simp [hev]
  have hfilter : ∀ p x, (x = F.node p ∨ ∃ e ∈ reach p, x ∈ e) →
      (reach p).filter (x ∈ ·) = F.graph.filter (x ∈ ·) := by
    intro p x hx
    ext e
    simp only [mem_filter]
    refine ⟨fun h => ⟨(hreach p e h.1).1, h.2⟩, fun h => ⟨mem_filter.2 ⟨h.1, x, h.2, ?_⟩, h.2⟩⟩
    rcases hx with rfl | ⟨e', he', hxe'⟩
    exacts [.refl, (hreach p e' he').2 x hxe']
  -- the sides of a point
  have hside : ∀ b : ι → E, (∀ p, ({b p, F.node p} : Finset E) ∈ U) → (∀ p, onFace p →
      b p ≠ F.node p ∧ segment ℝ (b p) (F.node p) ⊆ edgeSpace (boundary F.face) ∧
      ∀ q, onFace q → F.node q ∈ segment ℝ (b p) (F.node p) → q = p) → ∀ p, onFace p →
      ∃ f ∈ boundary D, F.node p ∈ f ∧ (f : Set E) ⊆ segment ℝ (b p) (F.node p) ∧
        b p ∈ vertices (boundary D) ∧ ∃ u ∈ f, u ≠ F.node p := by
    intro b hbU hb p hp
    obtain ⟨hne, hsub, -⟩ := hb p hp
    have hc := hcutseg (b p) (F.node p) hne (hbU p) ((hsub.trans hbd).trans hbdspace)
    have hmem : ∀ {f}, f ∈ subedges D (b p) (F.node p) → f ∈ boundary D := fun hf =>
      hbedge _ (mem_subedges.1 hf).1 fun z hz => hbd (hsub (hsubseg hf hz))
    obtain ⟨f, hf⟩ := card_eq_one.1 (hc.symm.card_subedges_at_end hD.isEmbedded)
    obtain ⟨hf, hpf⟩ := mem_filter.1 (hf.ge (Finset.mem_singleton_self f))
    obtain ⟨g, hg⟩ := card_eq_one.1 (hc.card_subedges_at_end hD.isEmbedded)
    obtain ⟨hg, hbg⟩ := mem_filter.1 (hg.ge (Finset.mem_singleton_self g))
    rw [subedges_comm] at hf
    refine ⟨f, hmem hf, hpf, (mem_subedges.1 hf).2, mem_vertices.2 ⟨g, hmem hg, hbg⟩, ?_⟩
    exact exists_mem_ne (by rw [(mem_edges.1 (mem_subedges.1 hf).1).1]; norm_num) _
  have hsideB := hside F.back (fun p => .inl (.inl (.inr ⟨p, rfl⟩))) F.back_segment
  have hsideA := hside F.front (fun p => .inl (.inr ⟨p, rfl⟩)) F.front_segment
  -- the edge at a mark
  have hmid : ∀ g, gapOn g → ∃ f ∈ boundary D, F.mid g ∈ f := by
    intro g hg
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 (hbd (F.mid_mem g hg).1)
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    obtain ⟨W, hW, hWz⟩ := exists_weight_of_mem_convexHull (x := id) (t := e) (by simpa using hze)
    obtain ⟨hWt, hWtz⟩ := hW.mono (x := id) het
    obtain ⟨v, hve, hv⟩ : ∃ v ∈ e, 0 < W v := by
      by_contra! hc
      exact zero_ne_one ((sum_eq_zero fun v hv => le_antisymm (hc v hv) (hW.nonneg v)).symm.trans
        hW.sum_eq)
    have := hcarry t ht _ (.inr ⟨g, rfl⟩) W hWt (by
      simp only [id] at hWz hWtz
      rw [hWtz, hWz, coe_singleton, convexHull_singleton]
      exact Set.mem_singleton _) v hv
    rw [coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at this
    exact ⟨e, he, this ▸ hve⟩
  -- connected parts join away from the chords
  have hjoin : ∀ (K : Set E), IsPreconnected K → K ⊆ edgeSpace (boundary F.face) →
      (∀ q, onFace q → F.node q ∉ K) → ∀ v w, v ∈ K → w ∈ K → v ∈ vertices (boundary D) →
      w ∈ vertices (boundary D) → ∀ q, v ∉ vertices (chord q) ∧
        Relation.ReflTransGen (JoinedAway D (chord q)) v w := by
    intro K hK hsub hn v w hv hw hvb hwb q
    refine ⟨hchordbd q v hvb fun r hr e => hn r hr (e ▸ hv), ?_⟩
    refine Relation.ReflTransGen.mono ?_ _ _ (joined_of_preconnected hD.isEmbedded
      (N := fun z => ∃ r, onFace r ∧ F.node r = z) hK (hsub.trans hbd)
      (fun z hz ⟨r, hr, e⟩ => hn r hr (e ▸ hz)) hv hw hvb hwb)
    rintro a b ⟨ha, hb, e, he, hae, hbe⟩
    obtain ⟨t, ht, het⟩ := (mem_edges.1 (boundary_subset_edges he)).2
    exact ⟨hchordbd q a (mem_vertices.2 ⟨e, he, hae⟩) fun r hr h => ha ⟨r, hr, h⟩,
      hchordbd q b (mem_vertices.2 ⟨e, he, hbe⟩) fun r hr h => hb ⟨r, hr, h⟩,
      t, ht, het hae, het hbe⟩
  have hreachside : ∀ (b : ι → E) (p : ι) (f : Finset E) (g : G), onFace p → f ∈ boundary D →
      F.node p ∈ f → (f : Set E) ⊆ segment ℝ (b p) (F.node p) →
      b p ∈ vertices (boundary D) → (∃ u ∈ f, u ≠ F.node p) →
      segment ℝ (b p) (F.node p) ⊆ edgeSpace (boundary F.face) →
      (∀ q, onFace q → F.node q ∈ segment ℝ (b p) (F.node p) → q = p) → gapOn g →
      (∃ K : Set E, IsPreconnected K ∧ K ⊆ edgeSpace (boundary F.face) ∧
        (∀ q, onFace q → F.node q ∉ K) ∧ F.mid g ∈ K ∧ b p ∈ K) →
      ∀ fm ∈ boundary D, F.mid g ∈ fm → ∀ q, ∃ v ∈ fm, ∃ w ∈ f, v ∉ vertices (chord q) ∧
        Relation.ReflTransGen (JoinedAway D (chord q)) v w := by
    intro b p f g hp hf hpf hfseg hbv ⟨u, huf, hup⟩ hseg huniq hg ⟨K, hK, hKsub, hKn, hmK, hbK⟩
      fm hfm hmfm q
    obtain ⟨α, β, hα, hβ, hαβ, hu⟩ := hfseg huf
    have hβ1 : β ≠ 1 := fun e => hup (by rw [← hu, e, show α = 0 by linarith]; simp)
    have hsub : segment ℝ (b p) u ⊆ segment ℝ (b p) (F.node p) :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (hfseg huf)
    have hnot : ∀ r, onFace r → F.node r ∉ segment ℝ (b p) u := by
      intro r hr hmem
      obtain rfl := huniq r hr (hsub hmem)
      obtain ⟨c, d, hc, hd, hcd, e⟩ := hmem
      have hdβ : d * β ≠ 1 := fun h => hβ1 (le_antisymm (by linarith)
        (h ▸ mul_le_of_le_one_left hβ (by linarith)))
      have hzero : (1 - d * β) • (b r - F.node r) = 0 := by
        obtain rfl : α = 1 - β := by linarith
        obtain rfl : c = 1 - d := by linarith
        rw [← hu] at e
        linear_combination (norm := module) e
      have hbne : b r ≠ F.node r := fun h => by
        rw [h, segment_same] at hfseg
        exact hup (hfseg huf)
      rcases smul_eq_zero.1 hzero with h | h
      · exact hdβ (by linarith)
      · exact hbne (sub_eq_zero.1 h)
    refine ⟨F.mid g, hmfm, u, huf, hjoin (K ∪ segment ℝ (b p) u) ?_ ?_ ?_ _ _ (.inl hmK)
      (.inr (right_mem_segment ℝ _ _)) (mem_vertices.2 ⟨fm, hfm, hmfm⟩)
      (mem_vertices.2 ⟨f, hf, huf⟩) q⟩
    · exact IsPreconnected.union (b p) hbK (left_mem_segment ℝ _ _) hK
        (convex_segment _ _).isPreconnected
    · exact Set.union_subset hKsub (hsub.trans hseg)
    · exact fun r hr h => h.elim (hKn r hr) (hnot r hr)
  choose! sB hsB₁ hsB₂ hsB₃ hsB₄ hsB₅ using hsideB
  choose! sA hsA₁ hsA₂ hsA₃ hsA₄ hsA₅ using hsideA
  choose! gE hgE₁ hgE₂ using hmid
  exact ⟨{
    disc := D
    chord := chord
    point := F.node
    gapEdge := gE
    sideBefore := sB
    sideAfter := sA
    isDisc := hdisc
    onFace_mate := F.onFace_mate
    gapOn_before := F.gapOn_before
    gapOn_after := F.gapOn_after
    gapOn_seam := F.gapOn_seam
    chord_subset := fun p hp f hf => by
      obtain ⟨e, he, hfe⟩ := mem_biUnion.1 hf
      obtain ⟨hfE, hsub⟩ := mem_filter.1 hfe
      refine mem_sdiff.2 ⟨hfE, fun hb => ?_⟩
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (mem_edges.1 hfE).1
      have hm : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v ∈
          convexHull ℝ (({u, v} : Finset E) : Set E) := by
        rw [coe_pair, convexHull_pair]
        exact ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
      have hmem : ∀ z ∈ convexHull ℝ (({u, v} : Finset E) : Set E), z ∈ e := fun z hz =>
        (F.graph_boundary e (hreach p e he).1 z (convexHull_min hsub (convex_convexHull ℝ _) hz)
          (hbd' (Set.mem_iUnion₂.2 ⟨_, hb, hz⟩))).1
      have hue := hmem u (subset_convexHull ℝ _ (by simp))
      have hve := hmem v (subset_convexHull ℝ _ (by simp))
      have := hmem _ hm
      rw [← eq_of_subset_of_card_le (show ({u, v} : Finset E) ⊆ e from
        insert_subset hue (singleton_subset_iff.2 hve))
        (by rw [F.graph_card e (hreach p e he).1, card_pair huv])] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact huv (by linear_combination (norm := module) (-2 : ℝ) • h)
      · exact huv (by linear_combination (norm := module) (2 : ℝ) • h)
    chord_mate := fun p hp => by
      have h := F.linked p hp
      have : reach (mate p) = reach p := filter_congr fun e _ =>
        ⟨fun ⟨v, hv, h'⟩ => ⟨v, hv, h.trans h'⟩,
          fun ⟨v, hv, h'⟩ => ⟨v, hv, (reflTransGen_edgeLinked_symm h).trans h'⟩⟩
      simp only [chord, this]
    even_at := fun p hp x hx => by
      rw [hcount]
      by_cases hxe : ∃ e ∈ reach p, x ∈ e
      · rw [hfilter p x (.inr hxe)]
        obtain ⟨e, he, hxe⟩ := hxe
        have hpos : 0 < (F.graph.filter (x ∈ ·)).card :=
          card_pos.2 ⟨e, mem_filter.2 ⟨(hreach p e he).1, hxe⟩⟩
        have hle := F.graph_le x
        have hne : (F.graph.filter (x ∈ ·)).card ≠ 1 := fun h1 => by
          obtain ⟨q, hq, rfl⟩ := (F.graph_ends x).1 h1
          exact (mem_sdiff.1 hx).2 (mem_vertices.2 ⟨_, hsB₁ q hq, hsB₂ q hq⟩)
        rw [show (F.graph.filter (x ∈ ·)).card = 2 by omega]
        exact even_two
      · rw [filter_false_of_mem fun e he h => hxe ⟨e, he, h⟩]
        simp
    odd_at := fun p hp => by
      rw [← Nat.not_even_iff_odd, hcount, hfilter p _ (.inl rfl),
        (F.graph_ends _).2 ⟨p, hp, rfl⟩]
      decide
    point_mem := fun p hp => by
      have h1 : ((reach p).filter (F.node p ∈ ·)).card = 1 := by
        rw [hfilter p _ (.inl rfl)]; exact (F.graph_ends _).2 ⟨p, hp, rfl⟩
      obtain ⟨e, he⟩ := card_pos.1 (h1.ge : 0 < _)
      obtain ⟨he, hpe⟩ := mem_filter.1 he
      obtain ⟨f, hf⟩ := card_pos.1
        ((hend e (hreach p e he).1 _ hpe).ge : 0 < ((sub e).filter (F.node p ∈ ·)).card)
      exact mem_vertices.2 ⟨f, mem_biUnion.2 ⟨e, he, (mem_filter.1 hf).1⟩, (mem_filter.1 hf).2⟩
    linked := fun p hp => by
      suffices key : ∀ x, Relation.ReflTransGen (EdgeLinked F.graph) (F.node p) x →
          Relation.ReflTransGen (EdgeLinked (chord p)) (F.node p) x from key _ (F.linked p hp)
      intro x hx
      induction hx with
      | refl => rfl
      | @tail y z hy hyz ih =>
        obtain ⟨e, he, hye, hze⟩ := hyz
        refine ih.trans ?_
        have her : e ∈ reach p := mem_filter.2 ⟨he, y, hye, hy⟩
        obtain ⟨a, b, rfl, hc, hs⟩ := hgraph e he
        have hl : Relation.ReflTransGen (EdgeLinked (chord p)) a b :=
          Relation.ReflTransGen.mono (fun u v ⟨f, hf, hu, hv⟩ =>
            ⟨f, mem_biUnion.2 ⟨_, her, hs ▸ hf⟩, hu, hv⟩) _ _ (hc.linked hD.isEmbedded)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hye hze
        rcases hye with rfl | rfl <;> rcases hze with rfl | rfl
        exacts [.refl, hl, reflTransGen_edgeLinked_symm hl, .refl]
    disjoint := fun p q hp hq hqp hqm => by
      refine disjoint_left.2 fun x hxp hxq => ?_
      obtain ⟨e, he, hxe⟩ := hchord p x hxp
      obtain ⟨e', he', hxe'⟩ := hchord q x hxq
      obtain ⟨c, hc, hc'⟩ : ∃ c, c ∈ e ∧ c ∈ e' := by
        have := F.graph_inter e (hreach p e he).1 e' (hreach q e' he').1 ⟨hxe, hxe'⟩
        rcases (e ∩ e').eq_empty_or_nonempty with h0 | ⟨c, hc⟩
        · simp [h0] at this
        · exact ⟨c, mem_inter.1 hc⟩
      have hpq : Relation.ReflTransGen (EdgeLinked F.graph) (F.node p) (F.node q) :=
        ((hreach p e he).2 c hc).trans (reflTransGen_edgeLinked_symm ((hreach q e' he').2 c hc'))
      have hend1 : ∀ r, onFace r → (F.graph.filter (F.node r ∈ ·)).card = 1 :=
        fun r hr => (F.graph_ends _).2 ⟨r, hr, rfl⟩
      obtain ⟨w, -, huniq⟩ := existsUnique_other_end F.graph_card F.graph_le (hend1 p hp)
      have hm := (F.onFace_mate p).2 hp
      exact hqm (F.node_injective q _ hq hm
        ((huniq (F.node q) ⟨fun h => hqp (F.node_injective q p hq hp h), hend1 q hq, hpq⟩).trans
          (huniq (F.node (mate p))
            ⟨fun h => F.mate_ne p hp (F.node_injective _ p hm hp h), hend1 _ hm,
              F.linked p hp⟩).symm))
    gapEdge_mem := hgE₁
    sides := fun p hp => by
      refine ⟨hsB₁ p hp, hsA₁ p hp, fun h => ?_, hsB₂ p hp, hsA₂ p hp⟩
      obtain ⟨u, hu, hup⟩ := hsB₅ p hp
      exact hup (F.segments_inter p hp ⟨hsB₃ p hp hu, hsA₃ p hp (h ▸ hu)⟩)
    chained_before := fun p hp q _ =>
      hreachside F.back p (sB p) _ hp (hsB₁ p hp) (hsB₂ p hp) (hsB₃ p hp) (hsB₄ p hp)
        (hsB₅ p hp) (F.back_segment p hp).2.1 (F.back_segment p hp).2.2
        ((F.gapOn_before p).2 hp) (F.path_before p hp) _ (hgE₁ _ ((F.gapOn_before p).2 hp))
        (hgE₂ _ ((F.gapOn_before p).2 hp)) q
    chained_after := fun p hp q _ =>
      hreachside F.front p (sA p) _ hp (hsA₁ p hp) (hsA₂ p hp) (hsA₃ p hp) (hsA₄ p hp)
        (hsA₅ p hp) (F.front_segment p hp).2.1 (F.front_segment p hp).2.2
        ((F.gapOn_after p).2 hp) (F.path_after p hp) _ (hgE₁ _ ((F.gapOn_after p).2 hp))
        (hgE₂ _ ((F.gapOn_after p).2 hp)) q
    chained_seam := fun g g' hs hg q _ => by
      obtain ⟨K, hK, hKs, hKn, hgK, hgK'⟩ := F.path_seam g g' hs hg
      have hg' := (F.gapOn_seam g g' hs).1 hg
      exact ⟨F.mid g, hgE₂ g hg, F.mid g', hgE₂ g' hg', hjoin K hK hKs hKn _ _ hgK hgK'
        (mem_vertices.2 ⟨_, hgE₁ g hg, hgE₂ g hg⟩)
        (mem_vertices.2 ⟨_, hgE₁ g' hg', hgE₂ g' hg'⟩) q⟩ }⟩

end FaceDrawing

end Canon.Flyping
