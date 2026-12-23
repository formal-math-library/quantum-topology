import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Trace
import Canon.Other.Proofs.Lemmas.Manifold.PL.TransversalFaces
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.ParitySides

/-!
# The graph of a transverse surface and the cells of a frame

A surface transverse to the cells of a frame is refined until its common part with them is a
graph of edges. Off the boundary each such edge lies inside one triangle of the surface and one
cell, so in the face of one colour, and the parity of the cells gives the two sides of the graph.

## Main definitions

* `Canon.Flyping.FrameCells.IsCut`: a refinement that is cut by the cells.
* `Canon.Flyping.FrameCells.cutGraph`, `Canon.Flyping.FrameCells.whiteEdges`,
  `Canon.Flyping.FrameCells.blackEdges`
* `Canon.Flyping.FrameCells.hanging`, `Canon.Flyping.FrameCells.axisPoints`: the part joined to
  the link, and its points on the vertical arcs.

## Main results

* `Canon.Flyping.FrameCells.IsTransverse.exists_isCut`
* `Canon.Flyping.FrameCells.IsCut.exists_openFace`: where the inner points of the edges lie.
* `Canon.Flyping.FrameCells.IsCut.exists_sided`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C : Type*} {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)}

/-- A refinement of a surface whose triangles meet every face of the cells in the hull of some of
their vertices. -/
structure IsCut (S : FrameCells F E) (T R : Finset (Finset E)) : Prop where
  isTransverse : S.IsTransverse T
  refinement : IsSurfaceRefinement R T
  cut : ∀ s ∈ R, ∀ τ ∈ S.triangles, ∀ f ⊆ τ, ∀ W, IsWeight s W →
    ∑ v ∈ s, W v • v ∈ convexHull ℝ (f : Set E) →
    ∀ v, 0 < W v → v ∈ convexHull ℝ (f : Set E)

/-- A transverse surface can be cut by the cells. -/
theorem IsTransverse.exists_isCut (h : S.IsTransverse T) : ∃ R, S.IsCut T R := by
  obtain ⟨R, hR, -, hcut⟩ := exists_isSurfaceRefinement_convexHull_inter h.isEmbedded h.isSurface
    ∅ (S.triangles.biUnion Finset.powerset).finite_toSet
  exact ⟨R, h, hR, fun s hs τ hτ f hf => hcut s hs f
    (mem_biUnion.2 ⟨τ, hτ, mem_powerset.2 hf⟩)⟩

open Classical in
/-- The boundary and the edges in the cells. -/
def cutGraph (S : FrameCells F E) (R : Finset (Finset E)) : Finset (Finset E) :=
  boundary R ∪ (edges R).filter fun e =>
    ∃ τ ∈ S.triangles, (e : Set E) ⊆ convexHull ℝ (τ : Set E)

open Classical in
/-- The edges in the white face of a corner. -/
def whiteEdges (S : FrameCells F E) (R : Finset (Finset E)) (k : C × Bool) : Finset (Finset E) :=
  (S.cutGraph R \ boundary R).filter fun e =>
    ∃ τ ∈ S.white k, (e : Set E) ⊆ convexHull ℝ (τ : Set E)

open Classical in
/-- The edges in the black face of a corner. -/
def blackEdges (S : FrameCells F E) (R : Finset (Finset E)) (k : C × Bool) : Finset (Finset E) :=
  (S.cutGraph R \ boundary R).filter fun e =>
    ∃ τ ∈ S.black k, (e : Set E) ⊆ convexHull ℝ (τ : Set E)

open Classical in
/-- The edges of the graph that are joined to the boundary in it. -/
def hanging (S : FrameCells F E) (R : Finset (Finset E)) : Finset (Finset E) :=
  (S.cutGraph R).filter fun e => ∃ v ∈ e, ∃ b ∈ vertices (boundary R),
    Relation.ReflTransGen (EdgeLinked (S.cutGraph R)) v b

open Classical in
/-- The points of the hanging part on the vertical arc of a crossing. -/
def axisPoints (S : FrameCells F E) (R : Finset (Finset E)) (c : C) : Finset E :=
  (vertices (S.hanging R)).filter fun x =>
    ∃ e ∈ chainEdges (S.axis c) (S.axisLength c), x ∈ openFace e

/-- The membership in the graph. -/
theorem mem_cutGraph {e : Finset E} : e ∈ S.cutGraph R ↔ e ∈ boundary R ∨
    e ∈ edges R ∧ ∃ τ ∈ S.triangles, (e : Set E) ⊆ convexHull ℝ (τ : Set E) := by
  simp [cutGraph]

/-- Of two faces in general position one of which is not a triangle, the spans share only a
point. -/
theorem eq_of_five {a f : Finset E} (hsum : a.card + f.card = 5) {x p q : E}
    (hxa : x ∈ convexHull ℝ (a : Set E)) (hxf : x ∈ convexHull ℝ (f : Set E))
    (htop : affineSpan ℝ (↑(a ∪ f) : Set E) = ⊤) (hpa : p ∈ convexHull ℝ (a : Set E))
    (hqa : q ∈ convexHull ℝ (a : Set E)) (hpf : p ∈ convexHull ℝ (f : Set E))
    (hqf : q ∈ convexHull ℝ (f : Set E)) : p = q := by
  classical
  have hle : ∀ {r : Finset E}, r.Nonempty →
      Module.finrank ℝ (vectorSpan ℝ (r : Set E)) + 1 ≤ r.card := fun {r} hr => by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 hr.card_pos
    have := finrank_vectorSpan_image_finset_le ℝ id r hn
    rw [Finset.image_id] at this
    omega
  have hrank := finrank_inf_vectorSpan_add (convexHull_subset_affineSpan _ hxa)
    (convexHull_subset_affineSpan _ hxf) htop
  rw [finrank_euclideanSpace_fin] at hrank
  have ha := hle (r := a) (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxa⟩))
  have hf := hle (r := f) (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxf⟩))
  have h0 : vectorSpan ℝ (a : Set E) ⊓ vectorSpan ℝ (f : Set E) = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  have hmem : p - q ∈ vectorSpan ℝ (a : Set E) ⊓ vectorSpan ℝ (f : Set E) :=
    ⟨sub_mem_vectorSpan_of_mem_convexHull hpa hqa, sub_mem_vectorSpan_of_mem_convexHull hpf hqf⟩
  rw [h0, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

/-- An inner point of a cell lies in no other cell. -/
theorem eq_of_mem_openFace {τ τ' : Finset E} (hτ : τ ∈ S.triangles) (hτ' : τ' ∈ S.triangles)
    {m : E} (hm : m ∈ openFace τ) (hm' : m ∈ convexHull ℝ (τ' : Set E)) : τ' = τ := by
  have hint := S.isEmbedded.convexHull_inter τ hτ τ' hτ'
    ⟨by simpa using openFace_subset_convexHull _ hm, by simpa using hm'⟩
  have hsub := (subset_of_mem_openFace (S.isEmbedded.affineIndependent τ hτ) subset_rfl
    inter_subset_left hm (by simpa using hint)).trans inter_subset_right
  exact (eq_of_subset_of_card_le hsub
    (by rw [S.isEmbedded.card_eq τ hτ, S.isEmbedded.card_eq τ' hτ'])).symm

open Classical in
/-- An edge of the graph off the boundary is white or black. -/
theorem mem_whiteEdges_or_blackEdges {e : Finset E} (he : e ∈ S.cutGraph R)
    (hb : e ∉ boundary R) :
    (∃ k, e ∈ S.whiteEdges R k) ∨ ∃ k, e ∈ S.blackEdges R k := by
  obtain ⟨-, τ, hτ, heτ⟩ := (mem_cutGraph.1 he).resolve_left hb
  rcases (S.mem_triangles τ).1 hτ with ⟨k, hk⟩ | ⟨k, hk⟩
  exacts [.inl ⟨k, mem_filter.2 ⟨mem_sdiff.2 ⟨he, hb⟩, τ, hk, heτ⟩⟩,
    .inr ⟨k, mem_filter.2 ⟨mem_sdiff.2 ⟨he, hb⟩, τ, hk, heτ⟩⟩]

namespace IsCut

variable (h : S.IsCut T R)

include h in
/-- A point carried by the vertices of a face of a triangle meets a face of the cells only with
all of them. -/
theorem subset_of_mem {s e f τ : Finset E} (hs : s ∈ R) (hes : e ⊆ s) {z : E}
    (hz : z ∈ openFace e) (hτ : τ ∈ S.triangles) (hf : f ⊆ τ)
    (hzf : z ∈ convexHull ℝ (f : Set E)) : (e : Set E) ⊆ convexHull ℝ (f : Set E) := by
  obtain ⟨w, hw, hw₁, rfl⟩ := hz
  intro v hv
  refine h.cut s hs τ hτ f hf (fun u => if u ∈ e then w u else 0)
    ⟨fun u => ?_, fun u hu => if_neg fun h => hu (hes h), ?_⟩ ?_ v
    (by simpa [mem_coe.1 hv] using hw v hv)
  · split_ifs with hu; exacts [(hw u hu).le, le_rfl]
  · simp [Finset.sum_ite_mem, Finset.inter_eq_right.2 hes, hw₁]
  · simpa [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hes] using hzf

include h in
/-- The boundary covers the link. -/
theorem boundary_space : (⋃ e ∈ boundary R, convexHull ℝ (e : Set E)) = S.linkSet := by
  rw [← h.isTransverse.boundary_space]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun e he => ?_)
    (Set.iUnion₂_subset fun f hf => h.refinement.boundary_subset_space f hf)
  obtain ⟨f, hf, hef⟩ := h.refinement.boundary_exists_superset e he
  exact hef.trans (Set.subset_biUnion_of_mem (u := fun e : Finset E => convexHull ℝ (e : Set E)) hf)

include h in
/-- The inner points of an inner edge lie off the link. -/
theorem notMem_linkSet {e : Finset E} (he : e ∈ edges R) (hb : e ∉ boundary R) {m : E}
    (hm : m ∈ openFace e) : m ∉ S.linkSet := by
  rw [← h.boundary_space]
  intro hmem
  obtain ⟨b, hbR, hmb⟩ := Set.mem_iUnion₂.1 hmem
  obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 he
  obtain ⟨hb2, s', hs', hbs⟩ := mem_edges.1 (boundary_subset_edges hbR)
  have hint := h.refinement.isEmbedded.convexHull_inter s hs s' hs'
    ⟨by simpa using convexHull_mono (coe_subset.2 hes) (openFace_subset_convexHull _ hm),
      by simpa using convexHull_mono (coe_subset.2 hbs) hmb⟩
  have hes' : e ⊆ s' := (subset_of_mem_openFace (h.refinement.isEmbedded.affineIndependent s hs)
    hes inter_subset_left hm (by simpa using hint)).trans inter_subset_right
  have heb := subset_of_mem_openFace (h.refinement.isEmbedded.affineIndependent s' hs') hes' hbs
    hm hmb
  exact hb (eq_of_subset_of_card_le heb (by omega) ▸ hbR)

include h in
/-- **The edges of the graph.** The inner points of an edge of the graph off the boundary are
inside one triangle of the surface and one cell, which hold the edge. -/
theorem exists_openFace {e : Finset E} (he : e ∈ S.cutGraph R) (hb : e ∉ boundary R) {m : E}
    (hm : m ∈ openFace e) : m ∉ S.linkSet ∧ ∃ a ∈ T, ∃ τ ∈ S.triangles,
      m ∈ openFace a ∧ m ∈ openFace τ ∧ (e : Set E) ⊆ convexHull ℝ (a : Set E) ∧
      (e : Set E) ⊆ convexHull ℝ (τ : Set E) ∧ affineSpan ℝ (↑(a ∪ τ) : Set E) = ⊤ := by
  obtain ⟨he', τ, hτ, heτ⟩ := (mem_cutGraph.1 he).resolve_left hb
  have hlink := h.notMem_linkSet he' hb hm
  obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 he'
  obtain ⟨t, ht, hst⟩ := h.refinement.exists_superset s hs
  have hmt := hst (convexHull_mono (coe_subset.2 hes) (openFace_subset_convexHull _ hm))
  obtain ⟨a, hat, -, hma⟩ := exists_mem_openFace hmt
  obtain ⟨f, hfτ, -, hmf⟩ := exists_mem_openFace
    (convexHull_min heτ (convex_convexHull ℝ _) (openFace_subset_convexHull _ hm))
  obtain ⟨hcard, htop⟩ := h.isTransverse.transversal t ht τ hτ a hat f hfτ m hma hmf hlink
  have hef : (e : Set E) ⊆ convexHull ℝ (f : Set E) :=
    h.subset_of_mem hs hes hm hτ hfτ (openFace_subset_convexHull _ hmf)
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he2
  have hp : p ∈ convexHull ℝ (t : Set E) := hst (subset_convexHull ℝ _ (hes (by simp)))
  have hq : q ∈ convexHull ℝ (t : Set E) := hst (subset_convexHull ℝ _ (hes (by simp)))
  obtain ⟨w, hw, hw₁, hwm⟩ := hm
  rw [sum_pair hpq] at hw₁ hwm
  have hext := isExtreme_convexHull_face (h.isTransverse.isEmbedded.affineIndependent t ht) hat
  have hseg : m ∈ openSegment ℝ p q :=
    ⟨w p, w q, hw p (by simp), hw q (by simp), hw₁, hwm⟩
  have hpa := hext.left_mem_of_mem_openSegment hp hq (openFace_subset_convexHull _ hma) hseg
  have hqa := hext.left_mem_of_mem_openSegment hq hp (openFace_subset_convexHull _ hma)
    (by rwa [openSegment_symm])
  have h6 : a.card + f.card ≠ 5 := fun h5 => hpq
    (eq_of_five h5 (openFace_subset_convexHull _ hma) (openFace_subset_convexHull _ hmf) htop
      hpa hqa (hef (mem_coe.2 (mem_insert_self p {q})))
      (hef (mem_coe.2 (mem_insert_of_mem (mem_singleton_self q)))))
  have hta := card_le_card hat
  have hτf := card_le_card hfτ
  rw [h.isTransverse.isEmbedded.card_eq t ht] at hta
  rw [S.isEmbedded.card_eq τ hτ] at hτf
  obtain rfl : a = t := eq_of_subset_of_card_le hat
    (by rw [h.isTransverse.isEmbedded.card_eq t ht]; omega)
  obtain rfl : f = τ := eq_of_subset_of_card_le hfτ (by rw [S.isEmbedded.card_eq τ hτ]; omega)
  exact ⟨hlink, a, ht, f, hτ, hma, hmf,
    by simp [Set.insert_subset_iff, hpa, hqa], hef, htop⟩

include h in
/-- A triangle of the refinement does not lie in a cell. -/
theorem not_subset_convexHull {s τ : Finset E} (hs : s ∈ R) (hτ : τ ∈ S.triangles) :
    ¬ (s : Set E) ⊆ convexHull ℝ (τ : Set E) := by
  intro hsub
  obtain ⟨t, ht, hst⟩ := h.refinement.exists_superset s hs
  obtain ⟨z, hz⟩ := openFace_nonempty (s := s)
    (card_pos.1 (by rw [h.refinement.isEmbedded.card_eq s hs]; norm_num))
  obtain ⟨a, hat, -, hza⟩ := exists_mem_openFace (hst (openFace_subset_convexHull _ hz))
  have hzτ : z ∈ convexHull ℝ (τ : Set E) :=
    convexHull_min hsub (convex_convexHull ℝ _) (openFace_subset_convexHull _ hz)
  obtain ⟨f, hfτ, -, hzf⟩ := exists_mem_openFace hzτ
  have hzlink : z ∉ S.linkSet := by
    rw [← h.boundary_space]
    intro hmem
    obtain ⟨b, hbR, hzb⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨hb2, s', hs', hbs⟩ := mem_edges.1 (boundary_subset_edges hbR)
    have hint := h.refinement.isEmbedded.convexHull_inter s hs s' hs'
      ⟨by simpa using openFace_subset_convexHull _ hz,
        by simpa using convexHull_mono (coe_subset.2 hbs) hzb⟩
    have hss' := subset_of_mem_openFace (h.refinement.isEmbedded.affineIndependent s hs)
      subset_rfl inter_subset_left hz (by simpa using hint)
    have := card_le_card (subset_of_mem_openFace
      (h.refinement.isEmbedded.affineIndependent s' hs') (hss'.trans inter_subset_right) hbs
      hz hzb)
    rw [hb2, h.refinement.isEmbedded.card_eq s hs] at this
    omega
  obtain ⟨-, htop⟩ := h.isTransverse.transversal t ht τ hτ a hat f hfτ z hza hzf hzlink
  refine not_subset_convexHull_of_affineSpan_eq_top
    (h.refinement.isEmbedded.affineIndependent s hs)
    (h.isTransverse.isEmbedded.affineIndependent t ht)
    (by rw [h.refinement.isEmbedded.card_eq s hs, h.isTransverse.isEmbedded.card_eq t ht])
    (card_pos.1 (by rw [h.isTransverse.isEmbedded.card_eq t ht]; norm_num))
    (S.isEmbedded.card_eq τ hτ).le ((subset_convexHull ℝ _).trans hst) ?_ hsub
  exact top_le_iff.1 (htop ▸ affineSpan_mono ℝ (coe_subset.2 (union_subset_union hat hfτ)))

include h in
/-- The inner points of a triangle of the refinement lie off the cells. -/
theorem notMem_space {s : Finset E} (hs : s ∈ R) {z : E} (hz : z ∈ openFace s) :
    z ∉ S.space := fun hmem => by
  obtain ⟨τ, hτ, hzτ⟩ := Set.mem_iUnion₂.1 hmem
  exact h.not_subset_convexHull hs hτ (h.subset_of_mem hs subset_rfl hz hτ subset_rfl hzτ)

include h in
/-- **The sides of the graph.** -/
theorem exists_sided : ∃ side, Sided R (S.cutGraph R) side ∧
    ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S.parity z = 0) := by
  refine exists_sided_of_parity (Z := S.triangles) h.isTransverse.isEmbedded h.refinement
    (fun s hs τ hτ W hW hz => h.cut s hs τ hτ τ subset_rfl W hW hz) (fun s hs τ hτ hsub => ?_)
    (fun e => mem_cutGraph) (fun e he hb => ?_) S.parity_eq S.parity_flip
  · exact h.not_subset_convexHull hs hτ hsub
  · obtain ⟨m, hm⟩ := openFace_nonempty (s := e) (card_pos.1 (by
      rw [(mem_edges.1 ((mem_cutGraph.1 he).resolve_left hb).1).1]; norm_num))
    obtain ⟨-, a, ha, τ, hτ, hma, hmτ, -, -, htop⟩ := h.exists_openFace he hb hm
    exact ⟨m, hm, a, ha, τ, hτ, (S.isEmbedded.card_eq τ hτ).le, hma, hmτ,
      fun τ' hτ' h' => eq_of_mem_openFace hτ hτ' hmτ h', htop⟩

end IsCut

end Canon.Flyping.FrameCells
