import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Degree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The arcs of a cut disc on a face

The edges of a cut disc on a face form a graph in which the vertices on the rim of the face have
degree one and the others degree two. So every rim vertex is joined to exactly one other one.

## Main definitions

* `Canon.DiscPattern.faceGraph`: the graph of the edges on a face.

## Main results

* `Canon.DiscPattern.IsCutDisc.existsUnique_end`: the other end of an arc.
-/

noncomputable section

namespace Canon.DiscPattern

open Finset TriangleSurface

/-- In a finite graph of degrees one and two a vertex of degree one is joined to one other. -/
theorem existsUnique_reachable_degree_one {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : ∀ v, G.degree v = 1 ∨ G.degree v = 2) {v : α}
    (hv : G.degree v = 1) : ∃! w, w ≠ v ∧ G.degree w = 1 ∧ G.Reachable v w := by
  classical
  set C := G.connectedComponentMk v
  let H := C.toSimpleGraph
  have hmem : ∀ {u}, u ∈ C.supp ↔ G.Reachable v u := fun {u} => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun e => e.symm, fun e => e.symm⟩
  have hdeg : ∀ u : C, H.degree u = G.degree u := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← card_map (Function.Embedding.subtype (· ∈ C))]
    congr 1
    ext w
    simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype]
    refine ⟨fun ⟨w', hw', e⟩ => e ▸ hw', fun hw => ⟨⟨w, ?_⟩, hw, rfl⟩⟩
    exact hmem.2 ((hmem.1 u.2).trans hw.reachable)
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hcard := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at hcard
  change Fintype.card C ≤ H.edgeFinset.card + 1 at hcard
  have hleaf : ∑ u : C, H.degree u + (univ.filter fun u : C => G.degree u = 1).card =
      2 * Fintype.card C := by
    rw [card_filter, ← sum_add_distrib, show 2 * Fintype.card C = ∑ _u : C, 2 by simp [mul_comm]]
    exact sum_congr rfl fun u _ => by rcases h u with e | e <;> simp [hdeg u, e]
  have hpos : 0 < (univ.filter fun u : C => G.degree u = 1).card :=
    card_pos.2 ⟨⟨v, hmem.2 (SimpleGraph.Reachable.refl v)⟩, by simp [hv]⟩
  obtain ⟨p, q, hpq, hpq'⟩ := card_eq_two.1 (show (univ.filter fun u : C => G.degree u = 1).card = 2
    by omega)
  have hall : ∀ u (hu : G.Reachable v u), G.degree u = 1 → u = p.1 ∨ u = q.1 := fun u hu hu' => by
    have : (⟨u, hmem.2 hu⟩ : C) ∈ ({p, q} : Finset C) := hpq' ▸ mem_filter.2 ⟨mem_univ _, hu'⟩
    rcases mem_insert.1 this with e | e
    exacts [.inl (congrArg Subtype.val e), .inr (congrArg Subtype.val (mem_singleton.1 e))]
  have hget : ∀ r ∈ ({p, q} : Finset C), G.degree r.1 = 1 ∧ G.Reachable v r.1 := fun r hr =>
    ⟨(mem_filter.1 (hpq' ▸ hr : r ∈ univ.filter fun u : C => G.degree u = 1)).2, hmem.1 r.2⟩
  have hne : p.1 ≠ q.1 := fun e => hpq (Subtype.ext e)
  rcases hall v (SimpleGraph.Reachable.refl v) hv with e | e
  · exact ⟨q.1, ⟨e ▸ hne.symm, hget q (by simp)⟩, fun w ⟨hwv, hw, hvw⟩ =>
      (hall w hvw hw).resolve_left (e ▸ hwv)⟩
  · exact ⟨p.1, ⟨e ▸ hne, hget p (by simp)⟩, fun w ⟨hwv, hw, hvw⟩ =>
      (hall w hvw hw).resolve_right (e ▸ hwv)⟩

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {x : V → E} [DecidableEq E]
  {T T' : Finset (Finset E)}

open scoped Classical in
/-- The vertices of a set of triangles on a face. -/
def faceVerts (x : V → E) (T' : Finset (Finset E)) (F : Finset V) : Finset E :=
  {v ∈ vertices T' | v ∈ convexHull ℝ (x '' (F : Set V))}

omit [LinearOrder V] in
theorem mem_faceVerts {F : Finset V} {v : E} : v ∈ faceVerts x T' F ↔
    v ∈ vertices T' ∧ v ∈ convexHull ℝ (x '' (F : Set V)) := by
  classical
  simp [faceVerts]

/-- The edges of a set of triangles between its vertices on a face. -/
def faceGraph (x : V → E) (T' : Finset (Finset E)) (F : Finset V) :
    SimpleGraph (faceVerts x T' F) where
  Adj u v := ({u.1, v.1} : Finset E) ∈ edges T'
  symm := ⟨fun u v (h : ({u.1, v.1} : Finset E) ∈ edges T') => pair_comm u.1 v.1 ▸ h⟩
  loopless := ⟨fun u h => by simpa using (TriangleSurface.mem_edges.1 h).1⟩

instance (x : V → E) (T' : Finset (Finset E)) (F : Finset V) :
    DecidableRel (faceGraph x T' F).Adj :=
  fun u v => inferInstanceAs (Decidable (({u.1, v.1} : Finset E) ∈ edges T'))

omit [LinearOrder V] in
theorem degree_faceGraph {F : Finset V} (v : faceVerts x T' F) :
    (faceGraph x T' F).degree v = (faceNbrs x T' F v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_map (Function.Embedding.subtype (· ∈ faceVerts x T' F))]
  congr 1
  ext w
  simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype, mem_faceNbrs]
  refine ⟨fun ⟨w', hw', e⟩ => e ▸ ⟨hw', (mem_faceVerts.1 w'.2).2⟩, fun ⟨hw, hwF⟩ =>
    ⟨⟨w, mem_faceVerts.2 ⟨edge_subset_vertices hw (by simp), hwF⟩⟩, hw, rfl⟩⟩

/-- A point on the rim of a face. -/
def OnRim (x : V → E) (F : Finset V) (v : E) : Prop :=
  ∃ e, e ⊆ F ∧ e.card = 2 ∧ v ∈ convexHull ℝ (x '' (e : Set V))

namespace IsCutDisc

variable {hK : K.IsEmbeddedAt x} (h : IsCutDisc hK T T') {F : Finset V}
include h

/-- Rim vertices have degree one, the other vertices degree two. -/
theorem degree_faceGraph_eq (hF : F ∈ K.triangles) (v : faceVerts x T' F) :
    ((faceGraph x T' F).degree v = 1 ∧ OnRim x F v) ∨
      ((faceGraph x T' F).degree v = 2 ∧ ¬OnRim x F v) := by
  obtain ⟨hv, hvF⟩ := mem_faceVerts.1 v.2
  obtain ⟨s, hs, hFs, hF3⟩ := K.mem_triangles.1 hF
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ s, s.erase a = F := by
    obtain ⟨a, ha⟩ := card_eq_one.1 (show (s \ F).card = 1 by
      rw [card_sdiff_of_subset hFs, hF3, K.card_of_mem s hs])
    refine ⟨a, (mem_sdiff.1 (ha ▸ mem_singleton_self a)).1, ?_⟩
    rw [erase_eq, ← ha, Finset.sdiff_sdiff_eq_self hFs]
  rw [degree_faceGraph]
  obtain ⟨hn, h0⟩ := (hK.mem_convexHull_iff hs (erase_subset _ _)).1 hvF
  by_cases hb : ∃ b ∈ s.erase a, hK.coord hs b v = 0
  · obtain ⟨b, hb, hb0⟩ := hb
    exact .inl ⟨h.card_faceNbrs_of_rim hs ha hv hvF hb hb0, (s.erase a).erase b, erase_subset _ _,
      by simp [hb, ha, K.card_of_mem s hs], (h.mem_edge_of_coord_eq_zero hs ha hv hvF hb hb0).1⟩
  · refine .inr ⟨h.card_faceNbrs_of_interior hs ha hv hvF fun b hb' e => hb ⟨b, hb', e⟩, ?_⟩
    rintro ⟨e, heF, he2, hve⟩
    obtain ⟨b, hb', hbe⟩ := exists_mem_notMem_of_card_lt_card
      (show e.card < (s.erase a).card by simp [he2, ha, K.card_of_mem s hs])
    exact hb ⟨b, hb', ((hK.mem_convexHull_iff hs (heF.trans hFs)).1 hve).2 b
      (mem_of_mem_erase hb') hbe⟩

/-- A rim vertex is joined on the face to exactly one other rim vertex. -/
theorem existsUnique_end (hF : F ∈ K.triangles) (v : faceVerts x T' F) (hv : OnRim x F v) :
    ∃! w : faceVerts x T' F, w ≠ v ∧ OnRim x F w ∧ (faceGraph x T' F).Reachable v w := by
  have hiff : ∀ u, (faceGraph x T' F).degree u = 1 ↔ OnRim x F u := fun u => by
    rcases h.degree_faceGraph_eq hF u with ⟨e, hu⟩ | ⟨e, hu⟩ <;> simp [e, hu]
  simpa only [hiff] using existsUnique_reachable_degree_one
    (fun u => (h.degree_faceGraph_eq hF u).imp And.left And.left) ((hiff v).2 hv)

end IsCutDisc

end Canon.DiscPattern
