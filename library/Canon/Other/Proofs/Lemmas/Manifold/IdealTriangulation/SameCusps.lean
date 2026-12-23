import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BaseState
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CrossingDescent
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceCuts
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitFree
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Transversality

/-!
# Triangulations with the same cusp pairs are re-indexings

If each edge of one ideal triangulation has the cusp pairs of an edge of another, matched by a
bijection, then an isotopy relative to the marked points makes the two transverse, a second one
removes all crossings, and a third one carries each edge, now in one face, onto the side between
its corners.

## Main results

* `Canon.IdealTriangulation.isReindexing_of_cuspPairs_eq`
-/

noncomputable section

open scoped Manifold
open Set

namespace Canon.IdealTriangulation

open FareyCusp

variable {S : MarkedSurface} {T T' : IdealTriangulation S} [TopologicalSpace ModularWord]
  [DiscreteTopology ModularWord] {σ : Fin T'.numEdges ≃ Fin T.numEdges}
  (h : ∀ i, T.cuspPairs T.fareyCocycle (T'.edge i) = T.cuspPairs T.fareyCocycle (T.edge (σ i)))

include h

/-- A matched edge has a lift along a Farey edge. -/
lemma exists_liftJoins_isEdge_of_cuspPairs_eq (i : Fin T'.numEdges) :
    ∃ G c c', T.LiftJoins T.fareyCocycle (T'.edge i) G c c' ∧
      IsEdge (T.cuspFarey c) (T.cuspFarey c') := by
  obtain ⟨z, hz⟩ := cuspPairs_nonempty (T := T) (w := T.fareyCocycle) (T'.edge i)
  have hz' : z ∈ T.cuspPairs T.fareyCocycle (T.edge (σ i)) := h i ▸ hz
  obtain ⟨G, c, c', hG, rfl⟩ := hz
  obtain ⟨L, e, e', hL, he⟩ := hz'
  refine ⟨G, c, c', hG, ?_⟩
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [T.isEdge_of_liftJoins_edge hL, (T.isEdge_of_liftJoins_edge hL).symm]

/-- Interior edges are matched with interior edges. -/
lemma isInterior_of_cuspPairs_eq {i : Fin T'.numEdges} (hi : (T'.edge i).IsInterior) :
    (T.edge (σ i)).IsInterior := by
  refine (T.edge _).isInterior_or_isBoundary.resolve_right fun hb => ?_
  obtain ⟨j, hj⟩ := T'.exists_edge_inner_eq T hb
  obtain ⟨z, hz⟩ := cuspPairs_nonempty (T := T) (w := T.fareyCocycle) (T'.edge i)
  have hj' : z ∈ T.cuspPairs T.fareyCocycle (T'.edge j) := by
    rw [← cuspPairs_eq_of_isotopicToId .refl ((image_id _).trans hj), ← h i]
    exact hz
  obtain rfl := edge_eq_of_mem_cuspPairs hz hj'
  obtain ⟨x, hx⟩ := (T'.edge i).inner_nonempty
  exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hi hx) (hb (hj ▸ hx))

/-- A boundary edge is matched with itself. -/
lemma inner_eq_of_cuspPairs_eq {i : Fin T'.numEdges} (hi : (T'.edge i).IsBoundary) :
    (T'.edge i).inner = (T.edge (σ i)).inner := by
  obtain ⟨j, hj⟩ := T.exists_edge_inner_eq T' hi
  obtain ⟨z, hz⟩ := cuspPairs_nonempty (T := T) (w := T.fareyCocycle) (T.edge j)
  have hi' : z ∈ T.cuspPairs T.fareyCocycle (T.edge (σ i)) := by
    rw [← h i, cuspPairs_eq_of_isotopicToId .refl ((image_id _).trans hj)]
    exact hz
  rw [hj, edge_eq_of_mem_cuspPairs hz hi']

/-- An interior edge moved off all hits runs in one face between the corners at the ends of a side
along the edge matched with it. -/
lemma exists_side_of_edgeHits_eq_empty {ψ : S.carrier ≃ₜ S.carrier}
    (hψ : MarkedSurface.IsIsotopicToId ψ) {i : Fin T'.numEdges}
    (hfree : T.edgeHits (ψ ∘ T'.edge i) = ∅) :
    ∃ (d : Fin T.numFaces × Fin 3) (z : ℝ → EuclideanSpace ℝ (Fin 2)),
      T.side d.1 d.2 = σ i ∧ T.IsFacePiece (ψ ∘ T'.edge i) d.1 0 1 z ∧
      (z 0 = stdTriangleVertex d.2 ∧ z 1 = stdTriangleVertex (d.2 + 1) ∨
        z 0 = stdTriangleVertex (d.2 + 1) ∧ z 1 = stdTriangleVertex d.2) := by
  have hγ : IsMarkedPath (ψ ∘ T'.edge i) :=
    (T'.edge i).isMarkedPath.comp ψ fun p hp => hψ.apply_marked hp
  obtain ⟨f, z, hz⟩ := exists_isFacePiece hγ (by constructor <;> rw [hfree] <;> simp) le_rfl
    zero_lt_one le_rfl (.inl rfl) (.inl rfl) fun s _ hs => by rw [hfree] at hs; exact hs
  obtain ⟨G, c, c', hG, he⟩ := exists_liftJoins_isEdge_of_cuspPairs_eq h i
  obtain ⟨G', hG'⟩ := hG.exists_comp_isotopicToId (T'.edge i).isMarkedPath hψ
  have hne := hz.ends_ne_of_isEdge hγ hG' he
  obtain ⟨n, hn⟩ := hz.exists_vertex_eq (left_mem_Icc.2 zero_le_one) hγ.zero_mem
  obtain ⟨n', hn'⟩ := hz.exists_vertex_eq (right_mem_Icc.2 zero_le_one) hγ.one_mem
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, n = k ∧ n' = k + 1 ∨ n = k + 1 ∧ n' = k :=
    (show ∀ a b : Fin 3, a ≠ b → ∃ k, a = k ∧ b = k + 1 ∨ a = k + 1 ∧ b = k by decide) n n'
      fun e => hne (by rw [hn, hn', e])
  -- a lift between these corners
  obtain ⟨L, hL⟩ := hz.exists_liftJoins hγ hn hn' (1 : ModularWord) (w := T.fareyCocycle)
  obtain ⟨L', hL'⟩ := hL.exists_comp_isotopicToId hγ hψ.symm
  have hmem : s(T.cuspMk T.fareyCocycle f n 1, T.cuspMk T.fareyCocycle f n' 1) ∈
      T.cuspPairs T.fareyCocycle (T'.edge i) :=
    ⟨L', _, _, hL'.congr fun s _ => ψ.symm_apply_apply _, rfl⟩
  have hside : s(T.cuspMk T.fareyCocycle f n 1, T.cuspMk T.fareyCocycle f n' 1) ∈
      T.cuspPairs T.fareyCocycle (T.edge (T.side f k)) := by
    rw [T.cuspPairs_edge]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨1, rfl⟩, ⟨1, Sym2.eq_swap⟩]
  refine ⟨(f, k), z, edge_eq_of_mem_cuspPairs hside (h i ▸ hmem), hz, ?_⟩
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [.inl ⟨hn, hn'⟩, .inr ⟨hn, hn'⟩]

/-- **The same cusp pairs give a re-indexing**: if the edges of `T'` have the cusp pairs of those
of `T` along a bijection, one isotopy relative to the marked points carries them onto those. -/
theorem isReindexing_of_cuspPairs_eq : IsReindexing T T' σ := by
  obtain ⟨φ, hφ, htr⟩ := exists_isIsotopicToId_forall_isTransverse T T'
  obtain ⟨ψ, hψ, hfree⟩ := exists_isIsotopicToId_forall_edgeHits_eq_empty T T'
    (fun i _ => exists_liftJoins_isEdge_of_cuspPairs_eq h i) hφ htr
  choose d z hd hz hends using fun i : {i // (T'.edge i).IsInterior} =>
    exists_side_of_edgeHits_eq_empty h hψ (hfree i.1 i.2)
  obtain ⟨χ, hχ, hχe⟩ := T.exists_isIsotopicToId_forall_pieces_to_edges
    (fun i : {i // (T'.edge i).IsInterior} => ψ ∘ T'.edge i.1) d z
    (fun i => (hd i).symm ▸ isInterior_of_cuspPairs_eq h i.2)
    (fun i j e => Subtype.ext (σ.injective (by rw [← hd i, ← hd j]; exact e)))
    (fun i => (T'.edge i.1).isMarkedPath.comp ψ fun p hp => hψ.apply_marked hp) hz hends
    fun i j hij => by
      simp only [image_comp]
      exact (disjoint_image_iff ψ.injective).2 (T'.edge_disjoint (Subtype.coe_ne_coe.2 hij))
  refine ⟨ψ.trans χ, hψ.trans hχ, fun i => ?_⟩
  rcases (T'.edge i).isInterior_or_isBoundary with hi | hi
  · have := hχe ⟨i, hi⟩
    rw [hd, image_comp] at this
    rw [← this]
    exact image_comp χ ψ _
  · rw [T'.image_inner_of_isBoundary (hψ.trans hχ) hi]
    exact inner_eq_of_cuspPairs_eq h hi

end Canon.IdealTriangulation

end
