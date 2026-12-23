import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.VertexLink

/-!
# The links of the triangles of a combinatorial 4-manifold

The link of a triangle is a circle: a connected graph with two neighbours at each vertex.

## Main results

* `Canon.OrientedCombinatorialFourManifold.connected_linkGraph_triangle`
* `Canon.OrientedCombinatorialFourManifold.ncard_neighborSet_linkGraph_triangle`
-/

noncomputable section

namespace Canon.OrientedCombinatorialFourManifold

open SimplicialComplex

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)

/-- No simplex has more than five vertices. -/
theorem card_le_five {s : Finset V} (hs : s ∈ W.faces) : s.card ≤ 5 := by
  obtain ⟨v, hv⟩ := (W.isRelLowerSet_faces hs).1
  rcases le_or_gt s.card 1 with h | h
  · omega
  obtain ⟨c, hc⟩ := W.exists_map_linkEmb_eq v hs hv
  have hcard : c.card = s.card - 1 := by
    rw [← Finset.card_map (W.linkEmb v), hc, Finset.card_erase_of_mem hv]
  have h4 := (W.vertexLinkManifold v).isSingularManifold.card_le c
    ⟨Finset.card_pos.1 (by omega), by rw [hc, Finset.insert_erase hv]; exact hs⟩
  omega

/-- The link of a triangle is the link of the opposite edge in the link of one of its vertices. -/
theorem exists_linkGraph_iso_triangle (F : W.Simplex 2) :
    ∃ (v : V) (c : Finset (Fin (W.linkSize v))), c ∈ (W.vertexLinkManifold v).faces ∧ c.card = 2 ∧
      Nonempty (linkGraph (W.vertexLinkManifold v).toAbstractSimplicialComplex c ≃g
        linkGraph W.toAbstractSimplicialComplex F.vertices) := by
  have hF : F.vertices ∈ W.faces := F.2.2
  have hv : F.1 0 ∈ F.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  set v := F.1 0
  obtain ⟨c, hc⟩ := W.exists_map_linkEmb_eq v hF hv
  have hins : insert v (c.map (W.linkEmb v)) = F.vertices := by rw [hc, Finset.insert_erase hv]
  have hcard : c.card = 2 := by
    rw [← Finset.card_map (W.linkEmb v), hc, Finset.card_erase_of_mem hv,
      OrderedSimplicialComplex.Simplex.card_vertices]
  have hne : c.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨v, c, ⟨hne, hins.symm ▸ hF⟩, hcard, ?_⟩
  have hface : ∀ u : Finset (Fin (W.linkSize v)), insert v (u.map (W.linkEmb v)) ∈ W.faces →
      u.Nonempty → u ∈ (W.vertexLinkManifold v).faces := fun _ h h' => ⟨h', h⟩
  have hmem : ∀ j, j ∈ linkVertices (W.vertexLinkManifold v).toAbstractSimplicialComplex c →
      W.linkEmb v j ∈ linkVertices W.toAbstractSimplicialComplex F.vertices := fun j hj => by
    refine ⟨fun h => ?_, ?_⟩
    · rw [← hins, Finset.mem_insert] at h
      exact h.elim (W.linkEmb_ne v j) fun h => hj.1 ((Finset.mem_map' _).1 h)
    · have := hj.2.2
      rwa [Finset.map_insert, Finset.insert_comm, hins] at this
  let g : linkVertices (W.vertexLinkManifold v).toAbstractSimplicialComplex c →
      linkVertices W.toAbstractSimplicialComplex F.vertices :=
    fun j => ⟨W.linkEmb v j.1, hmem _ j.2⟩
  have hg : Function.Bijective g := by
    refine ⟨fun j j' h => Subtype.ext ((W.linkEmb v).injective (congrArg Subtype.val h : _)),
      fun x => ?_⟩
    have hxv : x.1 ≠ v := fun h => x.2.1 (h.symm ▸ hv)
    obtain ⟨j, hj⟩ : x.1 ∈ Set.range (W.linkEmb v) := by
      rw [W.range_linkEmb]
      exact ⟨by simpa using hxv, (W.isRelLowerSet_faces x.2.2).2
        (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 hv))
        (Finset.insert_nonempty _ _)⟩
    refine ⟨⟨j, fun h => ?_, Finset.insert_nonempty _ _, ?_⟩, Subtype.ext hj⟩
    · have h' : W.linkEmb v j ∈ F.vertices :=
        hins ▸ Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h)
      exact x.2.1 (hj ▸ h')
    · rw [Finset.map_insert, Finset.insert_comm, hins, hj]
      exact x.2.2
  refine ⟨⟨Equiv.ofBijective g hg, fun {a b} => ?_⟩⟩
  have key : ∀ a b : Fin (W.linkSize v),
      insert (W.linkEmb v a) (insert (W.linkEmb v b) F.vertices) ∈ W.faces ↔
        insert a (insert b c) ∈ (W.vertexLinkManifold v).faces := fun a b => by
    rw [← hins, ← Finset.insert_comm v, ← Finset.map_insert, ← Finset.insert_comm v,
      ← Finset.map_insert]
    exact ⟨fun h => hface _ h (Finset.insert_nonempty _ _), And.right⟩
  simp [linkGraph, g, key, Subtype.ext_iff, (W.linkEmb v).injective.eq_iff]

/-- The link of a triangle is connected. -/
theorem connected_linkGraph_triangle (F : W.Simplex 2) :
    (linkGraph W.toAbstractSimplicialComplex F.vertices).Connected := by
  obtain ⟨v, c, hc, hcard, ⟨i⟩⟩ := W.exists_linkGraph_iso_triangle F
  exact i.connected_iff.1
    ((W.vertexLinkManifold v).isSingularManifold.edge_link_connected c hc hcard)

/-- In the link of a triangle each vertex has two neighbours. -/
theorem ncard_neighborSet_linkGraph_triangle (F : W.Simplex 2)
    (x : linkVertices W.toAbstractSimplicialComplex F.vertices) :
    ((linkGraph W.toAbstractSimplicialComplex F.vertices).neighborSet x).ncard = 2 := by
  obtain ⟨v, c, hc, hcard, ⟨i⟩⟩ := W.exists_linkGraph_iso_triangle F
  refine Eq.trans ?_
    ((W.vertexLinkManifold v).isSingularManifold.edge_link_degree c hc hcard (i.symm x))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (i.symm.mapNeighborSet x)

end Canon.OrientedCombinatorialFourManifold

end
