import Canon.Lemmas.Graph.TreeRank

/-!
# Maximal forests in a finite multigraph

* `Graph.maximal_isAcyclic_iff`: a forest is maximal when it has the rank of the graph.
* `Graph.maximal_isAcyclic_iff_isSpanningTree`: in a connected graph these are the spanning trees.
-/

namespace Graph

variable {α β : Type*} {G F : Graph α β}

/-- The edges of a forest are as many as its rank. -/
theorem IsSpanningSubgraph.isAcyclic_iff_rank (hV : V(G).Finite) (hE : E(G).Finite) (hF : F ≤s G) :
    F.IsAcyclic ↔ G.rank E(F) = E(F).ncard := by
  have hsub : E(F) ⊆ E(G) := hF.le.edgeSet_mono
  have hfin : E(F).Finite := hE.subset hsub
  have hcoe : (hfin.toFinset : Set β) = E(F) := hfin.coe_toFinset
  have h := isAcyclic_restrict_iff_rank_eq_card (S := hfin.toFinset) hV (by rwa [hcoe])
  rw [hcoe, ← hF.eq_restrict_edgeSet] at h
  rw [h, Set.ncard_eq_toFinset_card E(F) hfin]

/-- If no single edge raises the rank of a set of edges then it has the rank of the graph. -/
theorem rank_eq_rank_edgeSet_of_forall_insert (hV : V(G).Finite) (hE : E(G).Finite) {A : Set β}
    (hA : A ⊆ E(G)) (h : ∀ e ∈ E(G), G.rank (insert e A) = G.rank A) :
    G.rank A = G.rank E(G) := by
  classical
  have key : ∀ B : Finset β, (B : Set β) ⊆ E(G) → G.rank (A ∪ B) = G.rank A := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert e B _ ih =>
      intro hB
      rw [Finset.coe_insert, Set.insert_subset_iff] at hB
      rw [Finset.coe_insert, Set.union_insert,
        rank_insert_eq_of_subset hV Set.subset_union_left (h e hB.1), ih hB.2]
  have := key hE.toFinset (by rw [hE.coe_toFinset])
  rw [hE.coe_toFinset, Set.union_eq_self_of_subset_left hA] at this
  exact this.symm

/-- **A forest is maximal when it has the rank of the graph.** -/
theorem maximal_isAcyclic_iff (hV : V(G).Finite) (hE : E(G).Finite) :
    Maximal (fun F => F ≤s G ∧ F.IsAcyclic) F ↔
      F ≤s G ∧ F.IsAcyclic ∧ G.rank E(F) = G.rank E(G) := by
  constructor
  · rintro ⟨⟨hF, hac⟩, hmax⟩
    refine ⟨hF, hac, ?_⟩
    have hsub : E(F) ⊆ E(G) := hF.le.edgeSet_mono
    refine rank_eq_rank_edgeSet_of_forall_insert hV hE hsub fun e he => ?_
    by_contra hne
    have h1 := rank_insert_le hV E(F) e
    have h2 := rank_le_rank_of_subset hV (Set.subset_insert e E(F))
    have heF : e ∉ E(F) := fun h => hne (by rw [Set.insert_eq_of_mem h])
    have hF' := G.restrict_isSpanningSubgraph (insert e E(F))
    have hE' : E(G.restrict (insert e E(F))) = insert e E(F) := by
      rw [edgeSet_restrict, Set.inter_eq_right]
      exact Set.insert_subset he hsub
    have hac' : (G.restrict (insert e E(F))).IsAcyclic := by
      rw [hF'.isAcyclic_iff_rank hV hE, hE', Set.ncard_insert_of_notMem heF (hE.subset hsub),
        ← (hF.isAcyclic_iff_rank hV hE).1 hac]
      omega
    have hle : F ≤ G.restrict (insert e E(F)) := by
      conv_lhs => rw [hF.eq_restrict_edgeSet]
      exact restrict_mono_right G (Set.subset_insert e E(F))
    have := (hmax ⟨hF', hac'⟩ hle).edgeSet_mono
    rw [hE'] at this
    exact heF (this (Set.mem_insert e _))
  · rintro ⟨hF, hac, hr⟩
    refine ⟨⟨hF, hac⟩, fun F' ⟨hF', hac'⟩ hle => ?_⟩
    have h1 := (hF.isAcyclic_iff_rank hV hE).1 hac
    have h2 := (hF'.isAcyclic_iff_rank hV hE).1 hac'
    have h3 := rank_le_rank_of_subset hV hF'.le.edgeSet_mono
    have h4 : E(F) = E(F') := Set.eq_of_subset_of_ncard_le hle.edgeSet_mono (by omega)
      (hE.subset hF'.le.edgeSet_mono)
    rw [hF.eq_restrict_edgeSet, hF'.eq_restrict_edgeSet, h4]

/-- **The maximal forests of a connected graph are its spanning trees.** -/
theorem maximal_isAcyclic_iff_isSpanningTree (hV : V(G).Finite) (hE : E(G).Finite)
    (hG : G.Connected) : Maximal (fun F => F ≤s G ∧ F.IsAcyclic) F ↔ F.IsSpanningTree G := by
  rw [maximal_isAcyclic_iff hV hE]
  have hc := connected_iff_numComponentsB_eq_one.1 hG
  constructor
  · rintro ⟨hF, hac, hr⟩
    refine ⟨hF, connected_iff_numComponentsB_eq_one.2 ?_, hac⟩
    rw [hF.eq_restrict_edgeSet]
    exact (rank_eq_rank_edgeSet_iff_of_connected hV hc _).1 hr
  · rintro ⟨hF, hconn, hac⟩
    refine ⟨hF, hac, (rank_eq_rank_edgeSet_iff_of_connected hV hc _).2 ?_⟩
    rw [← hF.eq_restrict_edgeSet]
    exact connected_iff_numComponentsB_eq_one.1 hconn

/-- **A set of edges of full rank contains a maximal forest.** -/
theorem exists_maximal_isAcyclic (hV : V(G).Finite) (hE : E(G).Finite) {A : Set β}
    (hA : A ⊆ E(G)) (hr : G.rank A = G.rank E(G)) :
    ∃ F, Maximal (fun F => F ≤s G ∧ F.IsAcyclic) F ∧ E(F) ⊆ A := by
  classical
  have hAf : A.Finite := hE.subset hA
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image
    (hAf.toFinset.powerset.filter fun B : Finset β => G.rank (B : Set β) = B.card) Finset.card
    ⟨∅, by simp [rank_empty_eq_zero]⟩
  rw [Finset.mem_filter, Finset.mem_powerset, Set.Finite.subset_toFinset] at hB
  obtain ⟨hBA, hBr⟩ := hB
  have hF := G.restrict_isSpanningSubgraph (B : Set β)
  have hEF : E(G.restrict (B : Set β)) = B := by
    rw [edgeSet_restrict, Set.inter_eq_right]
    exact hBA.trans hA
  have key : ∀ D : Finset β, (D : Set β) ⊆ A → G.rank (B ∪ D : Set β) = G.rank (B : Set β) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert e D _ ih =>
      intro hD
      rw [Finset.coe_insert, Set.insert_subset_iff] at hD
      rw [Finset.coe_insert, Set.union_insert,
        rank_insert_eq_of_subset hV Set.subset_union_left ?_, ih hD.2]
      by_contra hne
      have h1 := rank_insert_le hV (B : Set β) e
      have h2 := rank_le_rank_of_subset hV (Set.subset_insert e (B : Set β))
      have heB : e ∉ B := fun h => hne (by rw [Set.insert_eq_of_mem (Finset.mem_coe.2 h)])
      have h3 := hmax (insert e B) (by
        rw [Finset.mem_filter, Finset.mem_powerset, Set.Finite.subset_toFinset, Finset.coe_insert,
          Finset.card_insert_of_notMem heB]
        exact ⟨Set.insert_subset hD.1 hBA, by omega⟩)
      rw [Finset.card_insert_of_notMem heB] at h3
      omega
  refine ⟨G.restrict (B : Set β), (maximal_isAcyclic_iff hV hE).2 ⟨hF, ?_, ?_⟩,
    hEF.trans_subset hBA⟩
  · rw [hF.isAcyclic_iff_rank hV hE, hEF, hBr, Set.ncard_coe_finset]
  · have := key hAf.toFinset (by rw [hAf.coe_toFinset])
    rw [hAf.coe_toFinset, Set.union_eq_self_of_subset_left hBA] at this
    rw [hEF, ← this, hr]

end Graph
