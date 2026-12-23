import Canon.Lemmas.Links3.Proofs.PrincipalGraph.GraphPairRecord

/-!
# The order of the vertices of a finite graph pair

The data of a finite graph pair list the vertices of every depth in some order.  Two finite graph
pairs which differ only in these orders have the same translated extensions.

## Main results

* `Published3.Links.GraphPairRecord.IsRelabelling.isTranslatedExtension`
-/

namespace Published3.Links.GraphPairRecord

open FiniteGraphPair

universe u

variable {P Q : FiniteGraphPair} {π : Bool → List (List ℕ)} {W : Bool → Type u} {Γ : GraphPair W}

/-- The lists `π` give, depth by depth, the places in the data `P` of the vertices that the data `Q`
list. -/
structure IsRelabelling (P Q : FiniteGraphPair) (π : Bool → List (List ℕ)) : Prop where
  /-- All graphs have the same number of depths. -/
  length_eq : ∀ s s', (Q.rows s).length = (P.rows s').length
  /-- A depth has the same number of vertices in both data. -/
  size_eq : ∀ s, ∀ k ≤ (P.rows s).length, levelSize (Q.rows s) k = levelSize (P.rows s) k
  /-- The places of a depth are listed once each. -/
  perm : ∀ s, ∀ k ≤ (P.rows s).length,
    ((π s).getD k []).Perm (List.range (levelSize (P.rows s) k))
  /-- The edges agree. -/
  edges_eq : ∀ s, ∀ k < (P.rows s).length, ∀ i < levelSize (P.rows s) k,
    ∀ j < levelSize (P.rows s) (k + 1), Q.edges s k i j =
      P.edges s k (((π s).getD k []).getD i 0) (((π s).getD (k + 1) []).getD j 0)
  /-- The duals at the odd depths agree. -/
  odd : ∀ k ≤ (P.rows true).length, ¬ Even k → (π true).getD k [] = (π false).getD k []
  /-- The duals at the even depths agree. -/
  even : ∀ s, ∀ k ≤ (P.rows s).length, Even k → ∀ i < levelSize (P.rows s) k,
    P.dualPlace s k (((π s).getD k []).getD i 0) = ((π s).getD k []).getD (Q.dualPlace s k i) 0

/-- The vertices of a record, in the order of other data. -/
theorem IsRecord.exists_relabel {t : ℕ} {c : ∀ s, ℕ → W s} {lv : ∀ s, ℕ → List (W s)}
    (h : IsRecord P Γ t c lv) (hπ : IsRelabelling P Q π) : ∃ lv, IsRecord Q Γ t c lv := by
  have hlen (s) (k : ℕ) (hk : k ≤ (Q.rows s).length) (s') : k ≤ (P.rows s').length :=
    hπ.length_eq s s' ▸ hk
  let kv (s) (k : ℕ) : List (W s) := ((π s).getD k []).map fun i => (lv s k).getD i (c s 0)
  have hperm (s) (k : ℕ) (hk : k ≤ (P.rows s).length) : (kv s k).Perm (lv s k) := by
    refine ((hπ.perm s k hk).map _).trans (.of_eq (List.ext_getElem ?_ fun i hi hi' => ?_))
    · rw [List.length_map, List.length_range, h.length_eq s k hk]
    · rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi']
  have hsize (s) (k : ℕ) (hk : k ≤ (P.rows s).length) :
      ((π s).getD k []).length = levelSize (P.rows s) k := by
    rw [(hπ.perm s k hk).length_eq, List.length_range]
  -- the vertex at a place of the new lists
  have key (s) (k : ℕ) (hk : k ≤ (P.rows s).length) (j : ℕ) (hj : j < levelSize (P.rows s) k) :
      (kv s k)[j]? = (lv s k)[((π s).getD k []).getD j 0]? := by
    have hj' : j < ((π s).getD k []).length := hsize s k hk ▸ hj
    have hi : ((π s).getD k [])[j] < (lv s k).length := by
      rw [h.length_eq s k hk]
      exact List.mem_range.1 ((hπ.perm s k hk).mem_iff.1 (List.getElem_mem hj'))
    rw [List.getElem?_map, List.getElem?_eq_getElem hj', List.getD_eq_getElem _ _ hj',
      List.getElem?_eq_getElem hi, Option.map_some, List.getD_eq_getElem _ _ hi]
  have hlt (s) (k : ℕ) (hk : k ≤ (P.rows s).length) {j : ℕ} {v : W s}
      (hv : (kv s k)[j]? = some v) : j < levelSize (P.rows s) k := by
    have := (List.getElem?_eq_some_iff.1 hv).1
    rwa [(hperm s k hk).length_eq, h.length_eq s k hk] at this
  refine ⟨kv, h.chain, h.chain_adj, fun s k hk => ?_, fun s k hk v => ?_, fun s k hk => ?_,
    fun s k hk j j' p w hp hw => ?_, fun s k hk hn j v hv => ?_, fun s k hk he j v hv => ?_⟩
  · exact (hperm s k (hlen s k hk s)).nodup_iff.2 (h.nodup s k (hlen s k hk s))
  · exact (hperm s k (hlen s k hk s)).mem_iff.trans (h.mem_iff s k (hlen s k hk s) v)
  · rw [(hperm s k (hlen s k hk s)).length_eq, h.length_eq s k (hlen s k hk s),
      hπ.size_eq s k (hlen s k hk s)]
  · have hk' : k < (P.rows s).length := hπ.length_eq s s ▸ hk
    have hj := hlt s k hk'.le hp
    have hj' := hlt s (k + 1) hk' hw
    rw [key s k hk'.le j hj] at hp
    rw [key s (k + 1) hk' j' hj'] at hw
    rw [hπ.edges_eq s k hk' j hj j' hj']
    exact h.adj s k hk' _ _ p w hp hw
  · have hk' := hlen s k hk
    have hj := hlt s k (hk' s) hv
    rw [key s k (hk' s) j hj] at hv
    obtain ⟨w, hw, hd⟩ := h.odd s k (hk' s) hn _ v hv
    refine ⟨w, ?_, hd⟩
    have hπ' : ((π s).getD k []) = (π !s).getD k [] := by
      cases s
      exacts [(hπ.odd k (hk' true) hn).symm, hπ.odd k (hk' true) hn]
    rwa [key (!s) k (hk' _) j (by rwa [← hsize _ k (hk' _), ← hπ', hsize _ k (hk' _)]), ← hπ']
  · have hk' := hlen s k hk s
    have hj := hlt s k hk' hv
    rw [key s k hk' j hj] at hv
    obtain ⟨w, hw, hd⟩ := h.even s k hk' he _ v hv
    rw [hπ.even s k hk' he j hj] at hw
    obtain ⟨i, hi, hi', -⟩ := (Q.duals_duals s k hk he).2 j (by rwa [hπ.size_eq s k hk'])
    have hdual : Q.dualPlace s k j < levelSize (P.rows s) k := by
      rwa [dualPlace, hi', Nat.add_sub_cancel, ← hπ.size_eq s k hk']
    exact ⟨w, (key s k hk' _ hdual).trans hw, hd⟩

/-- **The order of the vertices.**  Finite graph pairs whose data differ only in the order of the
vertices have the same translated extensions. -/
theorem IsRelabelling.isTranslatedExtension (hπ : IsRelabelling P Q π)
    (hne : ∀ s, levelSize (P.rows s) (P.rows s).length ≠ 0)
    (h : P.toGraphPair.IsTranslatedExtension Γ) : Q.toGraphPair.IsTranslatedExtension Γ := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨c, lv, hr⟩ := exists_isRecord hne ht
  obtain ⟨kv, hk⟩ := hr.exists_relabel hπ
  exact ⟨t, hk.isExtension ((hπ.length_eq true true).trans (hπ.length_eq false true).symm)⟩

end Published3.Links.GraphPairRecord
