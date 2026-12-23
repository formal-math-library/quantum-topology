import Canon.GPPV.BlowUp
import Canon.Lemmas.GukovManolescu.AttachChain
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# The blow-ups of a plumbing tree

A blow-up is given on the linking matrices by the indicator `χ` of the neighbours of the new
vertex: the new vertex has weight `-1` and meets the old ones by `χ`, and the old entries drop by
`χ i * χ j`.  The degrees follow from the matrices, and a blow-up of a tree is a tree.

## Main statements

* `Plumbing.Graph.degree_eq_sum_linkingMatrix`: the degrees from the linking matrix.
* `Plumbing.Graph.linkingMatrix_blowUpVertex`, `Plumbing.Graph.linkingMatrix_blowUpEdge`: the
  matrices of the two moves.
* `Plumbing.Graph.IsBlowUp.isTree`: a blow-up of a tree is a tree.
-/

open Matrix

namespace Plumbing

namespace Graph

variable {s : ℕ} {Γ : Graph s} {Γ' : Graph (s + 1)}

/-- A degree is the sum of a row of the linking matrix off the diagonal. -/
theorem degree_eq_sum_linkingMatrix (Γ : Graph s) (i : Fin s) :
    (Γ.degree i : ℤ) = ∑ j, Γ.linkingMatrix i j - Γ.weight i := by
  classical
  have hrow : ∀ j, Γ.linkingMatrix i j =
      (if i = j then Γ.weight i else 0) + if Γ.graph.Adj i j then 1 else 0 := fun j => by
    rcases eq_or_ne i j with rfl | h
    · simp [linkingMatrix]
    · simp [linkingMatrix, h]
  rw [degree, show Γ.graph.neighborSet i = ↑(Finset.univ.filter (Γ.graph.Adj i)) by ext; simp,
    Set.ncard_coe_finset]
  simp [hrow, Finset.sum_add_distrib, Finset.sum_boole]

/-- The image of a graph on the old vertices: adjacency of old vertices. -/
theorem map_castSucc_adj (G : SimpleGraph (Fin s)) (i j : Fin s) :
    (G.map Fin.castSucc).Adj i.castSucc j.castSucc ↔ G.Adj i j :=
  SimpleGraph.map_adj_apply (f := Fin.castSuccEmb)

/-- The image of a graph on the old vertices does not reach the new one. -/
theorem not_map_castSucc_adj_last (G : SimpleGraph (Fin s)) (a : Fin (s + 1)) :
    ¬(G.map Fin.castSucc).Adj a (Fin.last s) := by
  rintro ⟨-, b, c, -, -, h⟩
  exact Fin.castSucc_ne_last c h

/-- The linking matrix of a blow-up at a vertex. -/
theorem linkingMatrix_blowUpVertex (Γ : Graph s) (v : Fin s) :
    (∀ i j : Fin s, (Γ.blowUpVertex v).linkingMatrix i.castSucc j.castSucc =
      Γ.linkingMatrix i j - (Pi.single v 1 : Fin s → ℤ) i * (Pi.single v 1 : Fin s → ℤ) j) ∧
    (∀ i : Fin s, (Γ.blowUpVertex v).linkingMatrix i.castSucc (Fin.last s) =
      (Pi.single v 1 : Fin s → ℤ) i) ∧
    (∀ i : Fin s, (Γ.blowUpVertex v).linkingMatrix (Fin.last s) i.castSucc =
      (Pi.single v 1 : Fin s → ℤ) i) ∧
    (Γ.blowUpVertex v).linkingMatrix (Fin.last s) (Fin.last s) = -1 := by
  classical
  have hcol : ∀ i : Fin s, (Γ.blowUpVertex v).linkingMatrix i.castSucc (Fin.last s) =
      (Pi.single v 1 : Fin s → ℤ) i := fun i => by
    rcases eq_or_ne i v with rfl | h
    · simp [linkingMatrix, blowUpVertex, SimpleGraph.edge_adj, Fin.castSucc_ne_last]
    · simp [linkingMatrix, blowUpVertex, SimpleGraph.edge_adj, Fin.castSucc_ne_last, h,
        not_map_castSucc_adj_last]
  refine ⟨fun i j => ?_, hcol, fun i => ?_, ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i v with rfl | h
      · simp [linkingMatrix, blowUpVertex]
      · simp [linkingMatrix, blowUpVertex, h]
    · have hprod : (Pi.single v 1 : Fin s → ℤ) i * (Pi.single v 1 : Fin s → ℤ) j = 0 := by
        rcases eq_or_ne i v with rfl | h
        · simp [hij.symm]
        · simp [h]
      rw [hprod, sub_zero]
      simp [linkingMatrix, blowUpVertex, SimpleGraph.edge_adj, hij, Fin.castSucc_ne_last,
        map_castSucc_adj]
  · rw [← hcol i]
    exact ((Γ.blowUpVertex v).linkingMatrix_isSymm.apply _ _).symm
  · simp [linkingMatrix, blowUpVertex, (Fin.castSucc_ne_last v).symm]

/-- The linking matrix of a subdivided edge. -/
theorem linkingMatrix_blowUpEdge (Γ : Graph s) {u v : Fin s} (huv : Γ.graph.Adj u v) :
    (∀ i j : Fin s, (Γ.blowUpEdge u v).linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j -
      (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i *
        (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) j) ∧
    (∀ i : Fin s, (Γ.blowUpEdge u v).linkingMatrix i.castSucc (Fin.last s) =
      (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i) ∧
    (∀ i : Fin s, (Γ.blowUpEdge u v).linkingMatrix (Fin.last s) i.castSucc =
      (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i) ∧
    (Γ.blowUpEdge u v).linkingMatrix (Fin.last s) (Fin.last s) = -1 := by
  classical
  have huv' : u ≠ v := huv.ne
  have hcol : ∀ i : Fin s, (Γ.blowUpEdge u v).linkingMatrix i.castSucc (Fin.last s) =
      (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i := fun i => by
    rcases eq_or_ne i u with rfl | hu
    · simp [linkingMatrix, blowUpEdge, SimpleGraph.edge_adj, Fin.castSucc_ne_last, huv']
    · rcases eq_or_ne i v with rfl | hv
      · simp [linkingMatrix, blowUpEdge, SimpleGraph.edge_adj, Fin.castSucc_ne_last, hu]
      · simp [linkingMatrix, blowUpEdge, SimpleGraph.edge_adj, Fin.castSucc_ne_last, hu, hv,
          not_map_castSucc_adj_last]
  refine ⟨fun i j => ?_, hcol, fun i => ?_, ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i u with rfl | hu
      · simp [linkingMatrix, blowUpEdge, huv']
      · rcases eq_or_ne i v with rfl | hv
        · simp [linkingMatrix, blowUpEdge, hu]
        · simp [linkingMatrix, blowUpEdge, hu, hv]
    · have hadj : (Γ.blowUpEdge u v).linkingMatrix i.castSucc j.castSucc =
          if Γ.graph.Adj i j ∧ s(i, j) ≠ s(u, v) then 1 else 0 := by
        simp [linkingMatrix, blowUpEdge, SimpleGraph.edge_adj, hij, Fin.castSucc_ne_last,
          map_castSucc_adj]
      rw [hadj]
      by_cases hs : s(i, j) = s(u, v)
      · rw [if_neg fun h => h.2 hs]
        rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [linkingMatrix, huv', huv'.symm, huv]
        · simp [linkingMatrix, huv', huv'.symm, huv.symm]
      · have hprod : (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i *
            (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) j = 0 := by
          rcases eq_or_ne i u with rfl | hu
          · have : j ≠ v := fun h => hs (by rw [h])
            simp [hij.symm, this]
          · rcases eq_or_ne i v with rfl | hv
            · have : j ≠ u := fun h => hs (by rw [h, Sym2.eq_swap])
              simp [hij.symm, this]
            · simp [hu, hv]
        rw [hprod, sub_zero]
        simp [linkingMatrix, hij, hs]
  · rw [← hcol i]
    exact ((Γ.blowUpEdge u v).linkingMatrix_isSymm.apply _ _).symm
  · simp [linkingMatrix, blowUpEdge]

/-- The degrees of a blown up graph, from its linking matrix. -/
theorem degree_of_blowUp {χ : Fin s → ℤ}
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) :
    (∀ i : Fin s, (Γ'.degree i.castSucc : ℤ) =
      Γ.degree i + χ i * (χ i + 1 - ∑ j, χ j)) ∧
    (Γ'.degree (Fin.last s) : ℤ) = ∑ j, χ j := by
  refine ⟨fun i => ?_, ?_⟩
  · have hw : Γ'.weight i.castSucc = Γ.weight i - χ i * χ i := by
      simpa [linkingMatrix] using hold i i
    rw [degree_eq_sum_linkingMatrix, degree_eq_sum_linkingMatrix, Fin.sum_univ_castSucc, hw]
    simp only [hold, hcol, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · have hw : Γ'.weight (Fin.last s) = -1 := by simpa [linkingMatrix] using hnew
    rw [degree_eq_sum_linkingMatrix, Fin.sum_univ_castSucc, hw, hnew]
    simp only [hrow]
    ring

/-- A blow-up of a tree is a tree. -/
theorem IsBlowUp.isTree (h : Γ.IsBlowUp Γ') (ht : Γ.graph.IsTree) : Γ'.graph.IsTree := by
  classical
  have hcard : Γ.graph.edgeSet.ncard + 1 = s := by
    rw [← Nat.card_coe_set_eq, (SimpleGraph.isTree_iff_connected_and_card.1 ht).2, Nat.card_fin]
  have key : ∀ (w : Fin s), Γ'.graph.Adj w.castSucc (Fin.last s) →
      (∀ i j, Γ.graph.Adj i j → Γ'.graph.Reachable i.castSucc j.castSucc) →
      Γ'.graph.edgeSet.ncard + 1 = s + 1 → Γ'.graph.IsTree := by
    intro w hw hadj hc
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun a b => ?_⟩, by rw [Nat.card_coe_set_eq, hc, Nat.card_fin]⟩
    have hall : ∀ a : Fin (s + 1), Γ'.graph.Reachable a w.castSucc := by
      intro a
      refine Fin.lastCases hw.symm.reachable (fun i => ?_) a
      obtain ⟨p⟩ := ht.connected.preconnected i w
      induction p with
      | nil => exact .rfl
      | cons hij p ih => exact (hadj _ _ hij).trans (ih hw)
    exact (hall a).trans (hall b).symm
  rcases h with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · refine key v (Or.inr (by simp [SimpleGraph.edge_adj, Fin.castSucc_ne_last]))
      (fun i j hij => (SimpleGraph.Adj.reachable (Or.inl
        ((SimpleGraph.map_adj_apply (f := Fin.castSuccEmb)).2 hij)))) ?_
    have hne : s(v.castSucc, Fin.last s) ∉ Sym2.map Fin.castSucc '' Γ.graph.edgeSet := by
      rintro ⟨e, -, he⟩
      induction e with
      | _ a b =>
        rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h, -⟩ <;> exact Fin.castSucc_ne_last _ h
    have hE : (Γ.blowUpVertex v).graph.edgeSet =
        insert s(v.castSucc, Fin.last s) (Sym2.map Fin.castSucc '' Γ.graph.edgeSet) := by
      rw [blowUpVertex, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_map,
        SimpleGraph.edgeSet_edge_of_ne (Fin.castSucc_ne_last v), Set.union_singleton]
      rfl
    rw [hE, Set.ncard_insert_of_notMem hne (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective (Fin.castSucc_injective s)), hcard]
  · have hu : (Γ.blowUpEdge u v).graph.Adj u.castSucc (Fin.last s) :=
      Or.inl (Or.inr (by simp [SimpleGraph.edge_adj, Fin.castSucc_ne_last]))
    have hv : (Γ.blowUpEdge u v).graph.Adj v.castSucc (Fin.last s) :=
      Or.inr (by simp [SimpleGraph.edge_adj, Fin.castSucc_ne_last])
    refine key u hu (fun i j hij => ?_) ?_
    · by_cases hs : s(i, j) = s(u, v)
      · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu.reachable.trans hv.symm.reachable
        · exact hv.reachable.trans hu.symm.reachable
      · exact SimpleGraph.Adj.reachable (Or.inl (Or.inl
          ((SimpleGraph.map_adj_apply (f := Fin.castSuccEmb)).2
            (SimpleGraph.deleteEdges_adj.2 ⟨hij, by simpa using hs⟩))))
    · set E := Sym2.map Fin.castSucc '' (Γ.graph.edgeSet \ {s(u, v)}) with hE0
      have hnot : ∀ w : Fin s, s(w.castSucc, Fin.last s) ∉ E := by
        rintro w ⟨e, -, he⟩
        induction e with
        | _ a b =>
          rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h, -⟩ <;> exact Fin.castSucc_ne_last _ h
      have hE : (Γ.blowUpEdge u v).graph.edgeSet =
          insert s(v.castSucc, Fin.last s) (insert s(u.castSucc, Fin.last s) E) := by
        rw [blowUpEdge, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_map,
          SimpleGraph.edgeSet_edge_of_ne (Fin.castSucc_ne_last v),
          SimpleGraph.edgeSet_edge_of_ne (Fin.castSucc_ne_last u),
          SimpleGraph.edgeSet_deleteEdges, Set.union_singleton, Set.union_singleton, hE0]
        rfl
      have huvE : s(u, v) ∈ Γ.graph.edgeSet := huv
      have hd := Set.ncard_sdiff_singleton_add_one huvE (Set.toFinite _)
      rw [hE, Set.ncard_insert_of_notMem ?_ (Set.toFinite _),
        Set.ncard_insert_of_notMem (hnot u) (Set.toFinite _),
        Set.ncard_image_of_injective _ (Sym2.map.injective (Fin.castSucc_injective s))]
      · omega
      · rw [Set.mem_insert_iff, not_or]
        refine ⟨fun h => ?_, hnot v⟩
        rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
        · exact huv.ne (Fin.castSucc_injective s h).symm
        · exact Fin.castSucc_ne_last v h

end Graph

end Plumbing
