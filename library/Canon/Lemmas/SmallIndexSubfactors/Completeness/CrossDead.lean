import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.CrossedNeighbours
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States whose two forks have no crossed common neighbour

The test `SmallIndexSubfactors.crossDead` accepts a state in which both graphs branch in two
single edges behind `r` chain edges and, in one of the two labellings of the branches of the
second graph, no vertex of the next depth of the first graph is joined to a branch of the first
graph and, by a twisted edge, to the branch of the second graph with the same label. The twisted
edges are read off the state through the matching of duality. By the triple point obstruction
`SmallIndexSubfactors.exists_crossed_twistedAdj` no standard λ-lattice of modulus above `2` has
such a truncation.

## Main results

* `SmallIndexSubfactors.false_of_crossDead`: soundness of the test.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- For a state that branches behind `r` chain edges in two vertices on either side: the twisted
edges from the two branches of the second graph to the next depth of the first graph. -/
noncomputable def branchTwistedColumns (r : ℕ) (s : List LevelUnits) : List (List ℕ) :=
  if r % 2 = 0 then
    (columns (levelAt s (r + 2)).leftRows 2).map (twinList (levelAt s (r + 2)).leftUnits)
  else twinList (levelAt s (r + 1)).rightUnits (columns (levelAt s (r + 2)).rightRows 2)

/-- The test on a state with `r` chain edges. -/
noncomputable def crossDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 1 r && Nat.ble (r + 2) s.length && (levelAt s (r + 1)).leftRows == [[1], [1]] &&
    (levelAt s (r + 1)).rightRows == [[1], [1]] &&
      match columns (levelAt s (r + 2)).leftRows 2, branchTwistedColumns r s with
      | [a, b], [a', b'] => dot a a' + dot b b' == 0 || dot a b' + dot b a' == 0
      | _, _ => false

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The twisted edges read off a truncation are those of the lattice. -/
theorem branchTwistedColumns_eq (hst : L.IsStandard) {m r : ℕ} {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s) (hr : r + 2 ≤ s.length)
    (hlen : (lv (r + 1)).length = 2) (hlen' : (lv' (r + 1)).length = 2) :
    branchTwistedColumns r s =
      (lv' (r + 1)).map fun v => (lv (r + 2)).map (twistedAdj L v) := by
  have hT := isTwist_twistedAdj hst
  have hl := h.isLevelList_left (r + 1) (by omega)
  have hl' := h.isLevelList_right (r + 1) (by omega)
  have hu := h.isLevelList_left (r + 2) hr
  rw [branchTwistedColumns]
  rcases Nat.even_or_odd r with he | ho
  · have he2 : Even (r + 2) := he.add (by decide)
    have e := columns_map_levelRow L.wgraph (lv (r + 2)) (lv (r + 1))
    rw [hlen] at e
    rw [if_pos (Nat.even_iff.1 he), (h.rows_levelAt hr).1,
      show belowList lv (r + 2) = lv (r + 1) from rfl, e]
    obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := r + 1) (by omega) he.add_one
    rw [hP, hP', List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun z hz => ?_
    simp only [Function.comp_apply]
    rw [(h.twinList_levelAt hr he2).1]
    refine List.map_congr_left fun y hy => ?_
    have hzd : L.wgraph.depth z.1 = m + (r + 1) :=
      (hl.2 _).1 (hP ▸ List.mem_map.2 ⟨z, hz, rfl⟩)
    have hyd := (hu.2 y).1 hy
    rw [hT.twist_left z.1 z.2 y (hPm z hz) (hyd.symm ▸ h.even_add_iff.2 he2) (by omega)]
    exact (L.isGraded_wgraph hst).adj_comm _ _
  · have he1 : Even (r + 1) := ho.add_one
    have e := columns_map_levelRow L.dual.wgraph (lv' (r + 2)) (lv' (r + 1))
    rw [hlen'] at e
    rw [if_neg (by have := Nat.odd_iff.1 ho; omega), (h.rows_levelAt hr).2,
      show belowList lv' (r + 2) = lv' (r + 1) from rfl, e,
      (h.twinList_levelAt (by omega) he1).2]
    obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched hr he1.add_one
    rw [hP, hP']
    refine List.map_congr_left fun v hv => ?_
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun z hz => ?_
    simp only [Function.comp_apply]
    have hzd : L.wgraph.depth z.1 = m + (r + 2) :=
      (hu.2 _).1 (hP ▸ List.mem_map.2 ⟨z, hz, rfl⟩)
    have hvd := (hl'.2 v).1 hv
    have hzd' := (hPm z hz).depth.1
    rw [hT.twist_right z.1 z.2 v (hPm z hz) (hvd.symm ▸ h.even_add_iff.2 he1) (by omega)]
    exact (L.dual.isGraded_wgraph (L.dual_isStandard hst)).adj_comm _ _

/-- **Soundness of the test.** -/
theorem false_of_crossDead (hst : L.IsStandard) (hd : 2 < L.modulus) {m r : ℕ}
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : crossDead r s = true) : False := by
  simp only [crossDead, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hdead
  obtain ⟨⟨⟨⟨hr, hlen⟩, hb⟩, hb'⟩, htest⟩ := hdead
  rw [(h.rows_levelAt (by omega)).1, show belowList lv (r + 1) = lv r from rfl,
    levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega))] at hb
  rw [(h.rows_levelAt (by omega)).2, show belowList lv' (r + 1) = lv' r from rfl,
    levelList_eq_chain hc' (Nat.lt_succ_self _) (h.isLevelList_right r (by omega))] at hb'
  obtain ⟨P, Q, hPQ⟩ := List.length_eq_two.1
    (show (lv (r + 1)).length = 2 by simpa using congrArg List.length hb)
  obtain ⟨P', Q', hPQ'⟩ := List.length_eq_two.1
    (show (lv' (r + 1)).length = 2 by simpa using congrArg List.length hb')
  have e := columns_map_levelRow L.wgraph (lv (r + 2)) (lv (r + 1))
  rw [show (lv (r + 1)).length = 2 by rw [hPQ]; rfl] at e
  rw [branchTwistedColumns_eq hst h hlen (by rw [hPQ]; rfl) (by rw [hPQ']; rfl),
    (h.rows_levelAt hlen).1, show belowList lv (r + 2) = lv (r + 1) from rfl, e, hPQ, hPQ'] at htest
  simp only [List.map_cons, List.map_nil, dot_map, Bool.or_eq_true, beq_iff_eq,
    Nat.add_eq_zero_iff] at htest
  rw [hPQ] at hb
  rw [hPQ'] at hb'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true] at hb hb'
  have hl := h.isLevelList_left (r + 1) (by omega)
  have hl' := h.isLevelList_right (r + 1) (by omega)
  rw [hPQ, ← Nat.add_assoc] at hl
  rw [hPQ', ← Nat.add_assoc] at hl'
  have hu := h.isLevelList_left (r + 2) hlen
  have hlev : ∀ w, L.wgraph.depth w = m + r + 1 ↔ w = P ∨ w = Q := fun w => by simp [← hl.2]
  have hlev' : ∀ w, L.dual.wgraph.depth w = m + r + 1 ↔ w = P' ∨ w = Q' :=
    fun w => by simp [← hl'.2]
  -- a vertex with two nonzero numbers contradicts a vanishing product
  have hzero : ∀ {A : L.PrincipalVertex} {A' : L.dual.PrincipalVertex},
      ((lv (r + 2)).map fun y => L.wgraph.adj A y * twistedAdj L A' y).sum = 0 →
      ¬ ∃ y, L.wgraph.depth y = m + r + 1 + 1 ∧ L.wgraph.adj A y * twistedAdj L A' y ≠ 0 := by
    rintro A A' hsum ⟨y, hy, hne⟩
    exact hne (List.sum_eq_zero_iff.1 hsum _
      (List.mem_map.2 ⟨y, (hu.2 y).2 (by omega), rfl⟩))
  have hne : P ≠ Q := by simpa using hl.1
  have hne' : P' ≠ Q' := by simpa using hl'.1
  rcases htest with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (exists_crossed_twistedAdj L hst hd (n := m + r + 1) (by omega) hc hc' hne
      hlev hb.1 hb.2 hne' hlev' hb'.1 hb'.2).elim
      (hzero h₁) (hzero h₂)
  · exact (exists_crossed_twistedAdj L hst hd (n := m + r + 1) (by omega) hc hc' hne
      hlev hb.1 hb.2 hne'.symm (fun w => (hlev' w).trans or_comm) hb'.2 hb'.1).elim
      (hzero h₁) (hzero h₂)

end SmallIndexSubfactors
