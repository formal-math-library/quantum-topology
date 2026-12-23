import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Peeling
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Basic

/-!
# Planar codes have layouts

The events of a peeling are the rows. The slots keep the order in which they stood in the line, so
new crossings are put between their neighbours at their birth, and this order gives the columns.

## Main results

* `Canon.UnorientedDiagram.Layout.IsPartial.born`, `close`: the two steps of a partial layout.
* `Canon.UnorientedDiagram.IsPlanar.exists_isValid_layout`: a planar code has a layout.
-/

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram}

/-- The columns of a list are the places in it. -/
def Layout.Inside (G : List (Fin D.numCrossings × Fin 4))
    (x y z : Fin D.numCrossings × Fin 4) : Prop :=
  min (G.idxOf x) (G.idxOf y) < G.idxOf z ∧ G.idxOf z < max (G.idxOf x) (G.idxOf y)

/-- A partial layout of the crossings `S` with the slots `L` still open, at the row `t`. -/
structure Layout.IsPartial (S : Finset (Fin D.numCrossings))
    (L G : List (Fin D.numCrossings × Fin 4)) (first : Fin D.numCrossings → Fin 4)
    (birth : Fin D.numCrossings → ℕ) (cap : Fin D.numCrossings × Fin 4 → ℕ) (t : ℕ) : Prop where
  nodup : G.Nodup
  mem_iff : ∀ x, x ∈ G ↔ x.1 ∈ S
  sublist : L.Sublist G
  bound : t + L.length ≤ 5 * S.card
  birth_lt : ∀ c ∈ S, birth c < t
  closed : ∀ x ∈ G, x ∉ L →
    D.edge x ∈ G ∧ D.edge x ∉ L ∧ cap (D.edge x) = cap x ∧ birth x.1 < cap x ∧ cap x < t
  order : ∀ c ∈ S, G.idxOf (c, first c) < G.idxOf (c, first c + 3) ∧
    G.idxOf (c, first c + 3) < G.idxOf (c, first c + 2) ∧
    G.idxOf (c, first c + 2) < G.idxOf (c, first c + 1)
  cap_clear : ∀ x ∈ G, x ∉ L → ∀ z ∈ G, Layout.Inside G x (D.edge x) z →
    ¬(birth z.1 ≤ cap x ∧ (z ∈ L ∨ cap x ≤ cap z))
  birth_clear : ∀ c ∈ S, ∀ z ∈ G, z.1 ≠ c → Layout.Inside G (c, first c) (c, first c + 1) z →
    ¬(birth z.1 ≤ birth c ∧ (z ∈ L ∨ birth c ≤ cap z))

/-- Places in a list with a block put in, for a member of the old list. -/
private theorem idxOf_insertBlock {α : Type*} [BEq α] [LawfulBEq α] {A Q B : List α} {x : α}
    (hQ : x ∉ Q) :
    (A ++ (Q ++ B)).idxOf x =
      if (A ++ B).idxOf x < A.length then (A ++ B).idxOf x else (A ++ B).idxOf x + Q.length := by
  by_cases hA : x ∈ A
  · rw [List.idxOf_append_of_mem hA, List.idxOf_append_of_mem hA,
      if_pos (List.idxOf_lt_length_iff.2 hA)]
  · rw [List.idxOf_append_of_notMem hA, List.idxOf_append_of_notMem hA,
      List.idxOf_append_of_notMem hQ, if_neg (by omega)]
    omega

namespace Layout.IsPartial

variable {S : Finset (Fin D.numCrossings)} {A B G : List (Fin D.numCrossings × Fin 4)}
  {first : Fin D.numCrossings → Fin 4} {birth : Fin D.numCrossings → ℕ}
  {cap : Fin D.numCrossings × Fin 4 → ℕ} {t : ℕ}

/-- A crossing born between two open slots extends a partial layout by one row. -/
theorem born {G₁ G₂ : List (Fin D.numCrossings × Fin 4)}
    (hG : IsPartial S (A ++ B) (G₁ ++ G₂) first birth cap t) (hA : A.Sublist G₁)
    (hB : B.Sublist G₂) {c : Fin D.numCrossings} (k : Fin 4) (hc : c ∉ S) :
    IsPartial (insert c S) (A ++ (D.clockwiseSlots c k ++ B))
      (G₁ ++ (D.clockwiseSlots c k ++ G₂)) (Function.update first c k)
      (Function.update birth c t) cap (t + 1) := by
  set Q := D.clockwiseSlots c k with hQdef
  have hQ : ∀ z, z ∈ Q ↔ z.1 = c := fun z => mem_clockwiseSlots
  have hold : ∀ z ∈ G₁ ++ G₂, z.1 ≠ c := fun z hz e => hc (e ▸ (hG.mem_iff z).1 hz)
  have holdL : ∀ z ∈ A ++ B, z.1 ≠ c := fun z hz => hold z ((hA.append hB).subset hz)
  have hmem : ∀ z, z ∈ G₁ ++ (Q ++ G₂) ↔ z.1 = c ∨ z ∈ G₁ ++ G₂ := fun z => by
    simp only [List.mem_append, hQ]; tauto
  have hidx : ∀ z ∈ G₁ ++ G₂, (G₁ ++ (Q ++ G₂)).idxOf z =
      if (G₁ ++ G₂).idxOf z < G₁.length then (G₁ ++ G₂).idxOf z
      else (G₁ ++ G₂).idxOf z + Q.length :=
    fun z hz => idxOf_insertBlock fun e => hold z hz ((hQ z).1 e)
  have hnew : ∀ z ∈ Q, (G₁ ++ (Q ++ G₂)).idxOf z = G₁.length + Q.idxOf z := fun z hz => by
    have : z ∉ G₁ := fun e => hold z (List.mem_append_left _ e) ((hQ z).1 hz)
    rw [List.idxOf_append_of_notMem this, List.idxOf_append_of_mem hz]
  have hlenQ : Q.length = 4 := rfl
  have hpos : Q.idxOf (c, k) = 0 ∧ Q.idxOf (c, k + 3) = 1 ∧ Q.idxOf (c, k + 2) = 2 ∧
      Q.idxOf (c, k + 1) = 3 := by
    simp [hQdef, clockwiseSlots]
  refine ⟨?_, fun z => ?_, hA.append ((List.Sublist.refl Q).append hB), ?_, fun d hd => ?_,
    fun z hz hzL => ?_, fun d hd => ?_, fun x hx hxL z hz hin => ?_,
    fun d hd z hz hzd hin => ?_⟩
  · have hn := hG.nodup
    rw [List.nodup_append] at hn
    rw [List.nodup_append, List.nodup_append]
    exact ⟨hn.1, ⟨nodup_clockwiseSlots c k, hn.2.1, fun a ha b hb e =>
        hold b (List.mem_append_right _ hb) (e ▸ (hQ a).1 ha)⟩,
      fun a ha b hb e => (List.mem_append.1 hb).elim
        (fun hb => hold a (List.mem_append_left _ ha) (e ▸ (hQ b).1 hb))
        fun hb => hn.2.2 a ha b hb e⟩
  · rw [hmem, Finset.mem_insert, hG.mem_iff]
  · have := hG.bound
    rw [Finset.card_insert_of_notMem hc]
    simp only [List.length_append, hlenQ] at this ⊢
    omega
  · rcases Finset.mem_insert.1 hd with rfl | hd
    · simp
    · rw [Function.update_of_ne (show d ≠ c from fun e => hc (e ▸ hd))]
      exact Nat.lt_succ_of_lt (hG.birth_lt d hd)
  · simp only [List.mem_append, hQ, not_or] at hzL
    have hzo : z ∈ G₁ ++ G₂ := ((hmem z).1 hz).resolve_left hzL.2.1
    obtain ⟨he, heL, hcap, hb, hlt⟩ := hG.closed z hzo (by simp [hzL.1, hzL.2.2])
    refine ⟨(hmem _).2 (.inr he), ?_, hcap, ?_, Nat.lt_succ_of_lt hlt⟩
    · simp only [List.mem_append, hQ, not_or] at heL ⊢
      exact ⟨heL.1, hold _ he, heL.2⟩
    · rwa [Function.update_of_ne (hold z hzo)]
  · rcases Finset.mem_insert.1 hd with rfl | hd
    · simp only [Function.update_self]
      rw [hnew _ ((hQ _).2 rfl), hnew _ ((hQ _).2 rfl), hnew _ ((hQ _).2 rfl),
        hnew _ ((hQ _).2 rfl), hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2]
      omega
    · have hdc : d ≠ c := fun e => hc (e ▸ hd)
      rw [Function.update_of_ne hdc, hidx _ ((hG.mem_iff _).2 hd),
        hidx _ ((hG.mem_iff _).2 hd), hidx _ ((hG.mem_iff _).2 hd),
        hidx _ ((hG.mem_iff _).2 hd)]
      have := hG.order d hd
      split_ifs <;> omega
  · simp only [List.mem_append, hQ, not_or] at hxL
    have hxo : x ∈ G₁ ++ G₂ := ((hmem x).1 hx).resolve_left hxL.2.1
    obtain ⟨he, -, -, -, hlt⟩ := hG.closed x hxo (by simp [hxL.1, hxL.2.2])
    by_cases hzc : z.1 = c
    · rw [hzc, Function.update_self]
      omega
    · have hzo : z ∈ G₁ ++ G₂ := ((hmem z).1 hz).resolve_left hzc
      have hin' : Inside (G₁ ++ G₂) x (D.edge x) z := by
        simp only [Inside, hidx x hxo, hidx _ he, hidx z hzo] at hin ⊢
        split_ifs at hin <;> omega
      have := hG.cap_clear x hxo (by simp [hxL.1, hxL.2.2]) z hzo hin'
      simpa [Function.update_of_ne hzc, hQ, hzc] using this
  · rcases Finset.mem_insert.1 hd with rfl | hd
    · have hzo : z ∈ G₁ ++ G₂ := ((hmem z).1 hz).resolve_left hzd
      simp only [Inside, Function.update_self, hnew (d, k) ((hQ _).2 rfl),
        hnew (d, k + 1) ((hQ _).2 rfl), hidx z hzo, hpos.1, hpos.2.2.2, hlenQ] at hin
      split_ifs at hin <;> omega
    · have hdc : d ≠ c := fun e => hc (e ▸ hd)
      rw [Function.update_of_ne hdc] at hin ⊢
      by_cases hzc : z.1 = c
      · have := hG.birth_lt d hd
        rw [hzc, Function.update_self]
        omega
      · have hzo : z ∈ G₁ ++ G₂ := ((hmem z).1 hz).resolve_left hzc
        have hin' : Inside (G₁ ++ G₂) (d, first d) (d, first d + 1) z := by
          simp only [Inside, hidx (d, first d) ((hG.mem_iff _).2 hd),
            hidx (d, first d + 1) ((hG.mem_iff _).2 hd), hidx z hzo] at hin ⊢
          split_ifs at hin <;> omega
        have := hG.birth_clear d hd z hzo hzd hin'
        simpa [Function.update_of_ne hzc, hQ, hzc] using this

/-- Two open neighbours that share an edge are closed at a new row. -/
theorem close {x : Fin D.numCrossings × Fin 4}
    (hG : IsPartial S (A ++ x :: D.edge x :: B) G first birth cap t) :
    IsPartial S (A ++ B) G first birth (fun z => if z = x ∨ z = D.edge x then t else cap z)
      (t + 1) := by
  let cap' : Fin D.numCrossings × Fin 4 → ℕ := fun z => if z = x ∨ z = D.edge x then t else cap z
  change IsPartial S (A ++ B) G first birth cap' (t + 1)
  have hn : (A ++ x :: D.edge x :: B).Nodup := hG.sublist.nodup hG.nodup
  have hxy : x ∈ G ∧ D.edge x ∈ G :=
    ⟨hG.sublist.subset (by simp), hG.sublist.subset (by simp)⟩
  have hout : ∀ z, z = x ∨ z = D.edge x → z ∉ A ++ B := by
    intro z hz hzAB
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append] at hn hzAB
    rcases hz with rfl | rfl <;> rcases hzAB with h | h
    · exact hn.2.2 _ h _ (.inl rfl) rfl
    · exact hn.2.1.1 (.inr h)
    · exact hn.2.2 _ h _ (.inr (.inl rfl)) rfl
    · exact hn.2.1.2.1 h
  have hsplit : ∀ z, z ∈ A ++ x :: D.edge x :: B ↔ (z = x ∨ z = D.edge x) ∨ z ∈ A ++ B :=
    fun z => by simp; tauto
  have hopen : ∀ z ∈ A ++ B, cap' z = cap z := fun z hz =>
    if_neg fun e => hout z e hz
  -- a slot that meets an old row was capped no earlier, if now
  have hkeep : ∀ z r, r < t → (z ∈ A ++ B ∨ r ≤ cap' z) →
      z ∈ A ++ x :: D.edge x :: B ∨ r ≤ cap z := by
    rintro z r hr (h | h)
    · exact .inl ((hsplit z).2 (.inr h))
    · by_cases hz : z = x ∨ z = D.edge x
      · exact .inl ((hsplit z).2 (.inl hz))
      · exact .inr (by simpa [cap', hz] using h)
  refine ⟨hG.nodup, hG.mem_iff,
    (((List.Sublist.refl B).cons _).cons _ |>.append_left A).trans hG.sublist, ?_,
    fun d hd => Nat.lt_succ_of_lt (hG.birth_lt d hd), fun z hz hzL => ?_, hG.order,
    fun z hz hzL w hw hin => ?_, fun d hd z hz hzd hin h => ?_⟩
  · have := hG.bound
    simp only [List.length_append, List.length_cons] at this ⊢
    omega
  · by_cases hzx : z = x ∨ z = D.edge x
    · have hzt : cap' z = t := if_pos hzx
      have hez : D.edge z = x ∨ D.edge z = D.edge x := by
        rcases hzx with rfl | rfl <;> simp [D.edge_edge]
      refine ⟨hez.elim (fun e => e ▸ hxy.1) fun e => e ▸ hxy.2, hout _ hez,
        (if_pos hez).trans hzt.symm, hzt ▸ hG.birth_lt _ ((hG.mem_iff z).1 hz),
        hzt ▸ Nat.lt_succ_self t⟩
    · obtain ⟨he, heL, hcap, hb, hlt⟩ := hG.closed z hz fun e =>
        ((hsplit z).1 e).elim hzx hzL
      have hez : ¬(D.edge z = x ∨ D.edge z = D.edge x) := fun e => heL ((hsplit _).2 (.inl e))
      exact ⟨he, fun e => heL ((hsplit _).2 (.inr e)),
        by simp only [cap', if_neg hzx, if_neg hez, hcap],
        by simpa [cap', hzx] using hb, by simpa [cap', hzx] using Nat.lt_succ_of_lt hlt⟩
  · rintro ⟨hb, h⟩
    by_cases hzx : z = x ∨ z = D.edge x
    · -- nothing open stands between two neighbours of the line
      rw [show cap' z = t from if_pos hzx] at hb h
      obtain ⟨G₁, G₂, rfl, hA, hB⟩ := List.append_sublist_iff.1 hG.sublist
      have hnd := List.nodup_append.1 hG.nodup
      have hw' : ¬(w = x ∨ w = D.edge x) := by
        rintro e
        rcases hzx with rfl | rfl <;> rcases e with rfl | rfl <;>
          simp only [Inside, D.edge_edge] at hin <;> omega
      have hwo : w ∈ A ++ B := by
        rcases h with h | h
        · exact h
        · by_contra hwL
          have := (hG.closed w hw fun e => ((hsplit w).1 e).elim hw' hwL).2.2.2.2
          simp only [cap', hw', if_false] at h
          omega
      have hxG : x ∈ G₂ ∧ D.edge x ∈ G₂ :=
        ⟨hB.subset (by simp), hB.subset (by simp)⟩
      have hoff : ∀ y ∈ G₂, y ∉ G₁ := fun y hy hy' => hnd.2.2 y hy' y hy rfl
      rcases List.mem_append.1 hwo with hwA | hwB
      · have hw₁ := hA.subset hwA
        have hwidx := List.idxOf_append_of_mem (l₂ := G₂) hw₁
        have := List.idxOf_lt_length_iff.2 hw₁
        have e₁ := List.idxOf_append_of_notMem (l₂ := G₂) (hoff x hxG.1)
        have e₂ := List.idxOf_append_of_notMem (l₂ := G₂) (hoff _ hxG.2)
        rcases hzx with rfl | rfl <;>
          simp only [Inside, D.edge_edge, hwidx, e₁, e₂] at hin <;> omega
      · have e₁ := List.idxOf_append_of_notMem (l₂ := G₂) (hoff x hxG.1)
        have e₂ := List.idxOf_append_of_notMem (l₂ := G₂) (hoff _ hxG.2)
        have e₃ := List.idxOf_append_of_notMem (l₂ := G₂) (hoff w (hB.subset (by simp [hwB])))
        have hw₂ : w ∈ G₂ := hB.subset (by simp [hwB])
        have hpair : ∀ a b, [a, b].Sublist (x :: D.edge x :: B) → G₂.idxOf a < G₂.idxOf b := by
          intro a b hab
          have ha : a ∈ G₂ := hB.subset (hab.subset (by simp))
          have hb : b ∈ G₂ := hB.subset (hab.subset (by simp))
          have hpw : G₂.Pairwise fun p q => G₂.idxOf p < G₂.idxOf q :=
            List.pairwise_iff_getElem.2 fun i j hi hj hij => by
              rwa [hnd.2.1.idxOf_getElem, hnd.2.1.idxOf_getElem]
          exact (List.pairwise_cons.1 (hpw.sublist (hab.trans hB))).1 b (by simp)
        have h₁ := hpair x w (((List.singleton_sublist.2 hwB).cons _).cons_cons _)
        have h₂ := hpair (D.edge x) w (((List.singleton_sublist.2 hwB).cons_cons _).cons _)
        rcases hzx with rfl | rfl <;>
          simp only [Inside, D.edge_edge, e₁, e₂, e₃] at hin <;> omega
    · simp only [cap', hzx, if_false] at hb h
      have hzL' : z ∉ A ++ x :: D.edge x :: B := fun e => ((hsplit z).1 e).elim hzx hzL
      exact hG.cap_clear z hz hzL' w hw hin
        ⟨hb, hkeep w _ (hG.closed z hz hzL').2.2.2.2 h⟩
  · exact hG.birth_clear d hd z hz hzd hin ⟨h.1, hkeep z _ (hG.birth_lt d hd) h.2⟩

/-- A partial layout of all crossings without open slots is a valid layout. -/
theorem isValid (hG : IsPartial Finset.univ [] G first birth cap t) :
    (⟨G.idxOf, first, birth, cap⟩ : D.Layout).IsValid := by
  have hall : ∀ x, x ∈ G := fun x => (hG.mem_iff x).2 (Finset.mem_univ _)
  have hlen : G.length ≤ 4 * D.numCrossings := by
    simpa [Nat.mul_comm] using hG.nodup.length_le_card
  have ht : t ≤ 5 * D.numCrossings := by simpa using hG.bound
  have hcl : ∀ x, D.edge x ∈ G ∧ D.edge x ∉ [] ∧ cap (D.edge x) = cap x ∧
      birth x.1 < cap x ∧ cap x < t := fun x => hG.closed x (hall x) (by simp)
  refine ⟨fun x y h => (List.idxOf_inj (hall x)).1 h,
    fun x => (List.idxOf_lt_length_iff.2 (hall x)).trans_le hlen,
    fun x => (hcl x).2.2.2.2.trans_le ht, fun x => (hcl x).2.2.2.1, fun x => (hcl x).2.2.1,
    fun c => hG.order c (Finset.mem_univ _), fun x z hin h => ?_, fun c z hz hin h => ?_⟩
  · exact hG.cap_clear x (hall x) (by simp) z (hall z) hin ⟨h.1, .inr h.2⟩
  · exact hG.birth_clear c (Finset.mem_univ _) z (hall z) hz hin ⟨h.1, .inr h.2⟩

end Layout.IsPartial

/-- A peeling gives a partial layout. -/
theorem IsPeeled.exists_isPartial {S : Finset (Fin D.numCrossings)}
    {L : List (Fin D.numCrossings × Fin 4)} (h : D.IsPeeled S L) :
    ∃ G first birth cap t, Layout.IsPartial S L G first birth cap t := by
  induction h with
  | nil =>
    exact ⟨[], fun _ => 0, fun _ => 0, fun _ => 0, 0, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp⟩
  | born A B c k _ hc ih =>
    obtain ⟨G, first, birth, cap, t, hG⟩ := ih
    obtain ⟨G₁, G₂, rfl, hA, hB⟩ := List.append_sublist_iff.1 hG.sublist
    exact ⟨_, _, _, _, _, hG.born hA hB k hc⟩
  | cap A B x _ ih =>
    obtain ⟨G, first, birth, cap, t, hG⟩ := ih
    exact ⟨_, _, _, _, _, hG.close⟩

/-- **A planar code has a layout.** -/
theorem IsPlanar.exists_isValid_layout (hD : D.IsPlanar) : ∃ P : D.Layout, P.IsValid := by
  obtain ⟨G, first, birth, cap, t, hG⟩ := hD.isPeeled.exists_isPartial
  exact ⟨_, hG.isValid⟩

end Canon.UnorientedDiagram
