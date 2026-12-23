import Canon.WFoam.ArrowDiagram
import Canon.Lemmas.WFoam.Valid

/-!
# Valid arrow diagrams and the auxiliary operations

Every term of every auxiliary operation on a valid arrow diagram is a valid diagram
(`ArrowOp.valid_of_mem_aux`): the orientation switch, the unzip of an edge between two
vertices and of a capped edge, where the arrow ends on the edge are distributed between its
two copies in all ways, the deletion of a long strand, and wenjugation.
-/

namespace WFoamB.ArrowOp

open List Diagram

/-- The two words of a distribution of the marks of a word carry the passages of the word:
the wens are doubled, every arrow end goes to exactly one of the two. -/
theorem splitWord_filter_perm {w : List Mark} {p : List Mark × List Mark}
    (hp : p ∈ splitWord w) :
    ((p.1 ++ p.2).filter fun x => x ≠ Mark.wen).Perm (w.filter fun x => x ≠ Mark.wen) := by
  induction w generalizing p with
  | nil =>
    simp only [splitWord, List.mem_singleton] at hp
    subst hp
    exact List.Perm.refl _
  | cons x t ih =>
    simp only [splitWord] at hp
    by_cases hx : x = Mark.wen
    · rw [if_pos hx] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have h := ih hq
      subst hx
      simpa [List.filter_append, List.filter_cons] using h
    · rw [if_neg hx] at hp
      obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.1 hp
      have h := ih hq
      have hx' : decide (x ≠ Mark.wen) = true := by simpa using hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · simp only [List.cons_append, List.filter_cons, hx', if_true]
        exact h.cons x
      · simp only [List.filter_append, List.filter_cons, hx', if_true] at h ⊢
        exact List.perm_middle.trans (h.cons x)

/-- Every term of the unzip of the edge from the stem of a vertex, of a valid diagram, is
valid. -/
theorem valid_of_mem_unzipFrom {d : Diagram Unit} (hd : d.Valid) (v : ℕ)
    {t : ℤ × Diagram Unit} (ht : t ∈ unzipFrom v d) : t.2.Valid := by
  unfold unzipFrom at ht
  cases hs : d.strandFrom (End.leg v 0) with
  | none =>
    rw [hs] at ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact hd
  | some s =>
    rw [hs] at ht
    obtain ⟨a, w, b⟩ := s
    cases b with
    | inl k =>
      simp only [List.mem_singleton] at ht
      subst ht
      exact hd
    | inr b =>
      cases b with
      | inl vl =>
        obtain ⟨v', l⟩ := vl
        simp only at ht
        split_ifs at ht with h
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
          exact (valid_iff _).2 ⟨((valid_iff d).1 hd).1.edgeUnzipWith h.2 _ _,
            (hasChords_edgeUnzipWith hs v' (splitWord_filter_perm hp)).2 ((valid_iff d).1 hd).2⟩
        · simp only [List.mem_singleton] at ht
          subst ht
          exact hd
      | inr c =>
        simp only at ht
        split_ifs at ht with h
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
          obtain ⟨ho1, ho2, w', hw'⟩ := h
          exact (valid_iff _).2 ⟨hasSkeleton_discUnzipWith ((valid_iff d).1 hd).1 ho1 ho2 hw' _ _,
            (hasChords_discUnzipWith hs c (splitWord_filter_perm hp)).2 ((valid_iff d).1 hd).2⟩
        · simp only [List.mem_singleton] at ht
          subst ht
          exact hd

/-- Every term of the unzip of a valid arrow diagram is valid. -/
theorem valid_of_mem_unzip {d : Diagram Unit} (hd : d.Valid) (ε : End)
    {t : ℤ × Diagram Unit} (ht : t ∈ unzip ε d) : t.2.Valid := by
  have triv : ∀ {t : ℤ × Diagram Unit}, t ∈ [((1 : ℤ), d)] → t.2.Valid := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact hd
  unfold unzip at ht
  cases ε with
  | inl k => exact triv ht
  | inr b =>
    cases b with
    | inr c => exact triv ht
    | inl vl =>
      obtain ⟨v, l⟩ := vl
      change t ∈ (if l = 0 then
        (match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
        | some _, _ => unzipFrom v d
        | none, some (End.leg v' l', _, _) => if l' = 0 then unzipFrom v' d else [(1, d)]
        | none, some (End.cap c, _, _) =>
          if DiscUnzippable v c
              (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2)) then
            (unzipFrom v
              (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
                (End.leg v 2))).map
              fun t => (t.1, (t.2.switch id (End.cap c)).switch id (End.cap d.caps))
          else [(1, d)]
        | _, _ => [(1, d)]) else [(1, d)]) at ht
      split_ifs at ht with hl
      · split at ht
        · exact valid_of_mem_unzipFrom hd v ht
        · split_ifs at ht
          · exact valid_of_mem_unzipFrom hd _ ht
          · exact triv ht
        · split_ifs at ht
          · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
            have h3 : (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
                (End.leg v 2)).Valid :=
              (valid_switch _ _ _).2 ((valid_switch _ _ _).2 ((valid_switch _ _ _).2 hd))
            exact (valid_switch _ _ _).2 ((valid_switch _ _ _).2
              (valid_of_mem_unzipFrom h3 v ht'))
          · exact triv ht
        · exact triv ht
      · exact triv ht

/-- The term of the orientation switch of a valid arrow diagram is valid. -/
theorem valid_of_mem_switch {d : Diagram Unit} (hd : d.Valid) (ε : End)
    {t : ℤ × Diagram Unit} (ht : t ∈ switch ε d) : t.2.Valid := by
  unfold switch at ht
  split at ht
  · simp only [List.mem_singleton] at ht
    subst ht
    exact hd
  · simp only [List.mem_singleton] at ht
    subst ht
    exact (valid_switch _ _ _).2 hd

/-- The term of the wenjugation of a valid arrow diagram is valid. -/
theorem valid_of_mem_wenjugate {d : Diagram Unit} (hd : d.Valid)
    {t : ℤ × Diagram Unit} (ht : t ∈ wenjugate d) : t.2.Valid := by
  unfold wenjugate at ht
  simp only [List.mem_singleton] at ht
  subst ht
  exact (valid_setVertices d _ (List.length_map _)).2 hd

/-- The term of the deletion of a long strand of a valid arrow diagram, if any, is valid. -/
theorem valid_of_mem_delete {d : Diagram Unit} (hd : d.Valid) (ε : End)
    {t : ℤ × Diagram Unit} (ht : t ∈ delete ε d) : t.2.Valid := by
  unfold delete at ht
  split at ht
  · split_ifs at ht
    · simp only [List.mem_singleton] at ht
      subst ht
      exact hd.delete ε
    · exact absurd ht List.not_mem_nil
  · simp only [List.mem_singleton] at ht
    subst ht
    exact hd

/-- Every term of an auxiliary operation on a valid arrow diagram is valid. -/
theorem valid_of_mem_aux {d : Diagram Unit} (hd : d.Valid) (i : (End ⊕ End ⊕ End) ⊕ Unit)
    {t : ℤ × Diagram Unit} (ht : t ∈ aux i d) : t.2.Valid := by
  rcases i with (ε | ε | ε) | u
  · exact valid_of_mem_switch hd ε ht
  · exact valid_of_mem_unzip hd ε ht
  · exact valid_of_mem_delete hd ε ht
  · exact valid_of_mem_wenjugate hd ht

end WFoamB.ArrowOp
