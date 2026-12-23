import Canon.Lemmas.WFoam.Symbol.Kept

/-!
# Keeping crossings of a doubled edge

When an edge is doubled, the crossing number `c` of `n` crossings gets the copies `c + i * n`,
`i < 4`. For a set `S` of crossings, `WFoamB.copiesSet j n S` is the set of the copies of the
members of `S`. Keeping the crossings in `S` and then doubling is doubling and then keeping
their copies (`WFoamB.Diagram.doubled_kept`).
-/

namespace WFoamB

/-- The numbers below `j * n` whose remainder modulo `n` lies in `S`: the `j` copies of the
members of `S`. -/
def copiesSet (j n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (j * n)).filter fun k => k % n ∈ S

/-- Membership in the copies. -/
theorem mem_copiesSet {j n k : ℕ} {S : Finset ℕ} :
    k ∈ copiesSet j n S ↔ k < j * n ∧ k % n ∈ S := by
  simp [copiesSet]

/-- Below `n` the copies are the set itself. -/
theorem mem_copiesSet_of_lt {j n k : ℕ} {S : Finset ℕ} (hj : 0 < j) (hk : k < n) :
    k ∈ copiesSet j n S ↔ k ∈ S := by
  rw [mem_copiesSet, Nat.mod_eq_of_lt hk]
  exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le hk (Nat.le_mul_of_pos_left n hj), h⟩⟩

/-- The copies above the first ones are one copy fewer. -/
theorem shiftedSet_copiesSet (j n : ℕ) (S : Finset ℕ) :
    shiftedSet (copiesSet (j + 1) n S) n = copiesSet j n S := by
  ext k
  rw [mem_shiftedSet, mem_copiesSet, mem_copiesSet, Nat.add_mod_left, Nat.succ_mul,
    Nat.add_comm n k]
  exact and_congr (Nat.add_lt_add_iff_right) Iff.rfl

/-- The rank of a copy among the copies. -/
theorem rank_copiesSet {n c : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n) (hc : c < n) :
    ∀ {j i : ℕ}, i < j → rank (copiesSet j n S) (c + i * n) = rank S c + i * S.card := by
  intro j i hi
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    exact rank_congr fun k hk => mem_copiesSet_of_lt hi (hk.trans hc)
  | succ i ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_of_lt hi)
    rw [Nat.add_comm 1 j] at hi ⊢
    rw [show c + (i + 1) * n = n + (c + i * n) by rw [Nat.succ_mul]; omega, rank_add,
      shiftedSet_copiesSet, ih (by omega),
      rank_congr (c := n) (T := S) fun k hk => mem_copiesSet_of_lt (by omega) hk,
      rank_eq_card fun k hk => Finset.mem_range.1 (hS hk), Nat.succ_mul]
    omega

/-- The kept attributes of a list followed by further copies. -/
theorem keptAttrs_copiesSet {σ : Type} (j : ℕ) (S : Finset ℕ) (l l' : List σ) :
    keptAttrs (copiesSet (j + 1) l.length S) (l ++ l') =
      keptAttrs S l ++ keptAttrs (copiesSet j l.length S) l' := by
  rw [keptAttrs_append, shiftedSet_copiesSet,
    keptAttrs_congr fun k hk => mem_copiesSet_of_lt (S := S) (Nat.succ_pos j) hk]

/-- The kept attributes of four copies. -/
theorem keptAttrs_four {σ : Type} (S : Finset ℕ) (l : List σ) :
    keptAttrs (copiesSet 4 l.length S) (l ++ l ++ l ++ l) =
      keptAttrs S l ++ keptAttrs S l ++ keptAttrs S l ++ keptAttrs S l := by
  simp only [List.append_assoc]
  rw [keptAttrs_copiesSet, keptAttrs_copiesSet, keptAttrs_copiesSet,
    keptAttrs_congr fun k hk => mem_copiesSet_of_lt (S := S) Nat.one_pos hk]

/-- The copies are the union of the blocks of copies. -/
theorem copiesSet_eq_biUnion {j n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    copiesSet j n S = S.biUnion fun c => (Finset.range j).image fun i => c + i * n := by
  ext k
  simp only [mem_copiesSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hk, hm⟩
    have h1 := Nat.mod_add_div k n
    refine ⟨k % n, hm, k / n, ?_, by rw [Nat.mul_comm]; omega⟩
    by_contra hlt
    have h2 := Nat.mul_le_mul_left n (Nat.le_of_not_lt hlt)
    rw [Nat.mul_comm] at h2
    omega
  · rintro ⟨c, hc, i, hi, rfl⟩
    have hc' := Finset.mem_range.1 (hS hc)
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc']
    refine ⟨?_, hc⟩
    have h2 := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at h2
    omega

/-- The blocks of copies of different numbers are disjoint. -/
theorem pairwiseDisjoint_copies (j n : ℕ) :
    (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      fun c => (Finset.range j).image fun i => c + i * n := by
  intro a ha b hb hab
  refine Finset.disjoint_left.2 fun k hka hkb => hab ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hka
  obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 hkb
  have h1 := congrArg (· % n) (hi.trans hi'.symm)
  simp only [Nat.add_mul_mod_self_right] at h1
  rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 ha), Nat.mod_eq_of_lt (Finset.mem_range.1 hb)] at h1

namespace Mark

/-- A mark of a chord in `S` occurs in a word with some chords kept exactly when it occurs in
the word. -/
theorem map_rank_mem_keep {S : Finset ℕ} {m : Mark} (hm : within S m = true) (w : List Mark) :
    Mark.map (rank S) m ∈ keep S w ↔ m ∈ w := by
  unfold keep
  rw [List.mem_map]
  refine ⟨?_, fun h => ⟨m, List.mem_filter.2 ⟨h, hm⟩, rfl⟩⟩
  rintro ⟨x, hx, he⟩
  obtain ⟨hxw, hxS⟩ := List.mem_filter.1 hx
  rcases m with (c | c) | u <;> rcases x with (a | a) | u'
  all_goals first
    | exact hxw
    | (rw [rank_injOn S (of_decide_eq_true hxS) (of_decide_eq_true hm)
        (Sum.inl.inj (Sum.inl.inj he))] at hxw; exact hxw)
    | (rw [rank_injOn S (of_decide_eq_true hxS) (of_decide_eq_true hm)
        (Sum.inr.inj (Sum.inl.inj he))] at hxw; exact hxw)
    | exact absurd (Sum.inl.inj he) Sum.inl_ne_inr
    | exact absurd (Sum.inl.inj he) Sum.inr_ne_inl
    | exact absurd he Sum.inl_ne_inr
    | exact absurd he Sum.inr_ne_inl

/-- The wens before a kept mark are the same when only some chords are kept. -/
theorem wenCount_takeWhile_keep {S : Finset ℕ} {m : Mark} (hm : within S m = true)
    (w : List Mark) :
    Diagram.wenCount ((keep S w).takeWhile fun z => decide (z ≠ Mark.map (rank S) m)) =
      Diagram.wenCount (w.takeWhile fun z => decide (z ≠ m)) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : within S x = true
    · have h1 : Mark.map (rank S) x = Mark.map (rank S) m ↔ x = m := by
        refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
        have h2 := (map_rank_mem_keep hm [x]).1
          (by rw [keep_singleton hx, h]; exact List.mem_cons_self)
        exact (List.mem_singleton.1 h2).symm
      rw [keep_cons_of_within hx, List.takeWhile_cons, List.takeWhile_cons]
      by_cases hxm : x = m
      · rw [if_neg (by simp [hxm]), if_neg (by simp [hxm])]
      · rw [if_pos (decide_eq_true (mt h1.1 hxm)), if_pos (decide_eq_true hxm)]
        unfold Diagram.wenCount at ih ⊢
        rw [List.count_cons, List.count_cons, ih]
        simp [Diagram.Mark.map_eq_wen]
    · have hxm : x ≠ m := fun h => hx (h ▸ hm)
      rw [keep_cons_of_not_within (Bool.eq_false_iff.2 hx), ih, List.takeWhile_cons,
        if_pos (decide_eq_true hxm)]
      unfold Diagram.wenCount
      rw [List.count_cons_of_ne]
      exact fun h => hx (h ▸ rfl)

/-- The copies of a passage, with some crossings kept. -/
theorem keep_unzipMark {signs : List Bool} {S : Finset ℕ}
    (hS : S ⊆ Finset.range signs.length) (t : Bool) (w : List Mark) (o : Bool) {x : Mark}
    (hx : ∀ c, x.chord = some c → c < signs.length) :
    keep (copiesSet 4 signs.length S) (unzipMark signs t w o x) =
      (keep S [x]).flatMap (unzipMark (keptAttrs S signs) t (keep S w) o) := by
  have hlen : (keptAttrs S signs).length = S.card := by
    rw [length_keptAttrs, rank_eq_card fun k hk => Finset.mem_range.1 (hS hk)]
  have hin : ∀ {c i : ℕ}, c < signs.length → i < 4 →
      ((c + i * signs.length) ∈ copiesSet 4 signs.length S ↔ c ∈ S) := by
    intro c i hc hi
    rw [mem_copiesSet, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h2 := Nat.mul_le_mul_right signs.length hi
    rw [Nat.succ_mul] at h2
    omega
  rcases x with (c | c) | u
  · have hc := hx c rfl
    obtain ⟨i, hi, j, hj, hw⟩ : ∃ i, i < 4 ∧ ∃ j, j < 4 ∧
        (i = if o then 1 else 0) ∧ j = i + 2 :=
      ⟨_, by cases o <;> decide, _, by cases o <;> decide, rfl, rfl⟩
    have hk : c + (if o then signs.length else 0) = c + i * signs.length := by
      rw [hw.1]; cases o <;> simp
    have hk' : c + i * signs.length + 2 * signs.length = c + j * signs.length := by
      rw [hw.2, Nat.add_mul]; omega
    change keep _ (unzipMark signs t w o (Mark.over c)) =
      (keep S [Mark.over c]).flatMap _
    unfold unzipMark
    simp only [hk, hk']
    by_cases hcS : c ∈ S
    · have hm : within S (Mark.under c) = true := decide_eq_true hcS
      rw [keep_singleton (x := Mark.over c) (decide_eq_true hcS), List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      have hr : ∀ l, l < 4 → keep (copiesSet 4 signs.length S)
          [Mark.over (c + l * signs.length)] =
            [Mark.over (rank S c + l * S.card)] := fun l hl => by
        rw [keep_singleton (x := Mark.over (c + l * signs.length))
          (decide_eq_true ((hin hc hl).2 hcS))]
        exact congrArg (fun k => [Mark.over k]) (rank_copiesSet hS hc hl)
      have hr2 : ∀ a b, a < 4 → b < 4 → keep (copiesSet 4 signs.length S)
          [Mark.over (c + a * signs.length), Mark.over (c + b * signs.length)] =
            [Mark.over (rank S c + a * S.card), Mark.over (rank S c + b * S.card)] :=
        fun a b ha hb => by
        rw [show ([Mark.over (c + a * signs.length), Mark.over (c + b * signs.length)] :
          List Mark) = [Mark.over (c + a * signs.length)] ++ [Mark.over (c + b * signs.length)]
          from rfl, keep_append, hr a ha, hr b hb]
        rfl
      have hk2 : rank S c + (if o then S.card else 0) = rank S c + i * S.card := by
        rw [hw.1]; cases o <;> simp
      have hk2' : rank S c + i * S.card + 2 * S.card = rank S c + j * S.card := by
        rw [hw.2, Nat.add_mul]; omega
      have hget : (keptAttrs S signs).getD (rank S c) true = signs.getD c true := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, getElem?_keptAttrs hcS hc]
      have hmem : Mark.under (rank S c) ∈ keep S w ↔ Mark.under c ∈ w := map_rank_mem_keep hm w
      have hwc : Diagram.wenCount ((keep S w).takeWhile fun z =>
          decide (z ≠ Mark.under (rank S c))) =
          Diagram.wenCount (w.takeWhile fun z => decide (z ≠ Mark.under c)) :=
        wenCount_takeWhile_keep hm w
      simp only [Mark.map, hlen, hk2, hk2', hget, hwc]
      by_cases hcw : Mark.under c ∈ w
      · rw [if_pos hcw, if_pos (hmem.2 hcw)]
        split_ifs
        · exact hr2 j i hj hi
        · exact hr2 i j hi hj
      · rw [if_neg hcw, if_neg (mt hmem.1 hcw)]
        exact hr i hi
    · rw [keep_cons_of_not_within (x := Mark.over c) (decide_eq_false hcS), keep_nil,
        List.flatMap_nil]
      have hn : ∀ l, l < 4 → within (copiesSet 4 signs.length S)
          (Mark.over (c + l * signs.length)) = false :=
        fun l hl => decide_eq_false (mt (hin hc hl).1 hcS)
      split_ifs <;> simp [keep, hn i hi, hn j hj]
  · have hc := hx c rfl
    obtain ⟨i, hi, j, hj, hw⟩ : ∃ i, i < 4 ∧ ∃ j, j < 4 ∧
        (i = if o then 2 else 0) ∧ j = i + 1 :=
      ⟨_, by cases o <;> decide, _, by cases o <;> decide, rfl, rfl⟩
    have hk : c + (if o then 2 * signs.length else 0) = c + i * signs.length := by
      rw [hw.1]; cases o <;> simp
    have hk' : c + i * signs.length + signs.length = c + j * signs.length := by
      rw [hw.2, Nat.add_mul]; omega
    change keep _ (unzipMark signs t w o (Mark.under c)) =
      (keep S [Mark.under c]).flatMap _
    unfold unzipMark
    simp only [hk, hk']
    by_cases hcS : c ∈ S
    · have hm : within S (Mark.over c) = true := decide_eq_true hcS
      rw [keep_singleton (x := Mark.under c) (decide_eq_true hcS), List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      have hr : ∀ l, l < 4 → keep (copiesSet 4 signs.length S)
          [Mark.under (c + l * signs.length)] =
            [Mark.under (rank S c + l * S.card)] := fun l hl => by
        rw [keep_singleton (x := Mark.under (c + l * signs.length))
          (decide_eq_true ((hin hc hl).2 hcS))]
        exact congrArg (fun k => [Mark.under k]) (rank_copiesSet hS hc hl)
      have hr2 : ∀ a b, a < 4 → b < 4 → keep (copiesSet 4 signs.length S)
          [Mark.under (c + a * signs.length), Mark.under (c + b * signs.length)] =
            [Mark.under (rank S c + a * S.card), Mark.under (rank S c + b * S.card)] :=
        fun a b ha hb => by
        rw [show ([Mark.under (c + a * signs.length), Mark.under (c + b * signs.length)] :
          List Mark) = [Mark.under (c + a * signs.length)] ++ [Mark.under (c + b * signs.length)]
          from rfl, keep_append, hr a ha, hr b hb]
        rfl
      have hk2 : rank S c + (if o then 2 * S.card else 0) = rank S c + i * S.card := by
        rw [hw.1]; cases o <;> simp
      have hk2' : rank S c + i * S.card + S.card = rank S c + j * S.card := by
        rw [hw.2, Nat.add_mul]; omega
      have hget : (keptAttrs S signs).getD (rank S c) true = signs.getD c true := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, getElem?_keptAttrs hcS hc]
      have hmem : Mark.over (rank S c) ∈ keep S w ↔ Mark.over c ∈ w := map_rank_mem_keep hm w
      have hwc : Diagram.wenCount ((keep S w).takeWhile fun z =>
          decide (z ≠ Mark.over (rank S c))) =
          Diagram.wenCount (w.takeWhile fun z => decide (z ≠ Mark.over c)) :=
        wenCount_takeWhile_keep hm w
      simp only [Mark.map, hlen, hk2, hk2', hget, hwc]
      by_cases hcw : Mark.over c ∈ w
      · rw [if_pos hcw, if_pos (hmem.2 hcw)]
        split_ifs
        · exact hr2 i j hi hj
        · exact hr2 j i hj hi
      · rw [if_neg hcw, if_neg (mt hmem.1 hcw)]
        exact hr i hi
    · rw [keep_cons_of_not_within (x := Mark.under c) (decide_eq_false hcS), keep_nil,
        List.flatMap_nil]
      have hn : ∀ l, l < 4 → within (copiesSet 4 signs.length S)
          (Mark.under (c + l * signs.length)) = false :=
        fun l hl => decide_eq_false (mt (hin hc hl).1 hcS)
      split_ifs <;> simp [keep, hn i hi, hn j hj]
  · rfl

/-- The copies of the passages of a word, with some crossings kept. -/
theorem keep_flatMap_unzipMark {signs : List Bool} {S : Finset ℕ}
    (hS : S ⊆ Finset.range signs.length) (t : Bool) (w : List Mark) (o : Bool) (u : List Mark)
    (hu : ∀ x ∈ u, ∀ c, x.chord = some c → c < signs.length) :
    keep (copiesSet 4 signs.length S) (u.flatMap (unzipMark signs t w o)) =
      (keep S u).flatMap (unzipMark (keptAttrs S signs) t (keep S w) o) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.flatMap_cons, keep_append, ih fun y hy => hu y (List.mem_cons_of_mem _ hy),
      keep_unzipMark hS t w o (hu x List.mem_cons_self), ← List.flatMap_append, ← keep_append]
    rfl

end Mark

namespace Diagram

/-- Keeping crossings and then doubling an edge is doubling and then keeping their copies. -/
theorem doubled_kept {d : Diagram Bool} (hd : d.Valid) {v : ℕ} {w : List Mark}
    (hw : ∀ x ∈ w, x ∈ d.marks) {S : Finset ℕ} (hS : S ⊆ Finset.range d.chords.length) :
    doubled v (Mark.keep S w) (d.kept S) =
      ((doubled v w d).1.kept (copiesSet 4 d.chords.length S),
        Mark.keep (copiesSet 4 d.chords.length S) (doubled v w d).2.1,
        Mark.keep (copiesSet 4 d.chords.length S) (doubled v w d).2.2) := by
  have hlt : ∀ u : List Mark, (∀ x ∈ u, x ∈ d.marks) →
      ∀ x ∈ u, ∀ c, x.chord = some c → c < d.chords.length :=
    fun u hu x hx c hc => hd.chord_lt (hu x hx) hc
  unfold doubled
  simp only [chords_kept, vertices_kept]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · unfold kept reword bindMarks setChords setStrands setLoops
    simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_map,
      keptAttrs_four]
    congr 1
    · refine List.map_congr_left fun s hs => ?_
      exact congrArg (fun u => (s.1, u, s.2.2)) (Mark.keep_flatMap_unzipMark hS _ w false s.2.1
        (hlt _ fun x hx => mem_marks.2 (Or.inl ⟨s, hs, hx⟩))).symm
    · refine List.map_congr_left fun u hu => ?_
      exact (Mark.keep_flatMap_unzipMark hS _ w false u
        (hlt _ fun x hx => mem_marks.2 (Or.inr ⟨u, hu, hx⟩))).symm
  · exact (Mark.keep_flatMap_unzipMark hS _ w false w (hlt w hw)).symm
  · exact (Mark.keep_flatMap_unzipMark hS _ w true w (hlt w hw)).symm

end Diagram

end WFoamB
