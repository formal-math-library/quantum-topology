import Canon.Lemmas.WFoam.Symbol.Relations

/-!
# The relation VI on singular foams

The relation VI holds for singular foams modulo those with one more singular crossing
(`WFoamB.IsFoamData.altClass_vi_mem`). It comes from the move R4, which replaces a crossing with
the stem of a vertex by two crossings, with the inner and with the outer edge: when all are made
singular, the singular crossing with the stem is the sum of the singular crossing with the inner
edge, the one with the outer edge and the pair of both, and the signs of the two crossings with
the inner and the outer edge turn into the signs of the relation.
-/

namespace WFoamB

open Diagram

namespace Mark

/-- The passage of the chord `k` under (`b = true`) or over (`b = false`). -/
def passage (b : Bool) (k : ℕ) : Mark :=
  if b then Mark.under k else Mark.over k

/-- A passage is no wen. -/
theorem passage_ne_wen (b : Bool) (k : ℕ) : passage b k ≠ Mark.wen := by
  cases b <;> exact Sum.inl_ne_inr

/-- Passages are equal when their sides and their chords are. -/
theorem passage_inj {b b' : Bool} {k k' : ℕ} :
    passage b k = passage b' k' ↔ b = b' ∧ k = k' := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  cases b <;> cases b'
  · exact ⟨rfl, Sum.inl.inj (Sum.inl.inj h)⟩
  · exact absurd h (ArrowFlow.over_ne_under k k')
  · exact absurd h.symm (ArrowFlow.over_ne_under k' k)
  · exact ⟨rfl, Sum.inr.inj (Sum.inl.inj h)⟩

/-- Renaming a passage. -/
@[simp] theorem map_passage (f : ℕ → ℕ) (b : Bool) (k : ℕ) :
    Mark.map f (passage b k) = passage b (f k) := by
  cases b <;> rfl

/-- A passage is within `S` when its chord is. -/
@[simp] theorem within_passage (S : Finset ℕ) (b : Bool) (k : ℕ) :
    within S (passage b k) = decide (k ∈ S) := by
  cases b <;> rfl

/-- What a mark becomes when the crossing `c` with the stem of a vertex slides over it: its
passage on the stem goes, its other passage is doubled by that of the crossing `N`, the passage
at the inner edge first when `first` holds. -/
def slide (up first : Bool) (c N : ℕ) (z : Mark) : List Mark :=
  if z = passage up c then []
  else if z = passage (!up) c then
    (if first then [passage (!up) c, passage (!up) N] else [passage (!up) N, passage (!up) c])
  else [z]

end Mark

namespace Diagram

open WFoamB.Mark in
/-- The move R4 on a positive crossing whose passage on the stem is given as put next to the
vertex. -/
theorem moveR4_insertAt (X : Diagram Bool) (up : Bool) (v c : ℕ) (hs : sgn X c = true) :
    moveR4 up v c (insertAt (End.leg v 0) (passage up c)
        (X.reword (fun w => w.flatMap (ArrowFlow.rmF (passage up c))) X.chords)) =
      insertAt (End.leg v 2) (passage up X.chords.length) (insertAt (End.leg v 1) (passage up c)
        (X.reword (fun w => w.flatMap (slide up
          (up || ((X.strandFrom (End.leg v 0)).isSome == X.vertices.getD v true)) c
            X.chords.length))
          (X.chords.set c ((X.strandFrom (End.leg v 0)).isSome !=
              (X.strandFrom (End.leg v 1)).isSome) ++
            [(X.strandFrom (End.leg v 0)).isSome != (X.strandFrom (End.leg v 2)).isSome]))) := by
  set Y := insertAt (End.leg v 0) (passage up c)
    (X.reword (fun w => w.flatMap (ArrowFlow.rmF (passage up c))) X.chords) with hY
  have haway : ∀ l, (Y.strandFrom (End.leg v l)).isSome =
      (X.strandFrom (End.leg v l)).isSome := fun l => by
    rw [hY, isSome_strandFrom_insertAt, strandFrom_reword, Option.isSome_map]
  have hb : Y.bindMarks (slide up
      (up || ((X.strandFrom (End.leg v 0)).isSome == X.vertices.getD v true)) c X.chords.length) =
      X.reword (fun w => w.flatMap (slide up
        (up || ((X.strandFrom (End.leg v 0)).isSome == X.vertices.getD v true)) c X.chords.length))
        X.chords := by
    rw [bindMarks_eq_reword, hY]
    change (insertAt _ _ _).reword _ X.chords = _
    rw [insertAt_reword_of_forget (fun w => by simp [slide]) (fun w => by simp [slide]),
      reword_reword]
    refine reword_congr (fun w _ => ?_) _
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun z _ => ?_
    by_cases hz : z = passage up c
    · simp [slide, ArrowFlow.rmF, hz]
    · simp [ArrowFlow.rmF, hz]
  have hg : ∀ (first : Bool) (N : ℕ), (fun z =>
      if z = (if up then Mark.under c else Mark.over c) then []
      else if z = (if up then Mark.over c else Mark.under c) then
        (if first then [if up then Mark.over c else Mark.under c,
            if up then Mark.over N else Mark.under N]
          else [if up then Mark.over N else Mark.under N,
            if up then Mark.over c else Mark.under c])
      else [z]) = slide up first c N := fun first N => by
    cases up <;> rfl
  have hsY : sgn Y c = true := hs
  unfold moveR4
  simp only [hg, haway, hsY, show ∀ b : Bool, (true == b) = b from fun b => by cases b <;> rfl,
    Bool.not_true, show Y.vertices = X.vertices from rfl,
    show Y.chords = X.chords from rfl]
  rw [hb]
  cases (X.strandFrom (End.leg v 0)).isSome <;> cases (X.strandFrom (End.leg v 1)).isSome <;>
    cases (X.strandFrom (End.leg v 2)).isSome <;> rfl

open WFoamB.Mark in
/-- The diagram of R4 for the arrow end `passage up a` next to the stem of the vertex `v`: the
crossings with the inner edge, numbered `a`, and with the outer edge, numbered last. -/
def slideOffStem (up : Bool) (v a : ℕ) (d : Diagram Unit) : Diagram Bool :=
  insertAt (End.leg v 2) (passage up d.chords.length) (insertAt (End.leg v 1) (passage up a)
    (d.reword (fun w => w.flatMap (slide up
      (up || ((d.strandFrom (End.leg v 0)).isSome == d.vertices.getD v true)) a d.chords.length))
      ((List.replicate d.chords.length true).set a ((d.strandFrom (End.leg v 0)).isSome !=
          (d.strandFrom (End.leg v 1)).isSome) ++
        [(d.strandFrom (End.leg v 0)).isSome != (d.strandFrom (End.leg v 2)).isSome])))

variable {d : Diagram Unit} {up : Bool} {v a : ℕ}

open WFoamB.Mark in
/-- The diagram of R4 is valid. -/
theorem Valid.slideOffStem (hd : d.Valid) (hv : v < d.vertices.length) (ha : a < d.chords.length) :
    (d.slideOffStem up v a).Valid := by
  set n := d.chords.length with hn
  set first := (up || ((d.strandFrom (End.leg v 0)).isSome == d.vertices.getD v true)) with hf
  set q : Mark → List Mark := fun z =>
    if z = passage (!up) a then
      (if first then [passage (!up) a, passage (!up) n] else [passage (!up) n, passage (!up) a])
    else if z = passage up a then [passage up a, passage up n] else [z] with hq
  have hQ : (d.reword (fun w => w.flatMap q) (List.replicate (n + 1) ())).Valid := by
    refine hd.reword_flatMap (k := 1) [passage (!up) a, passage up a]
      (by simp [passage_inj]) ?_ ?_ ?_ ?_ (List.length_replicate ..)
    · intro x hx
      refine ⟨a, ha, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> cases up <;> simp [passage]
    · simp [hq, (passage_ne_wen _ _).symm]
    · intro z _ hz
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      simp [hq, hz.1, hz.2]
    · refine List.perm_iff_count.2 fun z => ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.range_one,
        Nat.add_zero, ← hn, hq, if_true, if_neg (fun e : passage up a = passage (!up) a => by
          simpa using (passage_inj.1 e).1)]
      cases up <;> cases first <;>
      · simp only [passage, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true,
          List.count_append, List.count_cons, List.count_nil]
        omega
  have hmem : ∀ (e : Diagram Unit), e.Valid → ∀ b k, k < e.chords.length →
      passage b k ∈ e.marks := fun e he b k hk => by
    cases b
    exacts [(he.mem_marks hk).1, (he.mem_marks hk).2]
  have hQl : (d.reword (fun w => w.flatMap q) (List.replicate (n + 1) ())).chords.length = n + 1 :=
    List.length_replicate ..
  have h1 := ArrowFlow.valid_insertAt_rmF hQ (passage_ne_wen up a)
    (hmem _ hQ up a (by rw [hQl]; omega)) (ε := End.leg v 1) (hQ.exists_strand_leg hv 1)
  have h2 := ArrowFlow.valid_insertAt_rmF h1 (passage_ne_wen up n)
    (hmem _ h1 up n (by
      change n < (List.replicate (n + 1) ()).length
      simp)) (ε := End.leg v 2) (h1.exists_strand_leg hv 2)
  have e : ∀ (X : Diagram Unit),
      insertAt (End.leg v 2) (passage up n) ((insertAt (End.leg v 1) (passage up a)
        (X.bindMarks (ArrowFlow.rmF (passage up a)))).bindMarks
          (ArrowFlow.rmF (passage up n))) =
      insertAt (End.leg v 2) (passage up n) (insertAt (End.leg v 1) (passage up a)
        (X.reword (fun w => (w.flatMap (ArrowFlow.rmF (passage up a))).flatMap
          (ArrowFlow.rmF (passage up n))) X.chords)) := fun X => by
    have hne : passage up a ≠ passage up n := fun e => ha.ne (passage_inj.1 e).2
    refine congrArg (insertAt _ _) ?_
    rw [bindMarks_eq_reword, bindMarks_eq_reword]
    change (insertAt _ _ _).reword _ X.chords = _
    rw [insertAt_reword (y := passage up a) (fun w => by simp [ArrowFlow.rmF, hne])
      (fun w => by simp [ArrowFlow.rmF, hne]), reword_reword]
  rw [e, reword_reword, chords_reword] at h2
  have hlen : ((List.replicate n true).set a ((d.strandFrom (End.leg v 0)).isSome !=
      (d.strandFrom (End.leg v 1)).isSome) ++ [(d.strandFrom (End.leg v 0)).isSome !=
        (d.strandFrom (End.leg v 2)).isSome]).length = (List.replicate (n + 1) ()).length := by
    simp
  have h3 := h2.setChords hlen
  have heq : d.reword (fun w => ((w.flatMap q).flatMap (ArrowFlow.rmF (passage up a))).flatMap
      (ArrowFlow.rmF (passage up n))) (List.replicate (n + 1) ()) =
      d.reword (fun w => w.flatMap (slide up first a n)) (List.replicate (n + 1) ()) := by
    refine reword_congr (fun w hw => ?_) _
    rw [List.flatMap_assoc, List.flatMap_assoc]
    refine List.flatMap_congr fun z hz => ?_
    have hzn : z ≠ passage up n := fun e => lt_irrefl n (hd.chord_lt (c := n)
      (mem_marks_of_mem_words hw hz) (by rw [e]; cases up <;> rfl))
    by_cases z1 : z = passage up a
    · subst z1
      simp [hq, slide, ArrowFlow.rmF, passage_inj, ha.ne']
    · by_cases z2 : z = passage (!up) a
      · subst z2
        cases hfb : first <;> simp [hq, slide, ArrowFlow.rmF, passage_inj, ha.ne', hfb]
      · simp [hq, slide, ArrowFlow.rmF, z1, z2, hzn]
  rw [heq] at h3
  exact h3

open WFoamB.Mark in
/-- Sliding the crossing adds no wens. -/
theorem wen_mem_slideOffStem (h : Mark.wen ∈ (d.slideOffStem up v a).marks) : Mark.wen ∈ d.marks := by
  refine wen_mem_reword_flatMap (fun z hz => ?_)
    (wen_mem_insertAt (passage_ne_wen _ _) (wen_mem_insertAt (passage_ne_wen _ _) h))
  unfold slide
  split_ifs <;> simp [(passage_ne_wen _ _).symm, Ne.symm hz]

open WFoamB.Mark in
/-- Keeping both slid crossings is R4 applied to keeping the crossing with the stem. -/
theorem kept_slideOffStem (hd : d.Valid) (ha : a < d.chords.length) {S : Finset ℕ}
    (hS : S ⊆ Finset.range d.chords.length) (haS : a ∈ S) :
    (d.slideOffStem up v a).kept (insert d.chords.length S) =
      moveR4 up v (rank S a) (((insertAt (End.leg v 0) (passage up a)
        (d.bindMarks (ArrowFlow.rmF (passage up a)))).mapChords fun _ => true).kept S) := by
  set n := d.chords.length with hn
  set X := (d.mapChords fun _ => true).kept S with hX
  have hnS : n ∉ S := fun h => lt_irrefl n (Finset.mem_range.1 (hS h))
  have hr : ∀ k ≤ n, rank (insert n S) k = rank S k := fun k hk =>
    rank_congr fun i hi => by
      rw [Finset.mem_insert]
      exact or_iff_right (by omega)
  have hN : X.chords.length = rank S n := by
    rw [hX, chords_kept, length_keptAttrs]
    exact congrArg (rank S) (List.length_map _)
  have hz : ∀ z ∈ d.marks, Mark.within (insert n S) z = Mark.within S z ∧
      Mark.map (rank (insert n S)) z = Mark.map (rank S) z := fun z hz => by
    rcases hd.mark_lt hz with rfl | ⟨k, hk, rfl | rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨by simp [show k ≠ n from hk.ne], congrArg Mark.over (hr k hk.le)⟩
    · exact ⟨by simp [show k ≠ n from hk.ne], congrArg Mark.under (hr k hk.le)⟩
  have hL : ((insertAt (End.leg v 0) (passage up a)
      (d.bindMarks (ArrowFlow.rmF (passage up a)))).mapChords fun _ => true).kept S =
      insertAt (End.leg v 0) (passage up (rank S a))
        (X.reword (fun w => w.flatMap (ArrowFlow.rmF (passage up (rank S a)))) X.chords) := by
    change (insertAt (End.leg v 0) (passage up a) (d.reword (fun w => w.flatMap
      (ArrowFlow.rmF (passage up a))) (d.chords.map fun _ => true))).kept S = _
    rw [kept_insertAt _ (by simp [haS]), map_passage]
    refine congrArg (insertAt _ _) ?_
    refine (kept_reword_flatMap_comm d (S' := S) _ X.chords rfl (fun z _ hzS => ?_)
      fun z _ hzS => ?_).trans rfl
    · unfold ArrowFlow.rmF
      by_cases h : z = passage up a
      · simp [h]
      · rw [if_neg h, Mark.keep_singleton hzS, if_neg fun e => h (Mark.map_rank_inj hzS
          (by simp [haS]) (e.trans (map_passage _ _ _).symm))]
    · unfold ArrowFlow.rmF
      split_ifs
      · rfl
      · exact Mark.keep_cons_of_not_within hzS []
  have hsgn : sgn X (rank S a) = true := by
    unfold sgn
    rw [List.getD_eq_getElem?_getD, hX, chords_kept, show (d.mapChords fun _ => true).chords =
      d.chords.map fun _ => true from rfl, getElem?_keptAttrs haS (by simpa using ha)]
    rw [List.getElem?_map]
    cases d.chords[a]? <;> rfl
  rw [hL, moveR4_insertAt X up v _ hsgn, hN]
  have haway : ∀ l, (X.strandFrom (End.leg v l)).isSome =
      (d.strandFrom (End.leg v l)).isSome := fun l => by
    rw [hX, Diagram.kept, strandFrom_reword, Option.isSome_map]
    rfl
  rw [haway, haway, haway, show X.vertices = d.vertices from rfl]
  unfold slideOffStem
  rw [kept_insertAt _ (by simp [← hn]), map_passage, kept_insertAt _ (by simp [haS]),
    map_passage, ← hn, hr a ha.le, hr n le_rfl]
  refine congrArg (insertAt _ _) (congrArg (insertAt _ _) ?_)
  refine (kept_reword_flatMap_comm d (S' := S) _ _ ?_ (fun z hz' hzS => ?_)
    fun z hz' hzS => ?_).trans rfl
  · rw [keptAttrs_concat, List.length_set, List.length_replicate,
      if_pos (Finset.mem_insert_self _ _), keptAttrs_congr (T := S) fun k hk => ?_]
    · refine congrArg (· ++ _) ?_
      rw [hX, chords_kept, show (d.mapChords fun _ => true).chords = List.replicate n true from
        List.map_const' .., List.set_eq_modify, List.set_eq_modify, keptAttrs_modify _ _ haS]
    · rw [Finset.mem_insert]
      simp only [List.length_set, List.length_replicate] at hk
      exact or_iff_right hk.ne
  · unfold slide
    by_cases h1 : z = passage up a
    · simp [h1]
    · rw [if_neg h1, if_neg fun e : Mark.map (rank S) z = passage up (rank S a) => h1
        (Mark.map_rank_inj hzS (by simp [haS]) (e.trans (map_passage _ _ _).symm))]
      by_cases h2 : z = passage (!up) a
      · subst h2
        split_ifs with h3 h4 <;>
          simp [Mark.keep, haS, hr a ha.le, hr n le_rfl] at *
      · rw [if_neg h2, if_neg fun e : Mark.map (rank S) z = passage (!up) (rank S a) => h2
          (Mark.map_rank_inj hzS (by simp [haS]) (e.trans (map_passage _ _ _).symm)),
          Mark.keep_singleton ((hz z hz').1.trans hzS), (hz z hz').2]
  · unfold slide
    by_cases h1 : z = passage up a
    · simp [h1]
    · have h2 : z ≠ passage (!up) a := fun e => by simp [e, haS] at hzS
      rw [if_neg h1, if_neg h2]
      exact Mark.keep_cons_of_not_within ((hz z hz').1.trans hzS) []

open WFoamB.Mark in
/-- Keeping neither slid crossing is keeping not the crossing with the stem. -/
theorem kept_slideOffStem_of_notMem {S : Finset ℕ} (haS : a ∉ S) (hnS : d.chords.length ∉ S) :
    (d.slideOffStem up v a).kept S = ((insertAt (End.leg v 0) (passage up a)
      (d.bindMarks (ArrowFlow.rmF (passage up a)))).mapChords fun _ => true).kept S := by
  change _ = (insertAt (End.leg v 0) (passage up a) (d.reword (fun w => w.flatMap
    (ArrowFlow.rmF (passage up a))) (d.chords.map fun _ => true))).kept S
  unfold slideOffStem
  rw [kept_insertAt_of_not_within _ (by simp [hnS]),
    kept_insertAt_of_not_within _ (by simp [haS]),
    kept_insertAt_of_not_within _ (by simp [haS]), kept_reword_flatMap, kept_reword_flatMap,
    keptAttrs_concat, if_neg (by simpa using hnS), List.append_nil, List.set_eq_modify,
    keptAttrs_modify_of_notMem _ _ haS, List.map_const']
  refine reword_flatMap_congr fun z _ => ?_
  unfold slide ArrowFlow.rmF
  split_ifs <;> simp_all [Mark.keep]

open WFoamB.Mark in
/-- Without the crossing with the outer edge, R4 leaves the crossing with the inner edge. -/
theorem kept_range_slideOffStem (hd : d.Valid) (ha : a < d.chords.length) :
    (d.slideOffStem up v a).kept (Finset.range d.chords.length) =
      ((insertAt (End.leg v 1) (passage up a)
        (d.bindMarks (ArrowFlow.rmF (passage up a)))).mapChords fun _ => true).setChords
          ((List.replicate d.chords.length true).set a ((d.strandFrom (End.leg v 0)).isSome !=
            (d.strandFrom (End.leg v 1)).isSome)) := by
  unfold slideOffStem
  rw [kept_insertAt_of_not_within _ (by simp), kept_insertAt _ (by simp [ha]), map_passage,
    rank_eq_self fun k hk => Finset.mem_range.2 (hk.trans ha), kept_reword_flatMap,
    keptAttrs_concat, if_neg (by simp), List.append_nil,
    keptAttrs_eq_self fun k hk => Finset.mem_range.2 (by simpa using hk)]
  change insertAt _ _ _ = insertAt (End.leg v 1) (passage up a)
    (d.reword (fun w => w.flatMap (ArrowFlow.rmF (passage up a)))
      ((List.replicate d.chords.length true).set a ((d.strandFrom (End.leg v 0)).isSome !=
        (d.strandFrom (End.leg v 1)).isSome)))
  refine congrArg (insertAt _ _) (reword_flatMap_congr fun z hz => ?_)
  have hzw : Mark.within (Finset.range d.chords.length) z = true := by
    rcases hd.mark_lt hz with rfl | ⟨k, hk, rfl | rfl⟩ <;> simp [*]
  rw [Mark.keep_range]
  unfold slide ArrowFlow.rmF
  split_ifs <;> simp_all

open WFoamB.Mark in
/-- With the crossing with the outer edge in place of that with the inner edge, R4 leaves the
crossing with the outer edge. -/
theorem kept_swapChords_slideOffStem (hd : d.Valid) (ha : a < d.chords.length) :
    ((d.slideOffStem up v a).swapChords a d.chords.length).kept (Finset.range d.chords.length) =
      ((insertAt (End.leg v 2) (passage up a)
        (d.bindMarks (ArrowFlow.rmF (passage up a)))).mapChords fun _ => true).setChords
          ((List.replicate d.chords.length true).set a ((d.strandFrom (End.leg v 0)).isSome !=
            (d.strandFrom (End.leg v 2)).isSome)) := by
  set n := d.chords.length with hn
  unfold slideOffStem
  rw [← hn, swapChords_insertAt, swapChords_insertAt, swapChords_reword_flatMap, map_passage,
    map_passage, if_neg ha.ne', if_pos rfl, if_pos rfl, kept_insertAt _ (by simp [ha]),
    kept_insertAt_of_not_within _ (by simp), map_passage,
    rank_eq_self fun k hk => Finset.mem_range.2 (hk.trans ha), kept_reword_flatMap]
  change insertAt _ _ _ = insertAt (End.leg v 2) (passage up a)
    (d.reword (fun w => w.flatMap (ArrowFlow.rmF (passage up a)))
      ((List.replicate d.chords.length true).set a ((d.strandFrom (End.leg v 0)).isSome !=
        (d.strandFrom (End.leg v 2)).isSome)))
  refine congrArg (insertAt _ _) ?_
  set σ := (d.strandFrom (End.leg v 0)).isSome != (d.strandFrom (End.leg v 2)).isSome
  set l := (List.replicate n true).set a ((d.strandFrom (End.leg v 0)).isSome !=
    (d.strandFrom (End.leg v 1)).isSome) ++ [σ] with hl
  have hll : l.length = n + 1 := by simp [hl]
  have e : keptAttrs (Finset.range n) ((List.range l.length).filterMap fun i =>
      l[if i = a then n else if i = n then a else i]?) = (List.replicate n true).set a σ := by
    have hfl := length_filterMap_swap (l := l) (a := a) (b := n) (by omega) (by omega)
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < n
    · have h := getElem?_keptAttrs (S := Finset.range n) (l := (List.range l.length).filterMap
        fun i => l[if i = a then n else if i = n then a else i]?) (Finset.mem_range.2 hi)
        (by omega)
      rw [rank_eq_self fun k hk => Finset.mem_range.2 (hk.trans hi),
        getElem?_filterMap_swap (by omega) (by omega)] at h
      rw [h, List.getElem?_set]
      by_cases hia : i = a
      · subst hia
        rw [if_pos rfl, if_pos rfl, List.getElem?_append_right (by simp)]
        simp [hi]
      · rw [if_neg hia, if_neg hi.ne, if_neg (Ne.symm hia),
          List.getElem?_append_left (by simp [hi]), List.getElem?_set_ne (Ne.symm hia)]
    · rw [List.getElem?_eq_none, List.getElem?_eq_none (by simp; omega)]
      rw [length_keptAttrs, rank_eq_card fun k hk => ?_, Finset.card_range]
      · omega
      · have := Finset.mem_range.1 hk
        omega
  rw [e]
  refine reword_flatMap_congr fun z hz => ?_
  rw [Mark.keep_range]
  unfold slide ArrowFlow.rmF
  by_cases h1 : z = passage up a
  · simp [h1]
  · by_cases h2 : z = passage (!up) a
    · subst h2
      split_ifs <;> simp_all
    · rcases hd.mark_lt hz with rfl | ⟨k, hk, rfl | rfl⟩
      · simp [h1, h2, Mark.map]
      · have hka : k ≠ a := by
          rintro rfl
          cases up <;> simp [passage] at h1 h2
        simp [h1, h2, Mark.map, hka, show k ≠ n from hk.ne, show k < n from hk]
      · have hka : k ≠ a := by
          rintro rfl
          cases up <;> simp [passage] at h1 h2
        simp [h1, h2, Mark.map, hka, show k ≠ n from hk.ne, show k < n from hk]

end Diagram

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {A : Diagram Bool → Prop}
  {K : Type*} [Field K]

/-- A singular foam with the sign of one positive crossing given as `s` is the positive one,
times `1` or `-1`, modulo the singular foams with one more singular crossing. -/
theorem IsFoamData.altClass_setSign_mem (h : IsFoamData M u G A) {e : Diagram Bool}
    (he : e.Valid) (hA : A e) {c : ℕ} (hc : c < e.chords.length) (hs : sgn e c = true) (s : Bool) :
    altClass K M u (e.setChords (e.chords.set c s)) - (if s then (1 : K) else -1) •
      altClass K M u e ∈ singPart K M u A (e.chords.length + 1) := by
  have hs' : e.chords[c] = true := by
    unfold sgn at hs
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc] at hs
  cases s
  · have e1 : e.setChords (e.chords.set c false) = e.modifyChord not c := by
      unfold modifyChord
      rw [List.modify_eq_set, List.getElem?_eq_getElem hc, Option.getD_some, hs', Bool.not_true]
    rw [e1, if_neg (by simp), neg_one_smul, sub_neg_eq_add, add_comm (altClass K M u (_ : _))]
    exact h.altClass_add_modifyChord_mem he hA hc
  · have e1 : e.setChords (e.chords.set c true) = e := by
      conv_lhs => rw [← hs', List.set_getElem_self]
      rfl
    rw [e1, if_pos rfl, one_smul, sub_self]
    exact Submodule.zero_mem _

open WFoamB.Mark in
/-- By R4 the singular crossing with the stem is the sum of the pair of singular crossings with
the inner and the outer edge and of each of these. -/
theorem IsFoamData.altClass_stem_eq (h : IsFoamData M u G A) {d : Diagram Unit} (hd : d.Valid)
    {v a : ℕ} (hv : v < d.vertices.length) (ha : a < d.chords.length) (up : Bool) :
    altClass K M u ((insertAt (End.leg v 0) (passage up a)
        (d.bindMarks (ArrowFlow.rmF (passage up a)))).mapChords fun _ => true) =
      altClass K M u (d.slideOffStem up v a) +
        altClass K M u ((d.slideOffStem up v a).kept (Finset.range d.chords.length)) +
        altClass K M u (((d.slideOffStem up v a).swapChords a d.chords.length).kept
          (Finset.range d.chords.length)) := by
  set n := d.chords.length with hn
  set R := d.slideOffStem up v a with hR
  set T := (insertAt (End.leg v 0) (passage up a)
    (d.bindMarks (ArrowFlow.rmF (passage up a)))).mapChords fun _ => true with hT
  set U := (Finset.range n).erase a with hU
  have hRv : R.Valid := hd.slideOffStem hv ha
  have hRl : R.chords.length = n + 1 := by simp [hR, slideOffStem, Diagram.insertAt, ← hn,
    setStrands]
  have hTv : T.Valid := (ArrowFlow.valid_insertAt_rmF hd (passage_ne_wen up a)
    (by cases up; exacts [(hd.mem_marks ha).1, (hd.mem_marks ha).2])
    (hd.exists_strand_leg hv 0)).mapChords _
  have hTl : T.chords.length = n := List.length_map _
  have h1 : insert a U = Finset.range n := Finset.insert_erase (Finset.mem_range.2 ha)
  have haU : a ∉ U := Finset.notMem_erase _ _
  have hnU : n ∉ U := fun hk => by simp [hU] at hk
  have hrange : insert a (insert n U) = Finset.range (n + 1) := by
    rw [Finset.insert_comm, h1, Finset.range_add_one]
  have hsub : Finset.range n ⊆ Finset.range (n + 1) := Finset.range_subset_range.2 n.le_succ
  have hR4 : ∀ S ⊆ U, keptClass K M u T (insert a S) =
      keptClass K M u R (insert a (insert n S)) := fun S hS => by
    have hS' : insert a S ⊆ Finset.range n := h1 ▸ Finset.insert_subset_insert a hS
    unfold keptClass
    refine congrArg (fun x => Finsupp.single x (1 : K)) ?_
    rw [Finset.insert_comm, hR, hn, kept_slideOffStem hd ha hS' (Finset.mem_insert_self _ _)]
    refine classOf_eq (Cong.of M u (h.orel _ _ ⟨hTv.kept _, ?_, Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨up, v, List.mem_range.2 hv, rank (insert a S) a, List.mem_range.2 ?_, ?_,
        rfl⟩)))))⟩))
    · rw [← kept_slideOffStem hd ha hS' (Finset.mem_insert_self _ _)]
      exact hRv.kept _
    · rw [chords_kept, length_keptAttrs]
      exact rank_lt_rank (Finset.mem_insert_self _ _) (ha.trans_eq hTl.symm)
    · rw [kept_mapChords, kept_insertAt _ (by simp), map_passage]
      obtain ⟨s, hs, hs'⟩ := hd.exists_strand_leg hv 0
      exact nextTo_insertAt (x := passage up _) ⟨_, List.mem_map.2
        ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, rfl⟩, hs'⟩
  have hnone : ∀ S ⊆ U, keptClass K M u T S = keptClass K M u R S := fun S hS => by
    unfold keptClass
    rw [hR, kept_slideOffStem_of_notMem (fun h' => haU (hS h')) fun h' => hnU (hS h')]
  have e1 : altClass K M u T = altSum K (fun S => keptClass K M u R (insert a (insert n S))) U -
      altSum K (keptClass K M u R) U := by
    rw [altClass, hTl, ← h1, altSum_insert K _ haU, altSum_congr hR4, altSum_congr hnone]
  have e2 : altClass K M u R = altSum K (fun S => keptClass K M u R (insert a (insert n S))) U -
      altSum K (fun S => keptClass K M u R (insert a S)) U -
      (altSum K (fun S => keptClass K M u R (insert n S)) U -
        altSum K (keptClass K M u R) U) := by
    rw [altClass, hRl, ← hrange, altSum_insert K _ (by simp [ha.ne, haU]),
      altSum_insert K _ hnU, altSum_insert K _ hnU]
  have e3 : altClass K M u (R.kept (Finset.range n)) =
      altSum K (fun S => keptClass K M u R (insert a S)) U - altSum K (keptClass K M u R) U := by
    rw [altClass_kept (hRl ▸ hsub), ← h1, altSum_insert K _ haU]
  have e4 : altClass K M u ((R.swapChords a n).kept (Finset.range n)) =
      altSum K (fun S => keptClass K M u R (insert n S)) U - altSum K (keptClass K M u R) U := by
    have hv' : (R.swapChords a n).Valid := hRv.swapChords (by omega) (by omega)
    have hl' : (R.swapChords a n).chords.length = n + 1 :=
      (length_filterMap_swap (by omega) (by omega)).trans hRl
    have himg : (insert n U).image (fun i => if i = a then n else if i = n then a else i) =
        Finset.range n := by
      rw [Finset.image_insert, if_neg ha.ne', if_pos rfl,
        Finset.image_congr (g := id) fun i hi => ?_, Finset.image_id, h1]
      have hi' := Finset.mem_coe.1 hi
      rw [if_neg fun e : i = a => haU (e ▸ hi'), if_neg fun e : i = n => hnU (e ▸ hi'), id]
    rw [altClass_kept (hl' ▸ hsub), ← himg, ← altSum_insert K _ hnU]
    refine altSum_keptClass_relabel h.orel hRv hv' (fun k hk => ?_) ?_
    · rw [getElem?_filterMap_swap (by omega) (by omega)]
      congr 1
      split_ifs <;> omega
    · rw [hRl, ← hrange]
      exact Finset.subset_insert _ _
  rw [e1, e2, e3, e4]
  abel

open WFoamB.Mark in
/-- VI, modulo the singular foams with one more singular crossing. -/
theorem IsFoamData.altClass_vi_mem (h : IsFoamData M u G A) {d : Diagram Unit} {v : ℕ} {m : Mark}
    (hd : d.Valid) (hA : A (d.mapChords fun _ => true)) (hv : v < d.vertices.length)
    (hm : m ∈ d.marks) (hmw : m ≠ Mark.wen) :
    (∑ l : Leg, (if d.isOut (End.leg v l) then (1 : K) else -1) • altClass K M u
      ((insertAt (End.leg v l) m (d.bindMarks (ArrowFlow.rmF m))).mapChords fun _ => true)) ∈
        singPart K M u A (d.chords.length + 1) := by
  obtain ⟨up, a, ha, rfl⟩ : ∃ up a, a < d.chords.length ∧ m = passage up a := by
    rcases hd.mark_lt hm with rfl | ⟨k, hk, rfl | rfl⟩
    exacts [absurd rfl hmw, ⟨false, k, hk, rfl⟩, ⟨true, k, hk, rfl⟩]
  set T : Leg → Diagram Bool := fun l => (insertAt (End.leg v l) (passage up a)
    (d.bindMarks (ArrowFlow.rmF (passage up a)))).mapChords fun _ => true with hT
  have hRA : A (d.slideOffStem up v a) := h.adm_mono _ _ hA wen_mem_slideOffStem
  have hTv : ∀ l, (T l).Valid := fun l => (ArrowFlow.valid_insertAt_rmF hd (passage_ne_wen up a)
    hm (hd.exists_strand_leg hv l)).mapChords _
  have hTl : ∀ l, (T l).chords.length = d.chords.length := fun l => List.length_map _
  have hTA : ∀ l, A (T l) := fun l => h.adm_mono _ _ hA fun hw => by
    have hw' := wen_mem_insertAt (d := d.reword (fun w => w.flatMap
      (ArrowFlow.rmF (passage up a))) (d.chords.map fun _ => true)) (passage_ne_wen up a) hw
    exact wen_mem_reword_flatMap (fun z hz => by
      unfold ArrowFlow.rmF
      split_ifs <;> simp [Ne.symm hz]) hw'
  have hrep : ∀ l, (T l).chords = List.replicate d.chords.length true :=
    fun l => List.map_const' ..
  have hsign : ∀ l, altClass K M u ((T l).setChords ((List.replicate d.chords.length true).set a
      ((d.strandFrom (End.leg v 0)).isSome != (d.strandFrom (End.leg v l)).isSome))) -
        (if ((d.strandFrom (End.leg v 0)).isSome != (d.strandFrom (End.leg v l)).isSome) then
          (1 : K) else -1) • altClass K M u (T l) ∈
        singPart K M u A (d.chords.length + 1) := fun l => by
    have := h.altClass_setSign_mem (K := K) (hTv l) (hTA l) (c := a) (by rw [hTl]; exact ha)
      (by rw [sgn, hrep]; simp [List.getD_eq_getElem?_getD, ha])
      ((d.strandFrom (End.leg v 0)).isSome != (d.strandFrom (End.leg v l)).isSome)
    rwa [hTl, hrep] at this
  have hstem := h.altClass_stem_eq (K := K) hd hv ha up
  rw [kept_range_slideOffStem hd ha, kept_swapChords_slideOffStem hd ha] at hstem
  have hout : ∀ l : Leg, d.isOut (End.leg v l) = !(d.strandFrom (End.leg v l)).isSome :=
    fun l => hd.isOut_leg hv l
  rw [Fin.sum_univ_three, hout, hout, hout]
  change (_ • altClass K M u (T 0) + _ • altClass K M u (T 1) + _ • altClass K M u (T 2)) ∈ _
  have h0 := altClass_mem_singPart (K := K) (M := M) (u := u) (hd.slideOffStem hv ha (up := up))
    hRA (m := d.chords.length + 1) (by simp [Diagram.slideOffStem, Diagram.insertAt, setStrands])
  have h1 := hsign 1
  have h2 := hsign 2
  revert h0 h1 h2 hstem
  generalize altClass K M u (T 0) = x0
  generalize altClass K M u (T 1) = x1
  generalize altClass K M u (T 2) = x2
  generalize altClass K M u (d.slideOffStem up v a) = r
  generalize altClass K M u ((T 1).setChords _) = y1
  generalize altClass K M u ((T 2).setChords _) = y2
  intro hstem h0 h1 h2
  subst hstem
  revert h1 h2
  cases (d.strandFrom (End.leg v 0)).isSome <;> cases (d.strandFrom (End.leg v 1)).isSome <;>
    cases (d.strandFrom (End.leg v 2)).isSome <;> intro h1 h2 <;>
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false, Bool.not_false, Bool.not_true,
      Bool.true_bne, Bool.false_bne, if_true, one_smul, neg_smul] at h1 h2 ⊢ <;>
    first
    | (convert Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2 using 1; abel1)
    | (convert Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2) using 1
       abel1)

end WFoamB
