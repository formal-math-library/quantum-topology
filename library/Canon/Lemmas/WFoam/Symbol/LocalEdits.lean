import Canon.Lemmas.WFoam.Symbol.Relabel

/-!
# Local changes of the words of a diagram

A change of the words of a diagram that replaces every mark by a short word
(`d.reword (fun w => w.flatMap g) l`) commutes with keeping some of the chords
(`WFoamB.Diagram.kept_reword_flatMap`); so do the exchange of two kept marks and the property
that two kept marks are neighbours. Such a change keeps a diagram valid when it adds the
passages of new chords next to given marks (`WFoamB.Diagram.Valid.reword_flatMap`).
-/

namespace WFoamB

namespace Mark

/-- Keeping chords commutes with replacing marks by words. -/
theorem keep_flatMap (S : Finset ℕ) (g : Mark → List Mark) :
    ∀ w : List Mark, keep S (w.flatMap g) = w.flatMap fun z => keep S (g z)
  | [] => rfl
  | x :: t => by
    rw [List.flatMap_cons, keep_append, keep_flatMap S g t, List.flatMap_cons]

/-- The renumbering of the kept marks separates them. -/
theorem map_rank_inj {S : Finset ℕ} {x y : Mark} (hx : within S x = true)
    (hy : within S y = true) (h : Mark.map (rank S) x = Mark.map (rank S) y) : x = y := by
  rcases x with (a | a) | ⟨⟩ <;> rcases y with (b | b) | ⟨⟩
  · exact congrArg Mark.over (rank_injOn S (of_decide_eq_true hx) (of_decide_eq_true hy)
      (Sum.inl.inj (Sum.inl.inj h)))
  · exact absurd h (fun h => by cases Sum.inl.inj h)
  · cases h
  · exact absurd h (fun h => by cases Sum.inl.inj h)
  · exact congrArg Mark.under (rank_injOn S (of_decide_eq_true hx) (of_decide_eq_true hy)
      (Sum.inr.inj (Sum.inl.inj h)))
  · cases h
  · cases h
  · cases h
  · rfl

/-- Keeping chords commutes with the exchange of two kept marks. -/
theorem keep_map_swap {S : Finset ℕ} {x y : Mark} (hx : within S x = true)
    (hy : within S y = true) (w : List Mark) :
    keep S (w.map fun z => if z = x then y else if z = y then x else z) =
      (keep S w).map fun z => if z = Mark.map (rank S) x then Mark.map (rank S) y
        else if z = Mark.map (rank S) y then Mark.map (rank S) x else z := by
  unfold keep
  rw [List.filter_map, List.map_map, List.map_map]
  have hf : w.filter (within S ∘ fun z => if z = x then y else if z = y then x else z) =
      w.filter (within S) := by
    refine List.filter_congr fun z _ => ?_
    simp only [Function.comp_apply]
    split_ifs with h1 h2
    · rw [h1, hx, hy]
    · rw [h2, hx, hy]
    · rfl
  rw [hf]
  refine List.map_congr_left fun z hz => ?_
  have hz' := (List.mem_filter.1 hz).2
  simp only [Function.comp_apply]
  by_cases h1 : z = x
  · rw [if_pos h1, h1, if_pos rfl]
  · rw [if_neg h1, if_neg fun h => h1 (map_rank_inj hz' hx h)]
    by_cases h2 : z = y
    · rw [if_pos h2, h2, if_pos rfl]
    · rw [if_neg h2, if_neg fun h => h2 (map_rank_inj hz' hy h)]

/-- Keeping the chords below `n` removes the passages of the others. -/
theorem keep_range (n : ℕ) (w : List Mark) :
    keep (Finset.range n) w = w.filter (within (Finset.range n)) := by
  unfold keep
  conv_rhs => rw [← List.map_id (w.filter _)]
  refine List.map_congr_left fun x hx => ?_
  have hx' := (List.mem_filter.1 hx).2
  rcases x with (c | c) | u
  · exact congrArg Mark.over (rank_eq_self fun k hk =>
      Finset.mem_range.2 (hk.trans (Finset.mem_range.1 (of_decide_eq_true hx'))))
  · exact congrArg Mark.under (rank_eq_self fun k hk =>
      Finset.mem_range.2 (hk.trans (Finset.mem_range.1 (of_decide_eq_true hx'))))
  · rfl

end Mark

namespace Diagram

variable {σ τ : Type}

/-- Keeping chords commutes with replacing marks by words. -/
theorem kept_reword_flatMap (d : Diagram σ) (g : Mark → List Mark) (l : List τ)
    (S : Finset ℕ) :
    (d.reword (fun w => w.flatMap g) l).kept S =
      d.reword (fun w => w.flatMap fun z => Mark.keep S (g z)) (keptAttrs S l) := by
  unfold kept
  rw [reword_reword, chords_reword]
  exact reword_congr (fun w _ => Mark.keep_flatMap S g w) _

/-- Two rules that replace every mark of a diagram by the same word change it in the same
way. -/
theorem reword_flatMap_congr {d : Diagram σ} {g g' : Mark → List Mark} {l : List τ}
    (h : ∀ z ∈ d.marks, g z = g' z) :
    d.reword (fun w => w.flatMap g) l = d.reword (fun w => w.flatMap g') l :=
  reword_congr (fun _ hw => List.flatMap_congr fun z hz => h z (mem_marks_of_mem_words hw hz)) _

/-- The exchange of two marks after every mark is replaced by a word. -/
theorem swapMarks_reword_flatMap (d : Diagram σ) (g : Mark → List Mark) (l : List τ)
    (x y : Mark) :
    (d.reword (fun w => w.flatMap g) l).swapMarks x y = d.reword (fun w => w.flatMap fun z =>
      (g z).map fun z => if z = x then y else if z = y then x else z) l := by
  unfold swapMarks
  rw [mapMarks_eq_reword, reword_reword, chords_reword]
  exact reword_congr (fun w _ => List.map_flatMap) _

/-- Keeping chords commutes with the exchange of two kept marks. -/
theorem kept_swapMarks (d : Diagram σ) {S : Finset ℕ} {x y : Mark}
    (hx : Mark.within S x = true) (hy : Mark.within S y = true) :
    (d.swapMarks x y).kept S =
      (d.kept S).swapMarks (Mark.map (rank S) x) (Mark.map (rank S) y) := by
  unfold kept swapMarks
  rw [mapMarks_eq_reword, mapMarks_eq_reword, reword_reword, reword_reword, chords_reword,
    chords_reword]
  exact reword_congr (fun w _ => Mark.keep_map_swap hx hy w) _

/-- Two kept neighbours stay neighbours. -/
theorem Before.kept {d : Diagram σ} {x y : Mark} (h : Before x y d) {S : Finset ℕ}
    (hx : Mark.within S x = true) (hy : Mark.within S y = true) :
    Before (Mark.map (rank S) x) (Mark.map (rank S) y) (d.kept S) := by
  obtain ⟨w, hw, u, v, rfl⟩ := h
  refine ⟨Mark.keep S (u ++ [x, y] ++ v), ?_, Mark.keep S u, Mark.keep S v, ?_⟩
  · unfold Diagram.kept
    rw [words_reword]
    exact List.mem_map_of_mem hw
  · rw [Mark.keep_append, Mark.keep_append, Mark.keep_cons_of_within hx, Mark.keep_singleton hy]

/-- Two kept marks that are consecutive in one order or the other stay so. -/
theorem Adjacent.kept {d : Diagram σ} {x y : Mark} (h : Adjacent x y d) {S : Finset ℕ}
    (hx : Mark.within S x = true) (hy : Mark.within S y = true) :
    Adjacent (Mark.map (rank S) x) (Mark.map (rank S) y) (d.kept S) :=
  h.imp (fun h => h.kept hx hy) fun h => h.kept hy hx

/-- The letters of a word that replaces a mark of the diagram are neighbours. -/
theorem before_reword_flatMap {d : Diagram σ} {g : Mark → List Mark} {l : List τ} {x y z : Mark}
    (hz : z ∈ d.marks) (h : [x, y] <:+: g z) :
    Before x y (d.reword (fun w => w.flatMap g) l) := by
  obtain ⟨w, hw, hzw⟩ := List.mem_flatten.1 hz
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hzw
  refine ⟨(p ++ z :: q).flatMap g, by rw [words_reword]; exact List.mem_map_of_mem hw, h.trans ?_⟩
  refine ⟨p.flatMap g, q.flatMap g, ?_⟩
  simp

/-- A change of the words that the kept chords do not see. -/
theorem kept_reword_flatMap_eq_self {d : Diagram σ} {g : Mark → List Mark} {l : List σ}
    {S : Finset ℕ} (h : ∀ z ∈ d.marks, Mark.keep S (g z) = [z])
    (hl : keptAttrs S l = d.chords) : (d.reword (fun w => w.flatMap g) l).kept S = d := by
  rw [kept_reword_flatMap, reword_flatMap_congr (g' := fun z => [z]) h, hl, reword_eq,
    mapWords_eq_self fun w _ => List.flatMap_singleton' w]
  rfl

/-- Keeping chords in a diagram with marks replaced by words, when the kept letters of the words
depend on the kept marks only. -/
theorem kept_reword_flatMap_comm (d : Diagram σ) {g g' : Mark → List Mark} {S S' : Finset ℕ}
    (l : List τ) (l' : List τ) (hl : keptAttrs S l = l')
    (hin : ∀ z ∈ d.marks, Mark.within S' z = true →
      Mark.keep S (g z) = g' (Mark.map (rank S') z))
    (hout : ∀ z ∈ d.marks, Mark.within S' z = false → Mark.keep S (g z) = []) :
    (d.reword (fun w => w.flatMap g) l).kept S =
      (d.kept S').reword (fun w => w.flatMap g') l' := by
  rw [kept_reword_flatMap, hl]
  unfold kept
  rw [reword_reword]
  refine reword_congr (fun w hw => ?_) _
  have key : ∀ v : List Mark, (∀ z ∈ v, z ∈ d.marks) →
      (v.flatMap fun z => Mark.keep S (g z)) = (Mark.keep S' v).flatMap g' := by
    intro v
    induction v with
    | nil => exact fun _ => rfl
    | cons z t ih =>
      intro h
      rw [List.flatMap_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      cases hz : Mark.within S' z
      · rw [hout z (h z List.mem_cons_self) hz, Mark.keep_cons_of_not_within hz]
        rfl
      · rw [hin z (h z List.mem_cons_self) hz, Mark.keep_cons_of_within hz, List.flatMap_cons]
  exact key w fun z hz => mem_marks_of_mem_words hw hz

/-- Exchanging two chords after every mark is replaced by a word. -/
theorem swapChords_reword_flatMap (d : Diagram σ) (g : Mark → List Mark) (l : List τ) (a b : ℕ) :
    (d.reword (fun w => w.flatMap g) l).swapChords a b =
      d.reword (fun w => w.flatMap fun z =>
        (g z).map (Mark.map fun i => if i = a then b else if i = b then a else i))
        ((List.range l.length).filterMap
          fun i => l[if i = a then b else if i = b then a else i]?) := by
  change ((d.reword (fun w => w.flatMap g) l).reword (fun w => w.map _) _) = _
  rw [reword_reword]
  exact reword_congr (fun w _ => List.map_flatMap) _

/-- Replacing marks by words without wens adds no wens. -/
theorem wen_mem_reword_flatMap {d : Diagram σ} {g : Mark → List Mark} {l : List τ}
    (hg : ∀ z, z ≠ Mark.wen → Mark.wen ∉ g z)
    (h : Mark.wen ∈ (d.reword (fun w => w.flatMap g) l).marks) : Mark.wen ∈ d.marks := by
  rw [show (d.reword (fun w => w.flatMap g) l).marks = d.marks.flatMap g from
    marks_bindMarks g d] at h
  obtain ⟨z, hz, h⟩ := List.mem_flatMap.1 h
  by_contra hw
  exact hg z (fun e => hw (e ▸ hz)) h

/-- Putting a passage next to an end adds no wens. -/
theorem wen_mem_insertAt {d : Diagram σ} {ε : End} {x : Mark} (hx : x ≠ Mark.wen)
    (h : Mark.wen ∈ (insertAt ε x d).marks) : Mark.wen ∈ d.marks := by
  unfold Diagram.marks Diagram.words at h ⊢
  unfold Diagram.insertAt setStrands at h
  simp only [strands_mk, loops_mk, List.map_map, List.flatten_append, List.mem_append,
    List.mem_flatten, List.mem_map, Function.comp_apply] at h ⊢
  rcases h with ⟨w, ⟨s, hs, rfl⟩, hw⟩ | h
  · refine Or.inl ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    split_ifs at hw with h1 h2
    · exact (List.mem_cons.1 hw).resolve_left hx.symm
    · exact (List.mem_append.1 hw).resolve_right fun e => hx (List.mem_singleton.1 e).symm
    · exact hw
  · exact Or.inr h

/-- Replacing every mark by a word keeps a diagram valid when the marks in `P` are replaced by
words made of themselves and of the passages of `k` new chords, each once, and the other marks
stay. -/
theorem Valid.reword_flatMap {d : Diagram σ} (hd : d.Valid) {g : Mark → List Mark} {l : List τ}
    {k : ℕ} (P : List Mark) (hP : P.Nodup)
    (hPsub : ∀ x ∈ P, ∃ c < d.chords.length, x = Mark.over c ∨ x = Mark.under c)
    (hwen : g Mark.wen = [Mark.wen]) (hg : ∀ z ∈ d.marks, z ∉ P → g z = [z])
    (hperm : (P.flatMap g).Perm (P ++ (List.range k).flatMap fun i =>
      [Mark.over (d.chords.length + i), Mark.under (d.chords.length + i)]))
    (hl : l.length = d.chords.length + k) :
    (d.reword (fun w => w.flatMap g) l).Valid := by
  refine ⟨?_, ?_⟩
  · rw [strandEnds_reword]
    exact hd.1
  have hnd : ((List.range d.chords.length).flatMap
      fun c => [Mark.over c, Mark.under c]).Nodup := nodup_flatMap_passages List.nodup_range
  have hm : (d.reword (fun w => w.flatMap g) l).marks = d.marks.flatMap g :=
    marks_bindMarks g d
  rw [hm, chords_reword, hl, List.range_add, List.flatMap_append, List.flatMap_map]
  have h1 : ((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]).Perm
      (P ++ ((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]).filter
        fun z => decide (z ∉ P)) := by
    refine (List.perm_ext_iff_of_nodup hnd ?_).2 fun z => ?_
    · refine hP.append (hnd.filter _) fun z hz hz' => ?_
      exact of_decide_eq_true (List.mem_filter.1 hz').2 hz
    · rw [List.mem_append, List.mem_filter, decide_eq_true_iff]
      refine ⟨fun h => (em (z ∈ P)).imp id fun h' => ⟨h, h'⟩, fun h => h.elim (fun hz => ?_) And.left⟩
      obtain ⟨c, hc, rfl | rfl⟩ := hPsub z hz <;>
        exact List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, by simp⟩
  have hwens : (d.marks.filter fun z => !decide (z ≠ Mark.wen)).flatMap g =
      d.marks.filter fun z => !decide (z ≠ Mark.wen) := by
    conv_rhs => rw [← List.flatMap_singleton' (l := d.marks.filter _)]
    refine List.flatMap_congr fun z hz => ?_
    obtain rfl : z = Mark.wen := by simpa using (List.mem_filter.1 hz).2
    exact hwen
  have h2 : (d.marks.flatMap g).Perm
      ((((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]).flatMap g) ++
        d.marks.filter fun z => !decide (z ≠ Mark.wen)) := by
    refine ((List.filter_append_perm (fun z => decide (z ≠ Mark.wen)) d.marks).symm.flatMap_right
      g).trans ?_
    rw [List.flatMap_append, hwens]
    exact (hd.2.flatMap_right g).append_right _
  have h3 : (((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]).flatMap
      g).Perm ((List.range d.chords.length).flatMap (fun c => [Mark.over c, Mark.under c]) ++
        (List.range k).flatMap fun i =>
          [Mark.over (d.chords.length + i), Mark.under (d.chords.length + i)]) := by
    refine (h1.flatMap_right g).trans ?_
    rw [List.flatMap_append]
    refine ((hperm.append_right _).trans ?_).trans ((h1.append_right _).symm)
    rw [List.append_assoc, List.append_assoc]
    refine List.Perm.append_left P (List.perm_append_comm.trans ?_)
    refine List.Perm.append_right _ (List.Perm.of_eq ?_)
    conv_rhs => rw [← List.flatMap_singleton' (l := List.filter _ _)]
    refine List.flatMap_congr fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := List.mem_filter.1 hz
    exact hg z (List.mem_filter.1 (hd.2.mem_iff.2 hz1)).1 (of_decide_eq_true hz2)
  refine ((h2.filter _).trans ?_).trans h3
  rw [List.filter_append, List.filter_filter]
  have e1 : (d.marks.filter fun a => decide (a ≠ Mark.wen) && !decide (a ≠ Mark.wen)) = [] := by
    simp
  rw [e1, List.append_nil]
  refine List.Perm.of_eq (List.filter_eq_self.2 fun z hz => decide_eq_true ?_)
  have hz' := h3.mem_iff.1 hz
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hz'
  rcases hz' with ⟨c, -, rfl | rfl⟩ | ⟨c, -, rfl | rfl⟩ <;>
    first | exact over_ne_wen _ | exact under_ne_wen _

/-- Exchanging two marks does not depend on their order. -/
theorem swapMarks_comm (d : Diagram σ) (x y : Mark) : d.swapMarks x y = d.swapMarks y x := by
  unfold swapMarks
  congr 1
  funext z
  split_ifs <;> simp_all

/-- Putting a kept mark next to an end commutes with keeping chords. -/
theorem kept_insertAt (d : Diagram σ) {S : Finset ℕ} {x : Mark} (hx : Mark.within S x = true)
    (ε : End) :
    (insertAt ε x d).kept S = insertAt ε (Mark.map (rank S) x) (d.kept S) :=
  insertAt_reword (fun w => Mark.keep_cons_of_within hx w)
    (fun w => by rw [Mark.keep_append, Mark.keep_singleton hx]) ε _ d

/-- Putting a mark that is not kept next to an end is not seen by the kept chords. -/
theorem kept_insertAt_of_not_within (d : Diagram σ) {S : Finset ℕ} {x : Mark}
    (hx : Mark.within S x = false) (ε : End) : (insertAt ε x d).kept S = d.kept S :=
  insertAt_reword_of_forget (fun w => Mark.keep_cons_of_not_within hx w)
    (fun w => by rw [Mark.keep_append, Mark.keep_cons_of_not_within hx, Mark.keep_nil,
      List.append_nil]) ε _ d

/-- Exchanging two chords after a mark is put next to an end. -/
theorem swapChords_insertAt (d : Diagram σ) (ε : End) (x : Mark) (a b : ℕ) :
    (insertAt ε x d).swapChords a b = insertAt ε
      (Mark.map (fun i => if i = a then b else if i = b then a else i) x) (d.swapChords a b) :=
  insertAt_reword (φ := fun w => w.map
      (Mark.map fun i => if i = a then b else if i = b then a else i))
    (fun _ => List.map_cons) (fun _ => List.map_append) ε _ d

/-- Putting a mark next to an end does not change the ends at which edges start. -/
theorem isSome_strandFrom_insertAt (d : Diagram σ) (ε : End) (x : Mark) (e : End) :
    ((insertAt ε x d).strandFrom e).isSome = (d.strandFrom e).isSome := by
  have h : ((d.strands.map (ArrowFlow.insS ε x)).find? fun s => decide (s.1 = e)) =
      (d.strands.find? fun s => decide (s.1 = e)).map (ArrowFlow.insS ε x) := by
    rw [List.find?_map]
    congr 2
    funext t
    simp only [Function.comp_apply, ArrowFlow.insS_fst]
  change ((d.strands.map (ArrowFlow.insS ε x)).find? fun s => decide (s.1 = e)).isSome = _
  rw [h, Option.isSome_map]
  rfl

/-- In a valid diagram an edge starts at a leg exactly when none stops there. -/
theorem Valid.isOut_leg {d : Diagram σ} (hd : d.Valid) {v : ℕ} (hv : v < d.vertices.length)
    (l : Leg) : d.isOut (End.leg v l) = !(d.strandFrom (End.leg v l)).isSome := by
  obtain ⟨s, hs, h⟩ := hd.exists_strand_leg hv l
  have hnd : d.strandEnds.Nodup := HasSkeleton.nodup_strandEnds hd.1
  have hc := List.nodup_iff_count_le_one.1 hnd (End.leg v l)
  rw [count_strandEnds] at hc
  rcases h with h | h
  · have h1 : End.leg v l ∈ d.starts := List.mem_map.2 ⟨s, hs, h⟩
    have h2 : End.leg v l ∉ d.stops := fun h2 => by
      have := List.count_pos_iff.2 h1
      have := List.count_pos_iff.2 h2
      omega
    rw [strandFrom_isSome_iff.2 h1, Bool.not_true, ← Bool.not_eq_true, isOut_iff]
    exact h2
  · have h1 : End.leg v l ∈ d.stops := List.mem_map.2 ⟨s, hs, h⟩
    have h2 : End.leg v l ∉ d.starts := fun h2 => by
      have := List.count_pos_iff.2 h1
      have := List.count_pos_iff.2 h2
      omega
    rw [isOut_iff.2 h1, show (d.strandFrom (End.leg v l)).isSome = false from
      Bool.eq_false_iff.2 fun e => h2 (strandFrom_isSome_iff.1 e)]
    rfl

/-- A mark put next to an end of an edge is the mark nearest to the end. -/
theorem nextTo_insertAt {d : Diagram σ} {ε : End} {x : Mark}
    (h : ∃ s ∈ d.strands, s.1 = ε ∨ s.2.2 = ε) : NextTo x ε (insertAt ε x d) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
  by_cases h1 : s.1 = ε
  · rw [if_pos h1]
    exact Or.inl ⟨h1, rfl⟩
  · rw [if_neg h1, if_pos (h.resolve_left h1)]
    exact Or.inr ⟨h.resolve_left h1, List.getLast?_concat ..⟩

/-- Changing one attribute of a list with one more element at its end. -/
theorem modify_concat (f : σ → σ) (a : σ) : ∀ (l : List σ) (c : ℕ),
    (l ++ [a]).modify c f = l.modify c f ++ [if c = l.length then f a else a]
  | [], 0 => rfl
  | [], _ + 1 => by simp
  | _ :: _, 0 => by simp
  | x :: l, c + 1 => by
    rw [List.cons_append, List.modify_succ_cons, modify_concat f a l c, List.modify_succ_cons,
      List.cons_append, List.length_cons]
    simp only [Nat.succ_inj]

/-- Changing the attribute of a kept chord, on the kept attributes. -/
theorem keptAttrs_modify (l : List σ) (f : σ → σ) {c : ℕ} {S : Finset ℕ} (hc : c ∈ S) :
    keptAttrs S (l.modify c f) = (keptAttrs S l).modify (rank S c) f := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [modify_concat, keptAttrs_concat, keptAttrs_concat, List.length_modify, ih]
    by_cases hl : l.length ∈ S
    · rw [if_pos hl, if_pos hl, modify_concat, length_keptAttrs]
      congr 2
      exact if_congr ⟨fun e => by rw [e], fun e => rank_injOn S hc hl e⟩ rfl rfl
    · rw [if_neg hl, if_neg hl, List.append_nil, List.append_nil]

/-- Changing the attribute of a chord that is not kept is not seen by the kept attributes. -/
theorem keptAttrs_modify_of_notMem (l : List σ) (f : σ → σ) {c : ℕ} {S : Finset ℕ}
    (hc : c ∉ S) : keptAttrs S (l.modify c f) = keptAttrs S l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [modify_concat, keptAttrs_concat, keptAttrs_concat, List.length_modify, ih]
    by_cases hl : l.length ∈ S
    · rw [if_pos hl, if_pos hl, if_neg fun e : c = l.length => hc (e ▸ hl)]
    · rw [if_neg hl, if_neg hl]

/-- Changing the attribute of a kept chord commutes with keeping chords. -/
theorem kept_modifyChord (d : Diagram σ) (f : σ → σ) {c : ℕ} {S : Finset ℕ} (hc : c ∈ S) :
    (d.modifyChord f c).kept S = (d.kept S).modifyChord f (rank S c) :=
  congrArg (d.reword (Mark.keep S)) (keptAttrs_modify d.chords f hc)

/-- Changing the attribute of a chord that is not kept is not seen by the kept chords. -/
theorem kept_modifyChord_of_notMem (d : Diagram σ) (f : σ → σ) {c : ℕ} {S : Finset ℕ}
    (hc : c ∉ S) : (d.modifyChord f c).kept S = d.kept S :=
  congrArg (d.reword (Mark.keep S)) (keptAttrs_modify_of_notMem d.chords f hc)

/-- Replacing the attributes by as many attributes keeps a diagram valid. -/
theorem Valid.setChords {d : Diagram σ} (hd : d.Valid) {l : List τ}
    (hl : l.length = d.chords.length) : (d.setChords l).Valid :=
  ⟨hd.1, by rw [show (d.setChords l).chords.length = d.chords.length from hl]; exact hd.2⟩

/-- Changing the attributes keeps a diagram valid. -/
theorem Valid.mapChords {d : Diagram σ} (hd : d.Valid) (f : σ → τ) : (d.mapChords f).Valid := by
  refine ⟨hd.1, ?_⟩
  rw [show (d.mapChords f).chords.length = d.chords.length from List.length_map f]
  exact hd.2

end Diagram

end WFoamB
