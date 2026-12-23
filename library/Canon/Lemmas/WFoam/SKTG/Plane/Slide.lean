import Canon.Lemmas.WFoam.SKTG.Plane.Dress

/-!
# The fourth Reidemeister move keeps the planar diagrams

A piece of an edge is moved over or under a vertex. Both diagrams come from one diagram, in which
the piece passes by: one mark is put next to one leg of the vertex, or two marks next to the two
other legs. The flows and the heights on the outside are the same, so both diagrams are planar or
both are not.

## Main results

* `WFoamB.SKTG.IsPlain.isDiagram_slide_iff`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {d : Diagram Bool} {up : Bool} {v c : ℕ} {l : Leg}

/-- Both sides of the fourth move, over the diagram from which the passage on the leg is taken out.
-/
theorem IsPlain.eq_dress_slide (h : IsPlain d) (hv : v < d.vertices.length)
    (hc : c < d.chords.length)
    (hn : NextTo (legMark up c) (End.leg v l) d) :
    Around up v c d.chords.length (dropLegMark up c d) ∧
    d = (dropLegMark up c d).dress (fun z => [z])
      (fun ε => if ε = End.leg v l then [legMark up c] else []) d.chords ∧
    slide up v l c d = (dropLegMark up c d).dress
      (fun z => if z = pieceMark up c then
        pair up ((sgn d c == away d (End.leg v l)) == up) c d.chords.length else [z])
      (fun ε => if ε = End.leg v (l + 1) then [legMark up c] else
        if ε = End.leg v (l + 2) then [legMark up d.chords.length] else [])
      (d.chords.set c (if away d (End.leg v l) != away d (End.leg v (l + 1))
        then sgn d c else !sgn d c) ++
        [if away d (End.leg v l) != away d (End.leg v (l + 2)) then sgn d c else !sgn d c]) := by
  have hm := h.marks_perm
  set n := d.chords.length with hnd
  have hmem : legMark up c ∈ allMarks n :=
    List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, by cases up <;> simp [legMark]⟩
  have hcount : d.marks.count (legMark up c) = 1 := by
    rw [hm.count_eq]
    exact List.count_eq_one_of_mem (nodup_allMarks n) hmem
  have he := eq_dress_dropLegMark h.valid hcount hn
  set e := dropLegMark up c d with hed
  have hA : Around up v c n e := by
    refine ⟨hv, hc, ?_, ?_⟩
    · have e1 : e.strandEnds = d.strandEnds := by
        simp [hed, dropLegMark, strandEnds, bindMarks, setStrands, setLoops, Diagram.mk,
          strands, List.flatMap_map]
      rw [e1]
      exact h.valid.1
    · have hnd : d.marks.Nodup := hm.nodup_iff.2 (nodup_allMarks n)
      have he : e.marks = d.marks.erase (legMark up c) := by
        rw [hed, dropLegMark, Diagram.marks_bindMarks, hnd.erase_eq_filter]
        induction d.marks with
        | nil => rfl
        | cons a t ih =>
          rw [List.flatMap_cons, ih, List.filter_cons]
          by_cases ha : a = legMark up c <;> simp [ha]
      rw [he]
      exact (List.perm_cons_erase (hm.mem_iff.2 hmem)).symm.trans hm
  refine ⟨hA, he, ?_⟩
  have key : ∀ (B : Mark → List Mark) (X : List Bool), B (legMark up c) = [] →
      ((insertAt (End.leg v (l + 2)) (legMark up n) (insertAt (End.leg v (l + 1)) (legMark up c)
        (d.bindMarks B))).setChords X) =
          e.dress B (fun ε => if ε = End.leg v (l + 1) then [legMark up c] else
          if ε = End.leg v (l + 2) then [legMark up n] else []) X := fun B X hB => by
    rw [he, bindMarks_dress _ (fun ε z hz => by
        split_ifs at hz
        · rw [List.mem_singleton.1 hz, hB]
          exact Nat.zero_le 1
        · exact absurd hz List.not_mem_nil),
      insertAt_dress _ _ _ hA.strand_ne, insertAt_dress _ _ _ hA.strand_ne, setChords_dress]
    refine dress_congr _ (fun z _ => List.flatMap_singleton ..) fun ε => ?_
    have h0 : (if ε = End.leg v l then [legMark up c] else []).flatMap B = [] := by
      split_ifs
      · rw [List.flatMap_singleton, hB]
      · rfl
    rw [h0]
    have hne : End.leg v (l + 1) ≠ End.leg v (l + 2) := by
      rw [Ne, leg_ne]
      fin_cases l <;> decide
    by_cases h1 : ε = End.leg v (l + 1)
    · rw [if_neg (h1 ▸ hne), if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
  exact (key _ _ (if_pos rfl)).trans
    (dress_congr _ (fun z hz => if_neg (hA.mark_lt hz).2) fun _ => rfl)

section Values

variable {α : Type*} {ι : α → α} {F : Mark → Bool → α} {E : End → α} {e : Diagram Bool} {n : ℕ}
  {q : Bool}

/-- Values at the ends, with the value beyond the mark `m` at the end `ε`. -/
def beyond (e : Diagram Bool) (m : Mark) (ε : End) (F : Mark → Bool → α)
    (E : End → α) (ε' : End) : α :=
  if ε' = ε then F m (away e ε) else E ε'

/-- Values at the marks, with those on the outer sides of the consecutive marks `x` and `y` at `x`.
-/
def merged (x y : Mark) (q : Bool) (F : Mark → Bool → α) (z : Mark) (i : Bool) : α :=
  if z = x ∧ i = q then F y i else F z i

theorem hasSkeleton_dress {W : Mark → List Mark} {g : End → List Mark} {cs : List Bool}
    (he : e.HasSkeleton) : (e.dress W g cs).HasSkeleton := by
  unfold HasSkeleton
  rw [strandEnds_dress]
  exact he

theorem away_dress {W : Mark → List Mark} {g : End → List Mark} {cs : List Bool} {ε : End} :
    away (e.dress W g cs) ε = away e ε :=
  isSome_strandFrom_dress ..

/-- Values that follow a diagram with a mark put next to an end. -/
theorem follows_crossed (hι : Involutive ι) (he : e.HasSkeleton) {m : Mark} {ε : End}
    (hε : ε ∈ e.strandEnds) (cs : List Bool) :
    Follows ι F E E (e.dress (fun z => [z]) (fun ε' => if ε' = ε then [m] else []) cs) ↔
      F m (!away e ε) = ι (E ε) ∧ Follows ι F (beyond e m ε F E) (beyond e m ε F E) e := by
  have hw : F m (!away e ε) = ι (E ε) → Wears ι F (beyond e m ε F E) F E (fun z => [z])
      (fun ε' => if ε' = ε then [m] else []) e := fun h => by
    refine wears_of_ends he (fun x _ => ⟨List.cons_ne_nil _ _, (hι _).symm, rfl⟩) fun ε' => ?_
    by_cases hε' : ε' = ε
    · subst hε'
      exact Or.inr ⟨m, if_pos rfl, h, (if_pos rfl).symm⟩
    · exact Or.inl ⟨if_neg hε', (if_neg hε').symm⟩
  refine ⟨fun h => ?_, fun h => ((hw h.1).follows_iff hι cs).2 h.2⟩
  have hl : F m (!away e ε) = ι (E ε) := by
    have := h.nextTo hι (hasSkeleton_dress he) (nextTo_dress _ cs hε (if_pos rfl))
    rwa [away_dress] at this
  exact ⟨hl, ((hw hl).follows_iff hι cs).1 h⟩

/-- Values that follow a diagram in which a mark is doubled and marks are put next to two ends. -/
theorem follows_slid (hι : Involutive ι) (he : e.HasSkeleton) {x y m m' : Mark} {ε ε' : End}
    (hx : x ∈ e.marks) (hε : ε ∈ e.strandEnds) (hε' : ε' ∈ e.strandEnds) (hne : ε' ≠ ε)
    (cs : List Bool) :
    Follows ι F E E (e.dress (fun z => if z = x then if q then [x, y] else [y, x] else [z])
      (fun δ => if δ = ε then [m] else if δ = ε' then [m'] else []) cs) ↔
      (F m (!away e ε) = ι (E ε) ∧ F m' (!away e ε') = ι (E ε') ∧ F y (!q) = ι (F x q)) ∧
        Follows ι (merged x y q F) (beyond e m ε F (beyond e m' ε' F E))
          (beyond e m ε F (beyond e m' ε' F E)) e := by
  set W : Mark → List Mark := fun z => if z = x then if q then [x, y] else [y, x] else [z] with hW
  set g : End → List Mark := fun δ => if δ = ε then [m] else if δ = ε' then [m'] else [] with hg
  have hw : F m (!away e ε) = ι (E ε) ∧ F m' (!away e ε') = ι (E ε') ∧ F y (!q) = ι (F x q) →
      Wears ι (merged x y q F) (beyond e m ε F (beyond e m' ε' F E)) F E W g e :=
        fun ⟨h1, h2, h3⟩ => by
    refine wears_of_ends he (fun z _ => ?_) fun δ => ?_
    · by_cases hz : z = x
      · subst hz
        cases q
        · have h3' : F z false = ι (F y true) := ((congrArg ι h3).trans (hι _)).symm
          simp [hW, Runs, merged, hι _, h3']
        · have h3' : F y false = ι (F z true) := h3
          simp [hW, Runs, merged, hι _, h3']
      · simp [hW, Runs, merged, hι _, hz]
    · by_cases h : δ = ε
      · subst h
        exact Or.inr ⟨m, if_pos rfl, h1, (if_pos rfl).symm⟩
      · by_cases h' : δ = ε'
        · subst h'
          exact Or.inr ⟨m', (if_neg h).trans (if_pos rfl), h2, ((if_neg h).trans (if_pos rfl)).symm⟩
        · exact Or.inl ⟨(if_neg h).trans (if_neg h'), ((if_neg h).trans (if_neg h')).symm⟩
  refine ⟨fun h => ?_, fun h => ((hw h.1).follows_iff hι cs).2 h.2⟩
  have h1 := h.nextTo hι (hasSkeleton_dress he) (nextTo_dress W cs hε (if_pos rfl))
  have h2 := h.nextTo hι (hasSkeleton_dress he)
    (nextTo_dress W cs hε' ((if_neg hne).trans (if_pos rfl)))
  rw [away_dress] at h1 h2
  have h3 : F y (!q) = ι (F x q) := by
    cases q
    · have := h.joined hι (Or.inl
        (mem_links_of_before (before_dress_mark g (F := W) cs hx (x := y) (y := x)
        (u := []) (v := []) (by simp [hW]))))
      exact ((congrArg ι this).trans (hι _)).symm
    · exact h.joined hι (Or.inl
        (mem_links_of_before (before_dress_mark g (F := W) cs hx (x := x) (y := y)
        (u := []) (v := []) (by simp [hW]))))
  exact ⟨⟨h1, h2, h3⟩, ((hw ⟨h1, h2, h3⟩).follows_iff hι cs).1 h⟩

/-- Values on a diagram, with the value `p` at the end `ε` after a mark is put next to it. -/
theorem Follows.crossed (h : Follows ι F E E e) (hι : Involutive ι) (he : e.HasSkeleton) {m : Mark}
    (hm : m ∉ e.marks) {ε : End} (hε : ε ∈ e.strandEnds) (p : α) (cs : List Bool) :
    Follows ι (update F m fun i => if i = away e ε then E ε else ι p) (update E ε p) (update E ε p)
      (e.dress (fun z => [z]) (fun ε' => if ε' = ε then [m] else []) cs) := by
  have hE : ∀ ε', E ε' = beyond e m ε (update F m fun i => if i = away e ε then E ε else ι p)
      (update E ε p) ε' := fun ε' => by
    by_cases h : ε' = ε
    · subst h
      simp [beyond]
    · simp [beyond, h]
  exact (follows_crossed hι he hε cs).2 ⟨by simp, (follows_congr
    (fun z hz => (update_of_ne (ne_of_mem_of_not_mem hz hm) ..).symm) (fun ε' _ => hE ε')
      fun ε' _ => hE ε').1 h⟩

/-- Values on a diagram, with the values `p` and `p'` at two ends after marks are put next to them
and `r` between the two marks that replace a mark. -/
theorem Follows.slid (h : Follows ι F E E e) (hι : Involutive ι)
    (he : e.HasSkeleton) {x y m m' : Mark}
    (hx : x ∈ e.marks) (hy : y ∉ e.marks) (hm : m ∉ e.marks) (hm' : m' ∉ e.marks)
      (hmm : m ≠ m') (hym : y ≠ m)
    (hym' : y ≠ m') {ε ε' : End} (hε : ε ∈ e.strandEnds) (hε' : ε' ∈ e.strandEnds) (hne : ε' ≠ ε)
    (p p' r : α) (cs : List Bool) :
    Follows ι
      (update (update (update (update F x fun i => if i = q then r else F x i) y
        fun i => if i = q then F x i else ι r) m fun i => if i = away e ε then E ε else ι p) m'
          fun i => if i = away e ε' then E ε' else ι p')
      (update (update E ε p) ε' p') (update (update E ε p) ε' p')
      (e.dress (fun z => if z = x then if q then [x, y] else [y, x] else [z])
        (fun δ => if δ = ε then [m] else if δ = ε' then [m'] else []) cs) := by
  have hxy := ne_of_mem_of_not_mem hx hy
  have hxm := ne_of_mem_of_not_mem hx hm
  have hxm' := ne_of_mem_of_not_mem hx hm'
  set F' := update (update (update (update F x fun i => if i = q then r else F x i) y
    fun i => if i = q then F x i else ι r) m fun i => if i = away e ε then E ε else ι p) m'
      fun i => if i = away e ε' then E ε' else ι p' with hF'
  have hE : ∀ δ, E δ = beyond e m ε F' (beyond e m' ε' F' (update (update E ε p) ε' p')) δ :=
    fun δ => by
    unfold beyond
    split_ifs with h1 h2
    · simp [hF', hmm, h1]
    · simp [hF', h2]
    · simp [h1, h2]
  refine (follows_slid hι he hx hε hε' hne cs).2 ⟨⟨?_, ?_, ?_⟩, (follows_congr (fun z hz => ?_)
    (fun δ _ => hE δ) fun δ _ => hE δ).1 h⟩
  · simp [hF', hmm, hne.symm]
  · simp [hF']
  · simp [hF', hym, hym', hxm, hxm', hxy]
  · have h1 := ne_of_mem_of_not_mem hz hm
    have h2 := ne_of_mem_of_not_mem hz hm'
    have h3 := ne_of_mem_of_not_mem hz hy
    funext i
    unfold merged
    split_ifs with h
    · simp [hF', hym, hym', h.1, h.2]
    · by_cases hzx : z = x
      · subst hzx
        have hi : i ≠ q := fun e => h ⟨rfl, e⟩
        simp [hF', h1, h2, h3, hi]
      · simp [hF', h1, h2, h3, hzx]

end Values

theorem flowRule_crossing_leg (up s i j : Bool) (k : ℕ) (F : Mark → Bool → ℚ) :
    flowRule.crossing s (F (Mark.over k)) (F (Mark.under k)) ↔
      F (pieceMark up k) i + F (pieceMark up k) (!i) + F (legMark up k) j +
        F (legMark up k) (!j) = 0 := by
  cases up
  · rw [flowRule_crossing_iff s j i]
    simp only [pieceMark, legMark, Bool.false_eq_true, if_false]
    constructor <;> intro h <;> linarith
  · exact flowRule_crossing_iff s i j _ _

theorem sideRule_crossing_leg (up s i j : Bool) (k : ℕ) (G : Mark → Bool → ℚ × ℚ) :
    sideRule.crossing s (G (Mark.over k)) (G (Mark.under k)) ↔ if ((i == s) == j) = up then
      Turns (G (legMark up k) j) (G (pieceMark up k) !i) (G (legMark up k) !j)
        (G (pieceMark up k) i) else
        Turns (G (legMark up k) j) (G (pieceMark up k) i) (G (legMark up k) !j)
          (G (pieceMark up k) !i) := by
  cases up
  · rw [sideRule_crossing_iff s j i]
    have h : (((i == s) == j) = false) ↔
      ¬ ((j == s) = i) := by cases i <;> cases s <;> cases j <;> decide
    simp only [h, pieceMark, legMark, Bool.false_eq_true, if_false, ite_not]
  · rw [sideRule_crossing_iff s i j]
    have h : (((i == s) == j) = true) ↔
      ((i == s) = j) := by cases i <;> cases s <;> cases j <;> decide
    simp only [h, pieceMark, legMark, if_true]
    split_ifs <;> simp only [Turns] <;> tauto

theorem flowRule_vertex_iff (l : Leg) (E : Leg → ℚ) :
    flowRule.vertex (E 0) (E 1) (E 2) ↔ E l + E (l + 1) + E (l + 2) = 0 := by
  fin_cases l
  · rfl
  · show _ ↔ E 1 + E 2 + E 0 = 0
    simp only [flowRule]
    constructor <;> intro h <;> linarith
  · show _ ↔ E 2 + E 0 + E 1 = 0
    simp only [flowRule]
    constructor <;> intro h <;> linarith

theorem sideRule_vertex_iff (l : Leg) (E : Leg → ℚ × ℚ) : sideRule.vertex (E 0) (E 1) (E 2) ↔
    (E (l + 1)).1 = (E l).2 ∧ (E (l + 2)).1 = (E (l + 1)).2 ∧ (E l).1 = (E (l + 2)).2 := by
  fin_cases l
  · rfl
  · show _ ↔ (E 2).1 = (E 1).2 ∧ (E 0).1 = (E 2).2 ∧ (E 1).1 = (E 0).2
    simp only [sideRule]
    tauto
  · show _ ↔ (E 0).1 = (E 2).2 ∧ (E 1).1 = (E 0).2 ∧ (E 2).1 = (E 1).2
    simp only [sideRule]
    tauto

section Planar

variable {q : Bool} {n : ℕ} {e : Diagram Bool} {cs cs' : List Bool}

/-- The diagrams on the two sides of the fourth move are both planar or both not. -/
theorem planar_iff_of_slid (hA : Around up v c n e) (l : Leg) (hlen : cs.length = n)
    (hlen' : cs'.length = n + 1) (hcs : ∀ k < n, k ≠ c → cs'.getD k true = cs.getD k true)
    (k₀ : (((!q) == cs.getD c true) == !away e (End.leg v l)) = up)
    (k₁ : ¬ (((!q) == cs'.getD c true) == !away e (End.leg v (l + 1))) = up)
    (k₂ : ¬ (((!q) == cs'.getD n true) == !away e (End.leg v (l + 2))) = up)
    (h₀ : IsPlain (e.dress (fun z => [z])
      (fun ε => if ε = End.leg v l then [legMark up c] else []) cs))
    (h₁ : IsPlain (e.dress (fun z => if z = pieceMark up c then
        if q then [pieceMark up c, pieceMark up n] else [pieceMark up n, pieceMark up c] else [z])
      (fun ε => if ε = End.leg v (l + 1) then [legMark up c] else
        if ε = End.leg v (l + 2) then [legMark up n] else []) cs')) :
    Planar (e.dress (fun z => [z]) (fun ε => if ε = End.leg v l then [legMark up c] else []) cs) ↔
      Planar (e.dress (fun z => if z = pieceMark up c then
        if q then [pieceMark up c, pieceMark up n] else [pieceMark up n, pieceMark up c] else [z])
      (fun ε => if ε = End.leg v (l + 1) then [legMark up c] else
        if ε = End.leg v (l + 2) then [legMark up n] else []) cs') := by
  have he : e.HasSkeleton := hA.ends_perm
  have hne : ∀ {i j : Leg}, i ≠ j → End.leg v i ≠ End.leg v j := fun h e => h ((leg_ne v _ _).1 e)
  have h01 : l ≠ l + 1 := by fin_cases l <;> decide
  have h02 : l ≠ l + 2 := by fin_cases l <;> decide
  have h12 : l + 2 ≠ l + 1 := by fin_cases l <;> decide
  have f₀ : ∀ {α : Type} {ι : α → α}, Involutive ι → ∀ F E, Follows ι F E E _ ↔
    _ := fun {α ι} hι F E =>
    follows_crossed (F := F) (E := E) hι he (m := legMark up c) (hA.leg_mem l) cs
  have f₁ : ∀ {α : Type} {ι : α → α}, Involutive ι → ∀ F E, Follows ι F E E _ ↔
    _ := fun {α ι} hι F E =>
    follows_slid (F := F) (E := E) (q := q) hι he (y := pieceMark up n) (m := legMark up c)
      (m' := legMark up n) hA.pieceMark_mem (hA.leg_mem (l + 1)) (hA.leg_mem (l + 2)) (hne h12) cs'
  set D₀ := e.dress (fun z => [z]) (fun ε => if ε = End.leg v l then [legMark up c] else []) cs
  set D₁ := e.dress (fun z => if z = pieceMark up c then
        if q then [pieceMark up c, pieceMark up n] else [pieceMark up n, pieceMark up c] else [z])
      (fun ε => if ε = End.leg v (l + 1) then [legMark up c] else
        if ε = End.leg v (l + 2) then [legMark up n] else []) cs'
  have hl₀ : D₀.chords.length = n := hlen
  have hl₁ : D₁.chords.length = n + 1 := hlen'
  have hcn : c ≠ n := hA.chord_lt.ne
  have hP : ∀ {i j : ℕ}, i ≠ j → pieceMark up i ≠ pieceMark up j := fun h e => h (pieceMark_inj.1 e)
  have hL : ∀ {i j : ℕ}, i ≠ j → legMark up i ≠ legMark up j := fun h e => h (legMark_inj.1 e)
  have hLP := legMark_ne_pieceMark up
  have both : ∀ {β : Type} {F G : Mark → Bool → β} {k : ℕ},
    F (pieceMark up k) = G (pieceMark up k) →
      F (legMark up k) = G (legMark up k) → F (Mark.over k) = G (Mark.over k) ∧
        F (Mark.under k) = G (Mark.under k) := fun {β F G k} h h' => by
    cases up
    · exact ⟨h', h⟩
    · exact ⟨h, h'⟩
  have hm : legMark up c ∉ e.marks := fun h => (hA.mark_lt h).2 rfl
  have hyn : pieceMark up n ∉ e.marks ∧ legMark up n ∉ e.marks := by
    have key : ∀ z ∈ e.marks, z ≠ Mark.over n ∧ z ≠ Mark.under n := fun z hz => by
      obtain ⟨⟨k, hk, rfl | rfl⟩, -⟩ := hA.mark_lt hz
      · exact ⟨fun h => hk.ne (over_inj h), over_ne k n⟩
      · exact ⟨(over_ne n k).symm, fun h => hk.ne (under_inj h)⟩
    cases up
    · exact ⟨fun h => (key _ h).2 rfl, fun h => (key _ h).1 rfl⟩
    · exact ⟨fun h => (key _ h).1 rfl, fun h => (key _ h).2 rfl⟩
  rw [planar_iff_exists_isLift h₀.valid h₀.caps h₀.wen h₀.ends,
    planar_iff_exists_isLift h₁.valid h₁.caps h₁.wen h₁.ends]
  constructor
  · intro H F' E' hF
    obtain ⟨⟨l1, l2, l3⟩, hfe⟩ := (f₁ neg_involutive F' E').1 hF.follows
    have c1 := (flowRule_crossing_leg up _ q (away e (End.leg v (l + 1))) c F').1
      (hF.crossing c (by have := hA.chord_lt; omega))
    have c2 := (flowRule_crossing_leg up _ q (away e (End.leg v (l + 2))) n F').1
      (hF.crossing n (by omega))
    have c3 := (flowRule_vertex_iff l fun k => E' (End.leg v k)).1 (hF.vertex v hA.vertex_lt)
    set Ee := beyond e (legMark up c) (End.leg v (l + 1)) F'
      (beyond e (legMark up n) (End.leg v (l + 2)) F' E') with hEe
    set Fe := merged (pieceMark up c) (pieceMark up n) q F' with hFe
    have E0 : Ee (End.leg v l) = E' (End.leg v l) := by
      simp [hEe, beyond, leg_ne, h01, h02]
    have E1 : Ee (End.leg v (l + 1)) = F' (legMark up c) (away e (End.leg v (l + 1))) := if_pos rfl
    have E2 : Ee (End.leg v (l + 2)) = F' (legMark up n) (away e (End.leg v (l + 2))) := by
      simp [hEe, beyond, leg_ne, h12]
    set e₀ : ℚ := -(F' (legMark up c) (away e (End.leg v (l + 1)))) -
      F' (legMark up n) (away e (End.leg v (l + 2))) with he₀
    have hfF := hfe.crossed neg_involutive he (m := legMark up c) hm
      (hA.leg_mem l) e₀ cs
    set F := update Fe (legMark up c) fun i =>
      if i = away e (End.leg v l) then Ee (End.leg v l) else -e₀
      with hFd
    set E := update Ee (End.leg v l) e₀ with hEd
    have hF0 : ∀ k, k ≠ c → k ≠ n → F (Mark.over k) = F' (Mark.over k) ∧
        F (Mark.under k) = F' (Mark.under k) :=
      fun k hk hk' => both (by
        funext i
        simp [hFd, hFe, merged, (hLP c k).symm, hP hk]) (by
        funext i
        simp [hFd, hFe, merged, hL hk, hLP])
    have hE0 : ∀ w ≠ v, ∀ j, E (End.leg w j) = E' (End.leg w j) := fun w hw j => by
      have : ∀ j', End.leg w j ≠ End.leg v j' := fun j' h =>
        hw (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1
      simp [hEd, hEe, beyond, this]
    have hO : Obeys flowRule F E D₀ := by
      refine ⟨hfF, fun k hk => ?_, fun w hw => ?_⟩
      · by_cases hkc : k = c
        · subst hkc
          rw [flowRule_crossing_leg up _ q (away e (End.leg v l))]
          have x1 : ∀ i, F (pieceMark up k) i = Fe (pieceMark up k) i := fun i => by
            rw [hFd, update_of_ne (hLP _ _).symm]
          have x2 : Fe (pieceMark up k) q = F' (pieceMark up n) q := if_pos ⟨rfl, rfl⟩
          have x3 : Fe (pieceMark up k) (!q) = F' (pieceMark up k) !q :=
            if_neg fun h => by simp at h
          rw [x1, x1, x2, x3, hFd, update_self, if_pos rfl, if_neg (by simp), E0]
          linarith
        · rw [(hF0 k hkc (by omega)).1, (hF0 k hkc (by omega)).2]
          exact hF.crossing k (by omega)
      · by_cases hwv : w = v
        · subst hwv
          rw [flowRule_vertex_iff l fun j => E (End.leg w j)]
          simp only [hEd, update_self, update_of_ne (hne h01.symm),
            update_of_ne (hne h02.symm), E1, E2, he₀]
          ring
        · rw [hE0 w hwv, hE0 w hwv, hE0 w hwv]
          exact hF.vertex w hw
    obtain ⟨G, K, hGL⟩ := H F E hO
    obtain ⟨g1, hGe⟩ := (f₀ Prod.swap_swap G K).1 hGL.follows
    set Ke := beyond e (legMark up c) (End.leg v l) G K with hKe
    have K0 : Ke (End.leg v l) = G (legMark up c) (away e (End.leg v l)) := if_pos rfl
    have K1 : Ke (End.leg v (l + 1)) = K (End.leg v (l + 1)) := if_neg (hne h01.symm)
    have K2 : Ke (End.leg v (l + 2)) = K (End.leg v (l + 2)) := if_neg (hne h02.symm)
    set p : ℚ × ℚ := ((Ke (End.leg v l)).2, (Ke (End.leg v l)).2 - E' (End.leg v (l + 1))) with hp
    set p' : ℚ × ℚ := (p.2, (Ke (End.leg v l)).1) with hp'
    set r : ℚ × ℚ := ((Ke (End.leg v (l + 1))).2, p.2) with hr
    have hG' := hGe.slid Prod.swap_swap he (q := q)
      hA.pieceMark_mem hyn.1 hm hyn.2 (hL hcn) (hLP c n).symm
      (hLP n n).symm (hA.leg_mem (l + 1)) (hA.leg_mem (l + 2)) (hne h12) p p' r cs'
    set G' := update (update (update (update G (pieceMark up c) _) (pieceMark up n) _)
      (legMark up c) _)
      (legMark up n) _ with hGd
    set K' := update (update Ke (End.leg v (l + 1)) p) (End.leg v (l + 2)) p' with hKd
    have gx : ∀ i, G' (pieceMark up c) i = if i = q then r else G (pieceMark up c) i := fun i => by
      simp [hGd, (hLP _ _).symm, hP hcn]
    have gy : ∀ i, G' (pieceMark up n) i = if i = q then G (pieceMark up c) i
        else r.swap := fun i => by
      simp [hGd, (hLP _ _).symm]
    have gm : ∀ i, G' (legMark up c) i = if i = away e (End.leg v (l + 1))
      then Ke (End.leg v (l + 1))
        else p.swap := fun i => by
      simp [hGd, hL hcn]
    have gn : ∀ i, G' (legMark up n) i = if i = away e (End.leg v (l + 2))
      then Ke (End.leg v (l + 2))
        else p'.swap := fun i => by
      simp [hGd]
    have hG0 : ∀ k, k ≠ c → k ≠ n → G' (Mark.over k) = G (Mark.over k) ∧
        G' (Mark.under k) = G (Mark.under k) :=
      fun k hk hk' => both (by simp [hGd, (hLP _ k).symm, hP hk, hP hk'])
        (by simp [hGd, hL hk, hL hk', hLP])
    have hK0 : ∀ w ≠ v, ∀ j, K' (End.leg w j) = K (End.leg w j) := fun w hw j => by
      have : ∀ j', End.leg w j ≠ End.leg v j' := fun j' h =>
        hw (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1
      simp [hKd, hKe, beyond, this]
    have d1 := (sideRule_crossing_leg up _ (!q) (!away e (End.leg v l)) c G).1
      (hGL.crossing c (hl₀ ▸ hA.chord_lt))
    rw [show sgn D₀ c = cs.getD c true from rfl, if_pos k₀] at d1
    simp only [Bool.not_not, Turns] at d1
    obtain ⟨d11, d12, d13, d14⟩ := d1
    obtain ⟨d21, d22, d23⟩ :=
      (sideRule_vertex_iff l fun j => K (End.leg v j)).1 (hGL.vertex v hA.vertex_lt)
    have g11 := congrArg Prod.fst g1
    have g12 := congrArg Prod.snd g1
    simp only [Prod.fst_swap, Prod.snd_swap] at g11 g12
    have mx : ∀ i, (G (pieceMark up c) i).1 - (G (pieceMark up c) i).2 = F (pieceMark up c) i ∧
        (G (legMark up c) i).1 - (G (legMark up c) i).2 = F (legMark up c) i := fun i => by
      have := hGL.mark c (hl₀ ▸ hA.chord_lt) i
      cases up
      · exact ⟨this.2, this.1⟩
      · exact this
    have lx : ∀ j, (K (End.leg v j)).1 - (K (End.leg v j)).2 = E (End.leg v j) :=
      hGL.leg v hA.vertex_lt
    have x1 : ∀ i, F (pieceMark up c) i = Fe (pieceMark up c) i := fun i => by
      rw [hFd, update_of_ne (hLP _ _).symm]
    have m1 : (G (pieceMark up c) q).1 - (G (pieceMark up c) q).2 = F' (pieceMark up n) q :=
      (mx q).1.trans ((x1 q).trans (if_pos ⟨rfl, rfl⟩))
    have m2 : (G (pieceMark up c) !q).1 - (G (pieceMark up c) !q).2 = F' (pieceMark up c) !q :=
      (mx !q).1.trans ((x1 !q).trans (if_neg fun h => by simp at h))
    have m3 : (G (legMark up c) (away e (End.leg v l))).1 -
      (G (legMark up c) (away e (End.leg v l))).2 =
        E' (End.leg v l) := by
      rw [(mx _).2, hFd, update_self, if_pos rfl, E0]
    have m4 : (K (End.leg v (l + 1))).1 - (K (End.leg v (l + 1))).2 =
        F' (legMark up c) (away e (End.leg v (l + 1))) := by
      rw [lx, hEd, update_of_ne (hne h01.symm), E1]
    have m5 : (K (End.leg v (l + 2))).1 - (K (End.leg v (l + 2))).2 =
        F' (legMark up n) (away e (End.leg v (l + 2))) := by
      rw [lx, hEd, update_of_ne (hne h02.symm), E2]
    refine ⟨G', K', ⟨⟨hG', fun k hk => ?_, fun w hw => ?_⟩, fun k hk => ?_,
      fun w hw j => ?_, fun i hi => ?_, fun h2 => ?_⟩⟩
    · by_cases hkc : k = c
      · subst hkc
        rw [sideRule_crossing_leg up _ (!q) (!away e (End.leg v (l + 1))),
          show sgn D₁ k = cs'.getD k true from rfl, if_neg k₁, gx, gx, gm, gm]
        simp only [Turns, Bool.not_not, if_true, Bool.not_eq_self, if_false, hr, hp,
          K0, K1, Prod.fst_swap, Prod.snd_swap]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> first | exact trivial | linarith
      · by_cases hkn : k = n
        · subst hkn
          rw [sideRule_crossing_leg up _ (!q) (!away e (End.leg v (l + 2))),
            show sgn D₁ k = cs'.getD k true from rfl, if_neg k₂, gy, gy, gn, gn]
          simp only [Turns, Bool.not_not, if_true, Bool.not_eq_self, if_false, hr,
            hp, hp', K0, K1, K2, Prod.fst_swap, Prod.snd_swap]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> first | exact trivial | linarith
        · rw [(hG0 k hkc hkn).1, (hG0 k hkc hkn).2,
            show sgn D₁ k = sgn D₀ k from hcs k (by omega) hkc]
          exact hGL.crossing k (by omega)
    · by_cases hwv : w = v
      · subst hwv
        rw [sideRule_vertex_iff l fun j => K' (End.leg w j)]
        simp only [hKd, update_self, update_of_ne (hne h12.symm), update_of_ne (hne h01),
          update_of_ne (hne h02), hp, hp']
        exact ⟨trivial, trivial, trivial⟩
      · rw [hK0 w hwv, hK0 w hwv, hK0 w hwv]
        exact hGL.vertex w hw
    · by_cases hk' : k ≠ c ∧ k ≠ n
      · rw [(hG0 k hk'.1 hk'.2).1, (hG0 k hk'.1 hk'.2).2, ← (hF0 k hk'.1 hk'.2).1,
          ← (hF0 k hk'.1 hk'.2).2]
        exact hGL.mark k (by omega)
      suffices H : ∀ i, (G' (pieceMark up k) i).1 - (G' (pieceMark up k) i).2 =
        F' (pieceMark up k) i ∧
          (G' (legMark up k) i).1 - (G' (legMark up k) i).2 = F' (legMark up k) i by
        intro i
        cases up
        · exact ⟨(H i).2, (H i).1⟩
        · exact H i
      by_cases hkc : k = c
      · subst hkc
        refine forall_and.2 ⟨(Bool.forall_bool' q).2 ⟨?_, ?_⟩,
          (Bool.forall_bool' (away e (End.leg v (l + 1)))).2 ⟨?_, ?_⟩⟩
        · rw [gx, if_pos rfl]
          simp only [hr, hp, K0, K1]
          linarith
        · rw [gx, if_neg (by simp), m2]
        · rw [gm, if_pos rfl, K1, m4]
        · rw [gm, if_neg (by simp), l1]
          simp [hp]
      · obtain rfl : k = n := by
          by_contra hkn
          exact hk' ⟨hkc, hkn⟩
        refine forall_and.2 ⟨(Bool.forall_bool' q).2 ⟨?_, ?_⟩,
          (Bool.forall_bool' (away e (End.leg v (l + 2)))).2 ⟨?_, ?_⟩⟩
        · rw [gy, if_pos rfl, m1]
        · rw [gy, if_neg (by simp)]
          simp only [hr, hp, K0, K1, Prod.fst_swap, Prod.snd_swap]
          linarith
        · rw [gn, if_pos rfl, K2, m5]
        · rw [gn, if_neg (by simp), l2]
          simp only [hp, hp', K0, Prod.fst_swap, Prod.snd_swap]
          linarith
    · by_cases hwv : w = v
      · subst hwv
        have hj : ∀ l j : Leg, j = l ∨ j = l + 1 ∨ j = l + 2 := by decide
        rcases hj l j with rfl | rfl | rfl
        · rw [hKd, update_of_ne (hne h02), update_of_ne (hne h01), K0, m3]
        · rw [hKd, update_of_ne (hne h12.symm), update_self]
          simp [hp]
        · rw [hKd, update_self]
          simp only [hp, hp', K0]
          linarith
      · rw [hK0 w hwv, ← hE0 w hwv]
        exact hGL.leg w hw j
    · exact hGL.tangle i hi
    · exact hGL.ends h2
  · intro H F E hF
    obtain ⟨l1, hfe⟩ := (f₀ neg_involutive F E).1 hF.follows
    have c1 := (flowRule_crossing_leg up _ q (away e (End.leg v l)) c F).1
      (hF.crossing c (hl₀ ▸ hA.chord_lt))
    have c3 := (flowRule_vertex_iff l fun k => E (End.leg v k)).1 (hF.vertex v hA.vertex_lt)
    set Ee := beyond e (legMark up c) (End.leg v l) F E with hEe
    have E0 : Ee (End.leg v l) = F (legMark up c) (away e (End.leg v l)) := if_pos rfl
    have E1 : Ee (End.leg v (l + 1)) = E (End.leg v (l + 1)) := if_neg (hne h01.symm)
    have E2 : Ee (End.leg v (l + 2)) = E (End.leg v (l + 2)) := if_neg (hne h02.symm)
    set t : ℚ := F (pieceMark up c) (!q) + E (End.leg v (l + 1)) with ht
    set t' : ℚ := F (pieceMark up c) q + E (End.leg v (l + 2)) with ht'
    have hfF := hfe.slid neg_involutive he (q := q)
      hA.pieceMark_mem hyn.1 hm hyn.2 (hL hcn) (hLP c n).symm
      (hLP n n).symm (hA.leg_mem (l + 1)) (hA.leg_mem (l + 2)) (hne h12) t t' 0 cs'
    set F' := update (update (update (update F (pieceMark up c) _) (pieceMark up n) _)
      (legMark up c) _)
      (legMark up n) _ with hFd
    set E' := update (update Ee (End.leg v (l + 1)) t) (End.leg v (l + 2)) t' with hEd
    have fx : ∀ i, F' (pieceMark up c) i = if i = q then 0 else F (pieceMark up c) i := fun i => by
      simp [hFd, (hLP _ _).symm, hP hcn]
    have fy : ∀ i, F' (pieceMark up n) i = if i = q then F (pieceMark up c) i else 0 := fun i => by
      simp [hFd, (hLP _ _).symm]
    have fm : ∀ i, F' (legMark up c) i = if i = away e (End.leg v (l + 1))
      then Ee (End.leg v (l + 1))
        else -t := fun i => by
      simp [hFd, hL hcn]
    have fn : ∀ i, F' (legMark up n) i = if i = away e (End.leg v (l + 2))
      then Ee (End.leg v (l + 2))
        else -t' := fun i => by
      simp [hFd]
    have hF0 : ∀ k, k ≠ c → k ≠ n → F' (Mark.over k) = F (Mark.over k) ∧
        F' (Mark.under k) = F (Mark.under k) :=
      fun k hk hk' => both (by simp [hFd, (hLP _ k).symm, hP hk, hP hk'])
        (by simp [hFd, hL hk, hL hk', hLP])
    have hE0 : ∀ w ≠ v, ∀ j, E' (End.leg w j) = E (End.leg w j) := fun w hw j => by
      have : ∀ j', End.leg w j ≠ End.leg v j' := fun j' h =>
        hw (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1
      simp [hEd, hEe, beyond, this]
    have hO : Obeys flowRule F' E' D₁ := by
      refine ⟨hfF, fun k hk => ?_, fun w hw => ?_⟩
      · by_cases hkc : k = c
        · subst hkc
          rw [flowRule_crossing_leg up _ q (away e (End.leg v (l + 1))), fx, fx, fm, fm,
            if_pos rfl, if_neg (by simp), if_pos rfl, if_neg (by simp), E1, ht]
          ring
        · by_cases hkn : k = n
          · subst hkn
            rw [flowRule_crossing_leg up _ q (away e (End.leg v (l + 2))), fy,
              fy, fn, fn, if_pos rfl, if_neg (by simp), if_pos rfl, if_neg (by simp), E2, ht']
            ring
          · rw [(hF0 k hkc hkn).1, (hF0 k hkc hkn).2]
            exact hF.crossing k (by omega)
      · by_cases hwv : w = v
        · subst hwv
          rw [flowRule_vertex_iff l fun j => E' (End.leg w j)]
          simp only [hEd, update_self, update_of_ne (hne h01), update_of_ne (hne h02),
            update_of_ne (hne h12.symm), E0, ht, ht']
          linarith
        · rw [hE0 w hwv, hE0 w hwv, hE0 w hwv]
          exact hF.vertex w hw
    obtain ⟨G', K', hGL⟩ := H F' E' hO
    obtain ⟨⟨g1, g2, g3⟩, hGe⟩ := (f₁ Prod.swap_swap G' K').1 hGL.follows
    set Ke := beyond e (legMark up c) (End.leg v (l + 1)) G'
      (beyond e (legMark up n) (End.leg v (l + 2)) G' K') with hKe
    set Ge := merged (pieceMark up c) (pieceMark up n) q G' with hGe'
    have K0 : Ke (End.leg v l) = K' (End.leg v l) := by
      simp [hKe, beyond, leg_ne, h01, h02]
    have K1 : Ke (End.leg v (l + 1)) = G' (legMark up c) (away e (End.leg v (l + 1))) := if_pos rfl
    have K2 : Ke (End.leg v (l + 2)) = G' (legMark up n) (away e (End.leg v (l + 2))) := by
      simp [hKe, beyond, leg_ne, h12]
    set p : ℚ × ℚ := ((Ke (End.leg v (l + 2))).2, (Ke (End.leg v (l + 1))).1) with hp
    have hG' := hGe.crossed Prod.swap_swap he (m := legMark up c) hm (hA.leg_mem l) p cs
    set G := update Ge (legMark up c) fun i =>
      if i = away e (End.leg v l) then Ke (End.leg v l) else p.swap
      with hGd
    set K := update Ke (End.leg v l) p with hKd
    have gx : ∀ i, G (pieceMark up c) i = if i = q then G' (pieceMark up n) q
        else G' (pieceMark up c) i :=
      fun i => by
        rw [hGd, update_of_ne (hLP _ _).symm, hGe', merged]
        by_cases hi : i = q
        · rw [if_pos ⟨rfl, hi⟩, if_pos hi, hi]
        · rw [if_neg fun h => hi h.2, if_neg hi]
    have gm : ∀ i, G (legMark up c) i = if i = away e (End.leg v l)
        then Ke (End.leg v l) else p.swap :=
      fun i => by rw [hGd, update_self]
    have hG0 : ∀ k, k ≠ c → G (Mark.over k) = G' (Mark.over k) ∧
        G (Mark.under k) = G' (Mark.under k) :=
      fun k hk => both (by
        funext i
        simp [hGd, hGe', merged, (hLP c k).symm, hP hk]) (by
        funext i
        simp [hGd, hGe', merged, hL hk, hLP])
    have hK0 : ∀ w ≠ v, ∀ j, K (End.leg w j) = K' (End.leg w j) := fun w hw j => by
      have : ∀ j', End.leg w j ≠ End.leg v j' := fun j' h =>
        hw (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1
      simp [hKd, hKe, beyond, this]
    have d1 := (sideRule_crossing_leg up _ (!q) (!away e (End.leg v (l + 1))) c G').1
      (hGL.crossing c (by have := hA.chord_lt; omega))
    have d3 := (sideRule_crossing_leg up _ (!q) (!away e (End.leg v (l + 2))) n G').1
      (hGL.crossing n (by omega))
    rw [show sgn D₁ c = cs'.getD c true from rfl, if_neg k₁] at d1
    rw [show sgn D₁ n = cs'.getD n true from rfl, if_neg k₂] at d3
    simp only [Bool.not_not, Turns] at d1 d3
    obtain ⟨d11, d12, d13, d14⟩ := d1
    obtain ⟨d31, d32, d33, d34⟩ := d3
    obtain ⟨d21, d22, d23⟩ :=
      (sideRule_vertex_iff l fun j => K' (End.leg v j)).1 (hGL.vertex v hA.vertex_lt)
    have g11 := congrArg Prod.fst g1
    have g12 := congrArg Prod.snd g1
    have g21 := congrArg Prod.fst g2
    have g22 := congrArg Prod.snd g2
    have g31 := congrArg Prod.fst g3
    have g32 := congrArg Prod.snd g3
    simp only [Prod.fst_swap, Prod.snd_swap] at g11 g12 g21 g22 g31 g32
    have mx : ∀ k < n + 1, ∀ i, (G' (pieceMark up k) i).1 - (G' (pieceMark up k) i).2 =
      F' (pieceMark up k) i ∧
        (G' (legMark up k) i).1 - (G' (legMark up k) i).2 = F' (legMark up k) i := fun k hk i => by
      have := hGL.mark k (hl₁ ▸ hk) i
      cases up
      · exact ⟨this.2, this.1⟩
      · exact this
    have hcl : c < n + 1 := by have := hA.chord_lt; omega
    have m1 := (mx n (by omega) q).1.trans ((fy q).trans (if_pos rfl))
    have m2 := (mx c hcl !q).1.trans ((fx !q).trans (if_neg (by simp)))
    have m3 := (hGL.leg v hA.vertex_lt l).trans
      ((by rw [hEd, update_of_ne (hne h02), update_of_ne (hne h01)] :
      E' (End.leg v l) = Ee (End.leg v l)).trans E0)
    have m4 := (mx c hcl (away e (End.leg v (l + 1)))).2.trans
      (((fm _).trans (if_pos rfl)).trans E1)
    have m5 := (mx n (by omega) (away e (End.leg v (l + 2)))).2.trans
      (((fn _).trans (if_pos rfl)).trans E2)
    refine ⟨G, K, ⟨⟨hG', fun k hk => ?_, fun w hw => ?_⟩, fun k hk => ?_,
      fun w hw j => ?_, fun i hi => ?_, fun h2 => ?_⟩⟩
    · by_cases hkc : k = c
      · subst hkc
        rw [sideRule_crossing_leg up _ (!q) (!away e (End.leg v l)),
          show sgn D₀ k = cs.getD k true from rfl, if_pos k₀, gx, gx, gm, gm]
        simp only [Turns, Bool.not_not, if_true, Bool.not_eq_self, if_false, hp, K0,
          K1, K2, Prod.fst_swap, Prod.snd_swap]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> first | exact trivial | linarith
      · rw [(hG0 k hkc).1, (hG0 k hkc).2, show sgn D₀ k = sgn D₁ k from (hcs k (by omega) hkc).symm]
        exact hGL.crossing k (by omega)
    · by_cases hwv : w = v
      · subst hwv
        rw [sideRule_vertex_iff l fun j => K (End.leg w j)]
        simp only [hKd, update_self, update_of_ne (hne h01.symm),
          update_of_ne (hne h02.symm), hp, K1, K2]
        refine ⟨?_, ?_, ?_⟩ <;> first | exact trivial | linarith
      · rw [hK0 w hwv, hK0 w hwv, hK0 w hwv]
        exact hGL.vertex w hw
    · by_cases hkc : k = c
      · subst hkc
        suffices H : ∀ i, (G (pieceMark up k) i).1 - (G (pieceMark up k) i).2 =
          F (pieceMark up k) i ∧
            (G (legMark up k) i).1 - (G (legMark up k) i).2 = F (legMark up k) i by
          intro i
          cases up
          · exact ⟨(H i).2, (H i).1⟩
          · exact H i
        refine forall_and.2 ⟨(Bool.forall_bool' q).2 ⟨?_, ?_⟩,
          (Bool.forall_bool' (away e (End.leg v l))).2 ⟨?_, ?_⟩⟩
        · rw [gx, if_pos rfl, m1]
        · rw [gx, if_neg (by simp), m2]
        · rw [gm, if_pos rfl, K0, m3]
        · rw [gm, if_neg (by simp), l1]
          simp only [hp, K1, K2, Prod.fst_swap, Prod.snd_swap]
          linarith
      · rw [(hG0 k hkc).1, (hG0 k hkc).2, ← (hF0 k hkc (by omega)).1, ← (hF0 k hkc (by omega)).2]
        exact hGL.mark k (by omega)
    · by_cases hwv : w = v
      · subst hwv
        have hj : ∀ l j : Leg, j = l ∨ j = l + 1 ∨ j = l + 2 := by decide
        rcases hj l j with rfl | rfl | rfl
        · rw [hKd, update_self]
          simp only [hp, K1, K2]
          linarith
        · rw [hKd, update_of_ne (hne h01.symm), K1, m4]
        · rw [hKd, update_of_ne (hne h02.symm), K2, m5]
      · rw [hK0 w hwv, ← hE0 w hwv]
        exact hGL.leg w hw j
    · exact hGL.tangle i hi
    · exact hGL.ends h2

end Planar

/-- The fourth move gives a diagram of a long trivalent graph, planar or not. -/
theorem IsPlain.slide (h : IsPlain d) (hv : v < d.vertices.length) (hc : c < d.chords.length)
    (hn : NextTo (legMark up c) (End.leg v l) d) : IsPlain (slide up v l c d) := by
  obtain ⟨hA, -, hd'⟩ := h.eq_dress_slide hv hc hn
  have key : (SKTG.slide up v l c d).Valid := by
    rw [hd']
    generalize ((sgn d c == away d (End.leg v l)) == up) = q
    generalize (if away d (End.leg v l) != away d (End.leg v (l + 1))
      then sgn d c else !sgn d c) = s₁
    generalize (if away d (End.leg v l) != away d (End.leg v (l + 2))
      then sgn d c else !sgn d c) = s₂
    have hcs : allMarks (d.chords.set c s₁ ++ [s₂]).length =
        allMarks d.chords.length ++ [Mark.over d.chords.length, Mark.under d.chords.length] := by
      rw [List.length_append, List.length_set]
      exact allMarks_succ _
    have hnew : [legMark up d.chords.length, pieceMark up d.chords.length].Perm
        [Mark.over d.chords.length, Mark.under d.chords.length] := by
      cases up
      · exact List.Perm.refl _
      · exact List.Perm.swap ..
    have hpair : (pair up q c d.chords.length).Perm
        [pieceMark up c, pieceMark up d.chords.length] := by
      cases q
      · exact List.Perm.swap ..
      · exact List.Perm.refl _
    have h1 := hA.valid_at3 (L := pair up q c d.chords.length)
      (a := if l = 0 then [] else if l = 1 then [legMark up d.chords.length] else [legMark up c])
      (b := if l = 0 then [legMark up c] else if l = 1 then [] else [legMark up d.chords.length])
      (b' := if l = 0 then [legMark up d.chords.length] else if l = 1 then [legMark up c] else [])
      (new := [Mark.over d.chords.length, Mark.under d.chords.length]) (by
        refine List.Perm.trans ?_ ((hnew.cons (pieceMark up c)).cons (legMark up c))
        simp only [List.append_assoc]
        refine (hpair.append_right _).trans (List.perm_iff_count.2 fun z => ?_)
        fin_cases l <;> simp [List.count_cons] <;> omega) hcs
    refine (congrArg Valid (dress_congr _ (fun z _ => rfl) fun ε => ?_)).mpr h1
    have hl := fun i j => leg_ne v i j
    by_cases e0 : ε = End.leg v 0
    · subst e0; fin_cases l <;> simp [hl]
    · by_cases e1 : ε = End.leg v 1
      · subst e1; fin_cases l <;> simp [hl]
      · by_cases e2 : ε = End.leg v 2
        · subst e2; fin_cases l <;> simp [hl]
        · fin_cases l <;> simp [e0, e1, e2]
  refine ⟨key, h.caps, fun hw => ?_, h.ends⟩
  have hP : ∀ k, Mark.wen ≠ pieceMark up k ∧ Mark.wen ≠ legMark up k := fun k => by
    cases up <;> exact ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
  rw [hd'] at hw
  rcases List.mem_append.1 ((marks_dress_perm _ _ _ _).mem_iff.1 hw) with hw | hw
  · obtain ⟨z, hz, hw⟩ := List.mem_flatMap.1 hw
    split_ifs at hw with h1
    · unfold pair at hw
      split_ifs at hw <;> simp [hP] at hw
    · obtain ⟨⟨k, -, hk | hk⟩, -⟩ := hA.mark_lt hz <;>
        exact Sum.inr_ne_inl ((List.mem_singleton.1 hw).trans hk)
  · obtain ⟨ε, -, hw⟩ := List.mem_flatMap.1 hw
    split_ifs at hw <;> simp [hP] at hw

/-- **The fourth move keeps the planar diagrams, in both directions.** -/
theorem IsPlain.isDiagram_slide_iff (h : IsPlain d) (hv : v < d.vertices.length)
    (hc : c < d.chords.length) (hn : NextTo (legMark up c) (End.leg v l) d) :
    IsDiagram (SKTG.slide up v l c d) ↔ IsDiagram d := by
  have hs := h.slide hv hc hn
  obtain ⟨hA, hd, hd'⟩ := h.eq_dress_slide hv hc hn
  suffices hp : Planar d ↔ Planar (SKTG.slide up v l c d) from
    ⟨fun h' => h.isDiagram (hp.2 h'.2.2.2.2), fun h' => hs.isDiagram (hp.1 h'.2.2.2.2)⟩
  have ha : ∀ ε, away (dropLegMark up c d) ε = away d ε := fun ε => by
    conv_rhs => rw [hd, away_dress]
  have hbool : ∀ s a b up : Bool, (((!((s == a) == up)) == s) == !a) = up ∧
      ¬ (((!((s == a) == up)) == if a != b then s else !s) == !b) = up := by decide
  have e1 : ∀ (s s' : Bool) (k : ℕ), k < d.chords.length → k ≠ c →
      (d.chords.set c s ++ [s']).getD k true = d.chords.getD k true := fun s s' k hk hkc => by
    rw [List.getD_append _ _ _ _ (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD, hkc.symm]
  have e2 : ∀ s s' : Bool, (d.chords.set c s ++ [s']).getD c true = s := fun s s' => by
    rw [List.getD_append _ _ _ _ (by simpa using hc)]
    simp [List.getD_eq_getElem?_getD, hc]
  have e3 : ∀ s s' : Bool, (d.chords.set c s ++ [s']).getD d.chords.length true = s' :=
    fun s s' => by
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  have key := planar_iff_of_slid (q := (sgn d c == away d (End.leg v l)) == up) hA l rfl
    (by rw [List.length_append, List.length_set]; rfl) (e1 _ _)
      (by rw [ha]; exact (hbool _ _ true up).1)
    (by rw [e2, ha]; exact (hbool _ _ _ up).2)
      (by rw [e3, ha]; exact (hbool _ _ _ up).2) (hd ▸ h) (hd' ▸ hs)
  exact (congrArg Planar hd).to_iff.trans (key.trans (congrArg Planar hd').to_iff.symm)

end WFoamB.SKTG
