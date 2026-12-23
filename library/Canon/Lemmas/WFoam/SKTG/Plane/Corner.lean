import Canon.Lemmas.WFoam.SKTG.Plane.Plain
import Canon.Lemmas.WFoam.SKTG.Plane.Rules
import Canon.Lemmas.WFoam.ToFoamMove

/-!
# Two more crossings in a face of a planar diagram

A piece of a planar diagram runs from one crossing to another. The two pieces next to it on one side
may cross each other twice more: the diagram stays planar.

## Main definitions

* `WFoamB.SKTG.addPair`: two more crossings between two pieces.

## Main results

* `WFoamB.SKTG.follows_bindMarks`: values on a diagram in which every mark becomes a word.
* `WFoamB.SKTG.isDiagram_addPair`: the diagram with two more crossings is planar.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {α : Type*} {σ : Type} {ι : α → α} {F G : Mark → Bool → α} {u v : α}

/-- Values run along a word in which every mark becomes a word. -/
theorem runs_flatMap_iff (hι : Involutive ι) {f : Mark → List Mark} {P : Mark → Prop}
    {w : List Mark}
    (h : ∀ x ∈ w, ∀ u v, Runs ι F u (f x) v ↔ P x ∧ Runs ι G u [x] v) :
    Runs ι F u (w.flatMap f) v ↔ (∀ x ∈ w, P x) ∧ Runs ι G u w v := by
  induction w generalizing u with
  | nil => simp [Runs]
  | cons x t ih =>
    have ht := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.flatMap_cons, runs_append hι, h x List.mem_cons_self, ih ht,
      List.forall_mem_cons, Runs]
    constructor
    · rintro ⟨m, ⟨hx, h1, rfl⟩, hP, h2⟩
      rw [hι] at h2
      exact ⟨⟨hx, hP⟩, h1, h2⟩
    · rintro ⟨⟨hx, hP⟩, h1, h2⟩
      exact ⟨_, ⟨hx, h1, rfl⟩, hP, by rwa [hι]⟩

/-- Values follow a diagram in which every mark becomes a word exactly when they fit together
inside these words and the outer ones follow the diagram before. -/
theorem follows_bindMarks (hι : Involutive ι) {f : Mark → List Mark} {P : Mark → Prop}
    {E₀ E₁ : End → α} {d : Diagram σ}
    (h : ∀ x ∈ d.marks, ∀ u v, Runs ι F u (f x) v ↔ P x ∧ Runs ι G u [x] v) :
    Follows ι F E₀ E₁ (d.bindMarks f) ↔ (∀ x ∈ d.marks, P x) ∧ Follows ι G E₀ E₁ d := by
  have hs : ∀ s ∈ d.strands, ∀ x ∈ s.2.1, x ∈ d.marks := fun s hs x hx =>
    mem_marks.2 (Or.inl ⟨s, hs, hx⟩)
  have hl : ∀ w ∈ d.loops, ∀ x ∈ w, x ∈ d.marks := fun w hw x hx => mem_marks.2 (Or.inr ⟨w, hw, hx⟩)
  have e1 : (∀ s ∈ (d.bindMarks f).strands, Runs ι F (E₀ s.1) s.2.1 (E₁ s.2.2)) ↔
      ∀ s ∈ d.strands, (∀ x ∈ s.2.1, P x) ∧ Runs ι G (E₀ s.1) s.2.1 (E₁ s.2.2) := by
    simp only [bindMarks, setLoops, setStrands, strands_mk, List.forall_mem_map]
    exact forall₂_congr fun s hs' => runs_flatMap_iff hι fun x hx => h x (hs s hs' x hx)
  have e2 : (∀ w ∈ (d.bindMarks f).loops, ∃ u, Runs ι F u w (ι u)) ↔
      ∀ w ∈ d.loops, (∀ x ∈ w, P x) ∧ ∃ u, Runs ι G u w (ι u) := by
    simp only [bindMarks, setLoops, setStrands, loops_mk, List.forall_mem_map]
    refine forall₂_congr fun w hw => ?_
    rw [← exists_and_left]
    exact exists_congr fun u => runs_flatMap_iff hι fun x hx => h x (hl w hw x hx)
  rw [Follows, e1, e2, Follows]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun s hs' => (h1 s hs').2, fun w hw => (h2 w hw).2⟩
    rcases mem_marks.1 hx with ⟨s, hs', hx⟩ | ⟨w, hw, hx⟩
    exacts [(h1 s hs').1 x hx, (h2 w hw).1 x hx]
  · rintro ⟨hP, h1, h2⟩
    exact ⟨fun s hs' => ⟨fun x hx => hP x (hs s hs' x hx), h1 s hs'⟩,
      fun w hw => ⟨fun x hx => hP x (hl w hw x hx), h2 w hw⟩⟩

/-- The word of the mark `x` with two more marks on the side `i` of it, `a` next to `x`. -/
def beside (i : Bool) (x a b : Mark) : List Mark :=
  if i then [x, a, b] else [b, a, x]

theorem runs_beside (hι : Involutive ι) {i : Bool} {x a b : Mark} :
    Runs ι F u (beside i x a b) v ↔ (F a (!i) = ι (F x i) ∧ F b (!i) = ι (F a i)) ∧
      Runs ι (fun _ k => if k = i then F b i else F x k) u [x] v := by
  have h : ∀ a b, a = ι b ↔ b = ι a := fun a b =>
    ⟨fun e => by rw [e, hι], fun e => by rw [e, hι]⟩
  cases i
  · simp only [beside, Bool.false_eq_true, if_false, Runs, Bool.not_false, Bool.true_eq_false]
    rw [h (F a true), h (F b true)]
    simp only [if_true]
    tauto
  · simp only [beside, if_true, Runs, Bool.not_true, Bool.false_eq_true, if_false]
    tauto

/-- The values `F` with the value `p` on the side `j` of the mark `y` and `r` on the side `k` of the
mark `z`. -/
def setSides (y z : Mark) (j k : Bool) (p r : α) (F : Mark → Bool → α) : Mark → Bool → α :=
  fun x i => if x = y ∧ i = j then p else if x = z ∧ i = k then r else F x i

/-- A piece runs from the side `i` of the mark `x` to the mark `y`. -/
def JoinedBy (i : Bool) (x y : Mark) (d : Diagram σ) : Prop :=
  if i then Before x y d else Before y x d

theorem Runs.relink (hι : Involutive ι) {x y : Mark} {w : List Mark} (hn : w.Nodup)
    (hxy : [x, y] <:+: w) (p : α) (h : Runs ι F u w v) :
    Runs ι (setSides x y true false p (ι p) F) u w v := by
  obtain ⟨s, t, rfl⟩ := hxy
  have hne : x ≠ y := by
    have := hn.sublist ((List.sublist_append_right s _).trans (List.sublist_append_left _ t))
    simpa using this
  have hs : ∀ z ∈ s, z ≠ x ∧ z ≠ y := fun z hz => by
    rw [List.append_assoc, List.nodup_append] at hn
    exact ⟨hn.2.2 z hz x (by simp), hn.2.2 z hz y (by simp)⟩
  have ht : ∀ z ∈ t, z ≠ x ∧ z ≠ y := fun z hz => by
    rw [List.nodup_append] at hn
    exact ⟨(hn.2.2 x (by simp) z hz).symm, (hn.2.2 y (by simp) z hz).symm⟩
  have hF : ∀ z, z ≠ x ∧ z ≠ y → setSides x y true false p (ι p) F z = F z := fun z hz => by
    funext i
    simp [setSides, hz.1, hz.2]
  simp only [runs_append hι] at h ⊢
  obtain ⟨m, ⟨m', h1, h2⟩, h3⟩ := h
  refine ⟨m, ⟨m', (runs_congr fun z hz => hF z (hs z hz)).2 h1, ?_⟩,
    (runs_congr fun z hz => hF z (ht z hz)).2 h3⟩
  simp only [Runs] at h2 ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa [setSides, hne] using h2.1
  · simp [setSides, hne.symm]
  · simpa [setSides, hne.symm] using h2.2.2

/-- Values that follow a diagram may be changed together at the two ends of a piece. -/
theorem Follows.relink (hι : Involutive ι) {E₀ E₁ : End → α} {d : Diagram σ} (hn : d.marks.Nodup)
    {i : Bool} {x y : Mark} (hxy : JoinedBy i x y d) (p : α) (h : Follows ι F E₀ E₁ d) :
    Follows ι (setSides x y i (!i) p (ι p) F) E₀ E₁ d := by
  have key : ∀ {x y : Mark}, Before x y d → ∀ p : α,
      Follows ι (setSides x y true false p (ι p) F) E₀ E₁ d := by
    rintro x y ⟨w, hw, hi⟩ p
    obtain ⟨hnw, hdis⟩ := List.nodup_flatten.1 hn
    have hwx : x ∈ w ∧ y ∈ w := ⟨hi.subset (by simp), hi.subset (by simp)⟩
    have key : ∀ w' ∈ d.words, ∀ {u v}, Runs ι F u w' v →
        Runs ι (setSides x y true false p (ι p) F) u w' v := by
      intro w' hw' u v h
      by_cases e : w' = w
      · subst e
        exact h.relink hι (hnw _ hw') hi p
      · have : Std.Symm (List.Disjoint (α := Mark)) := ⟨fun _ _ h => h.symm⟩
        have hd : List.Disjoint w' w := hdis.forall hw' hw e
        refine (runs_congr fun z hz => ?_).1 h
        have h1 : z ≠ x := fun e => hd hz (e ▸ hwx.1)
        have h2 : z ≠ y := fun e => hd hz (e ▸ hwx.2)
        funext i
        simp [setSides, h1, h2]
    exact ⟨fun s hs => key _ (List.mem_append_left _ (List.mem_map_of_mem hs)) (h.1 s hs),
      fun w hw => (h.2 w hw).imp fun u hu => key w (List.mem_append_right _ hw) hu⟩
  cases i
  · have e : setSides x y false true p (ι p) F = setSides y x true false (ι p) (ι (ι p)) F := by
      funext z i
      cases i <;> simp [setSides, hι p]
    exact e ▸ key hxy (ι p)
  · exact key hxy p

theorem Follows.eq_of_joinedBy {E₀ E₁ : End → α} {d : Diagram σ} (hι : Involutive ι)
    (h : Follows ι F E₀ E₁ d) {i : Bool} {x y : Mark} (hxy : JoinedBy i x y d) :
    F y (!i) = ι (F x i) := by
  have key : ∀ {w u v} {x y : Mark}, [x, y] <:+: w → Runs ι F u w v → F y false = ι (F x true) := by
    rintro _ u v x y ⟨s, t, rfl⟩ h
    simp only [runs_append hι, Runs] at h
    obtain ⟨m, ⟨m', h1, h2, h3, h4⟩, h5⟩ := h
    exact h3
  have key' : ∀ {x y : Mark}, Before x y d → F y false = ι (F x true) := by
    rintro x y ⟨w, hw, hi⟩
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
      exact key hi (h.1 s hs)
    · obtain ⟨u, hu⟩ := h.2 w hw
      exact key hi hu
  cases i
  · exact ((congrArg ι (key' hxy)).trans (hι _)).symm
  · exact key' hxy

/-- The diagram `d` with two more crossings of opposite signs between the piece on the side `j` of
the mark `y` and the piece on the side `k` of the mark `z`, next to these marks: the first piece
passes over the second for `up` true and under it otherwise. -/
def addPair (y z : Mark) (j k up : Bool) (d : Diagram Bool) : Diagram Bool :=
  let n := d.chords.length
  (d.bindMarks fun x => if x = y then beside j x (pieceMark up n) (pieceMark up (n + 1))
    else if x = z then beside k x (pieceMark (!up) n) (pieceMark (!up) (n + 1)) else [x]).setChords
      (d.chords ++ [(j == k) == up, (j == k) != up])

variable {d : Diagram Bool}

theorem pieceMark_ne_wen (o : Bool) (c : ℕ) : pieceMark o c ≠ Mark.wen := by
  cases o <;> exact fun h => nomatch h

theorem pieceMark_eq_iff {o o' : Bool} {c c' : ℕ} :
    pieceMark o c = pieceMark o' c' ↔ o = o' ∧ c = c' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  cases o <;> cases o' <;> cases h <;> exact ⟨rfl, rfl⟩

theorem filter_ne_wen {w : List Mark} (hw : Mark.wen ∉ w) :
    w.filter (fun x => x ≠ Mark.wen) = w :=
  List.filter_eq_self.2 fun _ hx => decide_eq_true fun e => hw (e ▸ hx)

theorem marks_perm_passages (hd : d.Valid) (hw : Mark.wen ∉ d.marks) :
    d.marks.Perm ((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]) :=
  filter_ne_wen hw ▸ hd.2

theorem pieceMark_mem_marks_iff (hd : d.Valid) (hw : Mark.wen ∉ d.marks) {o : Bool} {c : ℕ} :
    pieceMark o c ∈ d.marks ↔ c < d.chords.length := by
  rw [(marks_perm_passages hd hw).mem_iff, List.mem_flatMap]
  refine ⟨fun ⟨c', hc, h⟩ => ?_, fun h => ⟨c, List.mem_range.2 h, by cases o <;> simp [pieceMark]⟩⟩
  have : c = c' := by
    rw [show Mark.over c' = pieceMark true c' from rfl,
      show Mark.under c' = pieceMark false c' from rfl] at h
    simp only [List.mem_cons, pieceMark_eq_iff, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> exact h.2
  exact this ▸ List.mem_range.1 hc

theorem exists_pieceMark_of_mem_marks (hd : d.Valid) (hw : Mark.wen ∉ d.marks) {x : Mark}
    (hx : x ∈ d.marks) : ∃ o, ∃ c < d.chords.length, x = pieceMark o c := by
  have h : ∃ o c, x = pieceMark o c := by
    rcases x with (c | c) | ⟨⟩
    exacts [⟨true, c, rfl⟩, ⟨false, c, rfl⟩, absurd hx hw]
  obtain ⟨o, c, rfl⟩ := h
  exact ⟨o, c, (pieceMark_mem_marks_iff hd hw).1 hx, rfl⟩

theorem isPlain_addPair (hd : IsPlain d) {y z : Mark} (hy : y ∈ d.marks) (hz : z ∈ d.marks)
    (hyz : y ≠ z) (j k up : Bool) : IsPlain (addPair y z j k up d) := by
  have hnd : d.marks.Nodup :=
    (marks_perm_passages hd.valid hd.wen).nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  obtain ⟨R, hR⟩ : ∃ R, d.marks.Perm (y :: z :: R) :=
    ⟨_, (List.perm_cons_erase hy).trans ((List.perm_cons_erase
      ((List.mem_erase_of_ne hyz.symm).2 hz)).cons y)⟩
  have hnR := hR.nodup_iff.1 hnd
  rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hnR
  have hm : (addPair y z j k up d).marks.Perm (d.marks ++
      [Mark.over d.chords.length, Mark.under d.chords.length, Mark.over (d.chords.length + 1),
        Mark.under (d.chords.length + 1)]) := by
    show (d.bindMarks _).marks.Perm _
    rw [marks_bindMarks]
    refine (hR.flatMap_right _).trans (.trans ?_ (hR.symm.append_right _))
    have hRR : (R.flatMap fun x => if x = y then beside j x (pieceMark up d.chords.length)
        (pieceMark up (d.chords.length + 1))
      else if x = z then beside k x (pieceMark (!up) d.chords.length)
          (pieceMark (!up) (d.chords.length + 1)) else [x]) = R := by
      refine (List.flatMap_congr fun x hx => ?_).trans (List.flatMap_singleton' R)
      rw [if_neg fun e : x = y => hnR.1.2 (e ▸ hx), if_neg fun e : x = z => hnR.2.1 (e ▸ hx)]
    rw [List.flatMap_cons, List.flatMap_cons, if_pos rfl, if_neg hyz.symm, if_pos rfl, hRR]
    cases j <;> cases k <;> cases up <;> refine List.perm_iff_count.2 fun x => ?_ <;>
      simp only [beside, pieceMark, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true,
        if_false,
        List.count_append, List.count_cons, List.count_nil] <;> omega
  have hlen : (addPair y z j k up d).chords.length = d.chords.length + 2 := by
    show (d.chords ++ [_, _]).length = _
    rw [List.length_append]
    rfl
  have hw : Mark.wen ∉ (addPair y z j k up d).marks := fun h => by
    rcases List.mem_append.1 (hm.subset h) with h | h
    · exact hd.wen h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> cases h
  refine ⟨⟨(strandEnds_bindMarks _ d).symm ▸ hd.valid.1, ?_⟩, hd.caps, hw, hd.ends⟩
  rw [filter_ne_wen hw, hlen, List.range_succ, List.range_succ]
  refine hm.trans ?_
  rw [List.flatMap_append, List.flatMap_append, List.append_assoc]
  exact (marks_perm_passages hd.valid hd.wen).append_right _

theorem follows_addPair (hι : Involutive ι) {E₀ E₁ : End → α} {y z : Mark} (hy : y ∈ d.marks)
    (hz : z ∈ d.marks) (hyz : y ≠ z) {j k up : Bool} :
    let n := d.chords.length
    Follows ι F E₀ E₁ (addPair y z j k up d) ↔
      ((F (pieceMark up n) (!j) = ι (F y j) ∧
          F (pieceMark up (n + 1)) (!j) = ι (F (pieceMark up n) j)) ∧
        F (pieceMark (!up) n) (!k) = ι (F z k) ∧
          F (pieceMark (!up) (n + 1)) (!k) = ι (F (pieceMark (!up) n) k)) ∧
      Follows ι (setSides y z j k (F (pieceMark up (n + 1)) j) (F (pieceMark (!up) (n + 1)) k) F)
        E₀ E₁ d := by
  intro n
  have h : ∀ x ∈ d.marks, ∀ u v, Runs ι F u
      (if x = y then beside j x (pieceMark up n) (pieceMark up (n + 1))
      else if x = z then beside k x (pieceMark (!up) n) (pieceMark (!up) (n + 1)) else [x]) v ↔
      ((x = y → F (pieceMark up n) (!j) = ι (F y j) ∧
        F (pieceMark up (n + 1)) (!j) = ι (F (pieceMark up n) j)) ∧
        (x = z → F (pieceMark (!up) n) (!k) = ι (F z k) ∧
          F (pieceMark (!up) (n + 1)) (!k) = ι (F (pieceMark (!up) n) k))) ∧
      Runs ι (setSides y z j k (F (pieceMark up (n + 1)) j) (F (pieceMark (!up) (n + 1)) k) F)
        u [x] v := by
    intro x _ u v
    by_cases h1 : x = y
    · subst h1
      rw [if_pos rfl, runs_beside hι]
      refine and_congr (by simp [hyz]) (runs_congr fun w hw => ?_)
      obtain rfl := List.mem_singleton.1 hw
      funext i
      simp [setSides, hyz]
    · by_cases h2 : x = z
      · subst h2
        rw [if_neg h1, if_pos rfl, runs_beside hι]
        refine and_congr (by simp [h1]) (runs_congr fun w hw => ?_)
        obtain rfl := List.mem_singleton.1 hw
        funext i
        simp [setSides, h1]
      · rw [if_neg h1, if_neg h2]
        simp only [h1, h2, false_imp_iff, and_self, true_and]
        refine runs_congr fun w hw => ?_
        obtain rfl := List.mem_singleton.1 hw
        funext i
        simp [setSides, h1, h2]
  refine (follows_bindMarks hι h).trans (and_congr ⟨fun H => ⟨(H y hy).1 rfl, (H z hz).2 rfl⟩,
    fun H x _ => ⟨fun _ => H.1, fun _ => H.2⟩⟩ Iff.rfl)

theorem sum_crossing (H : Mark → Bool → ℚ) (o i j : Bool) (c : ℕ) :
    H (Mark.over c) false + H (Mark.over c) true + H (Mark.under c) false + H (Mark.under c) true =
      H (pieceMark o c) i + H (pieceMark o c) (!i) +
        (H (pieceMark (!o) c) j + H (pieceMark (!o) c) (!j)) := by
  cases o <;> cases i <;> cases j <;> simp only [pieceMark, Bool.not_true, Bool.not_false, if_true,
    Bool.false_eq_true, if_false] <;> ring

/-- The rule of the heights at a crossing, for its four places in counterclockwise order. -/
theorem sideRule_crossing_iff_of_mark (H : Mark → Bool → ℚ × ℚ) (s o i : Bool) (c : ℕ) :
    sideRule.crossing s (H (Mark.over c)) (H (Mark.under c)) ↔
      (H (pieceMark (!o) c) ((i == s) == o)).1 = (H (pieceMark o c) i).2 ∧
      (H (pieceMark o c) !i).1 = (H (pieceMark (!o) c) ((i == s) == o)).2 ∧
      (H (pieceMark (!o) c) !((i == s) == o)).1 = (H (pieceMark o c) !i).2 ∧
      (H (pieceMark o c) i).1 = (H (pieceMark (!o) c) !((i == s) == o)).2 := by
  cases s <;> cases o <;> cases i <;> simp [sideRule, pieceMark] <;> tauto

/-- **Two more crossings in a face.** A piece of a planar diagram runs from a crossing `q` to a
crossing `z`. The pieces next to it at `q` and at `z`, on one side of it, may cross each other twice
more. -/
theorem isDiagram_addPair (hd : IsDiagram d) {q z : ℕ} (hq : q < d.chords.length)
    (hz : z < d.chords.length) (hqz : q ≠ z) {o o' i : Bool}
    (hb : JoinedBy i (pieceMark o q) (pieceMark o' z) d) (up : Bool) :
    IsDiagram (addPair (pieceMark (!o) q) (pieceMark (!o') z) ((i == sgn d q) == o)
      ((i == sgn d z) == o') up
      d) := by
  have hnd : d.marks.Nodup := (marks_perm_passages hd.1 hd.2.2.1).nodup_iff.2
    (nodup_flatMap_passages List.nodup_range)
  have hM : pieceMark (!o) q ∈ d.marks := (pieceMark_mem_marks_iff hd.1 hd.2.2.1).2 hq
  have hX : pieceMark (!o') z ∈ d.marks := (pieceMark_mem_marks_iff hd.1 hd.2.2.1).2 hz
  have hMX : pieceMark (!o) q ≠ pieceMark (!o') z := fun e => hqz (pieceMark_eq_iff.1 e).2
  generalize hj : ((i == sgn d q) == o) = j
  generalize hk : ((i == sgn d z) == o') = k
  have hp := isPlain_addPair hd.isPlain hM hX hMX j k up
  refine hp.isDiagram ((planar_iff_exists_isLift hp.valid hp.caps hp.wen hp.ends).2 fun F E hF =>
    ?_)
  have hpl := (planar_iff_exists_isLift hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1).1 hd.2.2.2.2
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := (follows_addPair neg_involutive hM hX hMX).1 hF.follows
  set n := d.chords.length with hn
  have hlen : (addPair (pieceMark (!o) q) (pieceMark (!o') z) j k up d).chords.length = n + 2 := by
    show (d.chords ++ [_, _]).length = _
    rw [List.length_append]
    rfl
  have hsum : ∀ c < n + 2, ∀ o i j, F (pieceMark o c) i + F (pieceMark o c) (!i) +
      (F (pieceMark (!o) c) j + F (pieceMark (!o) c) (!j)) = 0 := fun c hc o i j =>
    (sum_crossing F o i j c).symm.trans (hF.crossing c (hlen ▸ hc))
  have hmx : pieceMark o q ≠ pieceMark o' z := fun e => hqz (pieceMark_eq_iff.1 e).2
  -- the flow on the diagram before
  have h6 := h5.eq_of_joinedBy neg_involutive hb
  have hne : ∀ {a b : Bool} {c c' : ℕ}, c ≠ c' → pieceMark a c ≠ pieceMark b c' := fun h e =>
    h (pieceMark_eq_iff.1 e).2
  have hno : ∀ {a : Bool} {c c' : ℕ}, pieceMark a c ≠ pieceMark (!a) c' := fun {a} _ _ e => by
    simpa using (pieceMark_eq_iff.1 e).1
  have hno' : ∀ {a : Bool} {c c' : ℕ}, pieceMark (!a) c ≠ pieceMark a c' := fun e => hno e.symm
  simp only [setSides, hne hqz, hne hqz.symm, hno, false_and, if_false] at h6
  have h7 := h5.relink neg_involutive hnd hb
    (F (pieceMark o q) i + F (pieceMark (!o) q) j - F (pieceMark up (n + 1)) j)
  set G := setSides (pieceMark o q) (pieceMark o' z) i (!i)
    (F (pieceMark o q) i + F (pieceMark (!o) q) j - F (pieceMark up (n + 1)) j)
    (-(F (pieceMark o q) i + F (pieceMark (!o) q) j - F (pieceMark up (n + 1)) j))
    (setSides (pieceMark (!o) q) (pieceMark (!o') z) j k (F (pieceMark up (n + 1)) j) (F (pieceMark
      (!up) (n + 1)) k) F)
    with hG
  have e1 := hsum q (by omega) o i j
  have e2 := hsum z (by omega) o' (!i) k
  have e3 := hsum n (by omega) up j k
  have e4 := hsum (n + 1) (by omega) up j k
  have hbb : ∀ b : Bool, (!b) ≠ b := by decide
  have hbb' : ∀ b : Bool, b ≠ !b := by decide
  have hGF : Obeys flowRule G E d := by
    refine ⟨h7, fun c hc => ?_, hF.vertex⟩
    by_cases hcq : c = q
    · subst hcq
      refine (sum_crossing G o i j c).trans ?_
      simp only [hG, setSides, hne hqz, hno, hno', hbb, hbb', and_true, and_false,
        false_and, if_true, if_false]
      linarith
    · by_cases hcz : c = z
      · subst hcz
        refine (sum_crossing G o' (!i) k c).trans ?_
        simp only [hG, setSides, hne hqz.symm, hno, hno', hbb, hbb', and_true, and_false,
          false_and, if_true, if_false, Bool.not_not]
        simp only [Bool.not_not] at e2
        linarith
      · refine (sum_crossing G o i j c).trans ?_
        simp only [hG, setSides, hne hcq, hne hcz, false_and, if_false]
        exact hsum c (by omega) o i j
  obtain ⟨F', E', hL⟩ := hpl G E hGF
  -- the heights on the diagram after
  set P := F' (pieceMark o q) i with hP
  set Q := F' (pieceMark (!o) q) j with hQ
  set R := F' (pieceMark (!o') z) k with hR
  set β := P.1 - F (pieceMark o q) i with hβ
  set ε := R.1 - F (pieceMark up n) j with hε
  set H : Mark → Bool → ℚ × ℚ := fun y κ =>
    if y = pieceMark up n then (if κ = j then (R.1, ε) else (Q.2, β))
    else if y = pieceMark (!up) n then (if κ = k then (ε, Q.2) else (β, R.1))
    else if y = pieceMark up (n + 1) then (if κ = j then Q else (ε, R.1))
    else if y = pieceMark (!up) (n + 1) then (if κ = k then R else (Q.2, ε))
    else setSides (pieceMark (!o) q) (pieceMark (!o') z) j k (β, Q.2) (R.1, β)
      (setSides (pieceMark o q) (pieceMark o' z) i (!i) (P.1, β) (β, P.1) F') y κ with hH
  have hn1 : n ≠ n + 1 := by omega
  have hqn : q ≠ n ∧ q ≠ n + 1 := ⟨by omega, by omega⟩
  have hzn : z ≠ n ∧ z ≠ n + 1 := ⟨by omega, by omega⟩
  have hold : ∀ c < n, ∀ b κ, H (pieceMark b c) κ =
      setSides (pieceMark (!o) q) (pieceMark (!o') z) j k (β, Q.2) (R.1, β)
        (setSides (pieceMark o q) (pieceMark o' z) i (!i) (P.1, β) (β, P.1) F')
          (pieceMark b c) κ := by
    intro c hc b κ
    have hc1 : c ≠ n := by omega
    have hc2 : c ≠ n + 1 := by omega
    simp only [hH, hne hc1, hne hc2, if_false]
  have vA0 : ∀ κ, H (pieceMark up n) κ = if κ = j then (R.1, ε) else (Q.2, β) := fun κ => by
    simp only [hH, if_true]
  have vB0 : ∀ κ, H (pieceMark (!up) n) κ = if κ = k then (ε, Q.2) else (β, R.1) := fun κ => by
    simp only [hH, hno', if_true, if_false]
  have vA1 : ∀ κ, H (pieceMark up (n + 1)) κ = if κ = j then Q else (ε, R.1) := fun κ => by
    simp only [hH, hne hn1.symm, hno, if_true, if_false]
  have vB1 : ∀ κ, H (pieceMark (!up) (n + 1)) κ = if κ = k then R else (Q.2, ε) := fun κ => by
    simp only [hH, hne hn1.symm, hno', if_true, if_false]
  have vm : H (pieceMark o q) i = (P.1, β) ∧ H (pieceMark o q) (!i) = F' (pieceMark o q) (!i) := by
    constructor <;> simp only [hold q hq, setSides, hne hqz, hno, hbb, and_true, and_false,
      false_and, if_true, if_false]
  have vM : H (pieceMark (!o) q) j = (β, Q.2) ∧
      H (pieceMark (!o) q) (!j) = F' (pieceMark (!o) q) (!j) := by
    constructor <;> simp only [hold q hq, setSides, hne hqz, hno', hbb, and_true,
      and_false, false_and, if_true, if_false]
  have vx : H (pieceMark o' z) (!i) = (β, P.1) ∧ H (pieceMark o' z) i = F' (pieceMark o' z) i := by
    constructor <;> simp only [hold z hz, setSides, hne hqz.symm, hno, hbb', and_true,
      and_false, false_and, if_true, if_false]
  have vX : H (pieceMark (!o') z) k = (R.1, β) ∧
      H (pieceMark (!o') z) (!k) = F' (pieceMark (!o') z) (!k) := by
    constructor <;> simp only [hold z hz, setSides, hne hqz.symm, hno', hbb, and_true,
      and_false, false_and, if_true, if_false]
  have hxP : F' (pieceMark o' z) (!i) = (P.2, P.1) := hL.follows.eq_of_joinedBy Prod.swap_swap hb
  have hrq := (sideRule_crossing_iff_of_mark F' (sgn d q) o i q).1 (hL.crossing q hq)
  have hrz := (sideRule_crossing_iff_of_mark F' (sgn d z) o' (!i) z).1 (hL.crossing z hz)
  have hk' : (((!i) == sgn d z) == o') = !k := by
    rw [← hk]
    cases i <;> cases sgn d z <;> cases o' <;> rfl
  rw [hj] at hrq
  rw [hk', Bool.not_not, Bool.not_not] at hrz
  have hR2 : R.2 = P.2 := hrz.2.2.2.symm.trans (congrArg Prod.fst hxP)
  have hLm : ∀ c < n, ∀ b κ,
      (F' (pieceMark b c) κ).1 - (F' (pieceMark b c) κ).2 = G (pieceMark b c) κ :=
    fun c hc b κ => by cases b <;> [exact (hL.mark c hc κ).2; exact (hL.mark c hc κ).1]
  have hcc : ∀ {c}, c < (addPair (pieceMark (!o) q) (pieceMark (!o') z) j k up d).chords.length →
      c < n ∨ c = n ∨ c = n + 1 := fun h => by omega
  refine ⟨H, E', ⟨⟨?_, fun c hc => ?_, hL.vertex⟩, fun c hc κ => ?_, hL.leg, hL.tangle, hL.ends⟩⟩
  · refine (follows_addPair Prod.swap_swap hM hX hMX).2 ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [vA0, vM.1, if_neg (hbb j)]
      rfl
    · rw [vA1, vA0, if_neg (hbb j), if_pos rfl]
      rfl
    · rw [vB0, vX.1, if_neg (hbb k)]
      rfl
    · rw [vB1, vB0, if_neg (hbb k), if_pos rfl]
      rfl
    · refine (follows_congr (fun y hy => ?_) (fun _ _ => rfl) fun _ _ => rfl).1
        (hL.follows.relink Prod.swap_swap hnd hb (P.1, β))
      obtain ⟨b, c, hc, rfl⟩ := exists_pieceMark_of_mem_marks hd.1 hd.2.2.1 hy
      funext κ
      rw [vA1, vB1, if_pos rfl, if_pos rfl]
      by_cases h1 : pieceMark b c = pieceMark (!o) q ∧ κ = j
      · rw [h1.1, h1.2]
        simp only [setSides, hne hqz, hno', true_and, false_and, if_true, if_false]
        rfl
      · by_cases h2 : pieceMark b c = pieceMark (!o') z ∧ κ = k
        · rw [h2.1, h2.2]
          simp only [setSides, hne hqz.symm, hno', true_and, false_and, if_true, if_false]
          rfl
        · rw [setSides, setSides, if_neg h1, if_neg h2, hold c hc, setSides, if_neg h1, if_neg h2]
          rfl
  · have hs : ∀ c < n, sgn (addPair (pieceMark (!o) q) (pieceMark (!o') z) j k up d) c = sgn d c :=
      fun c hc => List.getD_append _ _ _ _ hc
    have hs1 : sgn (addPair (pieceMark (!o) q) (pieceMark (!o') z) j k up d) n = ((j == k) == up) :=
      (List.getD_append_right _ _ _ _ le_rfl).trans (by rw [Nat.sub_self]; rfl)
    have hs2 : sgn (addPair (pieceMark (!o) q) (pieceMark (!o') z) j k up d) (n + 1) =
        ((j == k) != up) :=
      (List.getD_append_right _ _ _ _ (Nat.le_succ n)).trans (by
        rw [show n.succ - d.chords.length = 1 by omega]; rfl)
    rcases hcc hc with hcn | rfl | rfl
    · rw [hs c hcn]
      by_cases hcq : c = q
      · subst hcq
        rw [sideRule_crossing_iff_of_mark H (sgn d c) o i c, hj, vm.1, vm.2, vM.1, vM.2]
        exact ⟨rfl, hrq.2.1, hrq.2.2.1, hrq.2.2.2⟩
      · by_cases hcz : c = z
        · subst hcz
          rw [sideRule_crossing_iff_of_mark H (sgn d c) o' (!i) c, hk', Bool.not_not, Bool.not_not,
            vx.1,
            vx.2, vX.1, vX.2]
          exact ⟨hrz.1.trans (by rw [hxP]), hrz.2.1, hrz.2.2.1, rfl⟩
        · rw [sideRule_crossing_iff_of_mark H (sgn d c) o i c]
          simp only [hold c hcn, setSides, hne hcq, hne hcz, false_and, if_false]
          exact (sideRule_crossing_iff_of_mark F' (sgn d c) o i c).1 (hL.crossing c hcn)
    · have e : ((j == ((j == k) == up)) == up) = k := by cases j <;> cases k <;> cases up <;> rfl
      rw [hs1, sideRule_crossing_iff_of_mark H _ up j n, e, vA0, vA0, vB0, vB0]
      simp only [hbb, if_true, if_false, and_self]
    · have e : ((j == ((j == k) != up)) == up) = !k := by cases j <;> cases k <;> cases up <;> rfl
      rw [hs2, sideRule_crossing_iff_of_mark H _ up j (n + 1), e, Bool.not_not, vA1, vA1, vB1, vB1]
      simp only [hbb, if_true, if_false, true_and]
      exact hrq.1.trans hR2.symm
  · have hbs : ∀ {p : Bool → Bool → Prop} (o i j : Bool), p o i → p o (!i) → p (!o) j →
        p (!o) (!j) → ∀ b κ, p b κ := by
      intro p o i j h1 h2 h3 h4 b κ
      cases o <;> cases i <;> cases j <;> cases b <;> cases κ <;> assumption
    have hall : ∀ b κ, (H (pieceMark b c) κ).1 - (H (pieceMark b c) κ).2 = F (pieceMark b c) κ := by
      have g1 := hLm q hq o i
      have g2 := hLm q hq (!o) j
      have g3 := hLm z hz (!o') k
      rw [← hP] at g1
      rw [← hQ] at g2
      rw [← hR] at g3
      simp only [hG, setSides, hne hqz, hne hqz.symm, hno, hno', and_true, false_and, if_true,
        if_false] at g1 g2 g3
      have r1 : Q.1 = P.2 := hrq.1
      rcases hcc hc with hcn | rfl | rfl
      · by_cases hcq : c = q
        · subst hcq
          refine hbs o i j ?_ ?_ ?_ ?_
          · rw [vm.1]
            linarith
          · rw [vm.2, hLm c hcn]
            simp only [hG, setSides, hne hqz, hno, hbb, and_false, false_and, if_false]
          · rw [vM.1]
            linarith
          · rw [vM.2, hLm c hcn]
            simp only [hG, setSides, hne hqz, hno', hbb, and_false, false_and, if_false]
        · by_cases hcz : c = z
          · subst hcz
            refine hbs o' (!i) k ?_ ?_ ?_ ?_
            · rw [vx.1]
              linarith
            · rw [Bool.not_not, vx.2, hLm c hcn]
              simp only [hG, setSides, hne hqz.symm, hno, hbb', and_false, false_and, if_false]
            · rw [vX.1]
              linarith
            · rw [vX.2, hLm c hcn]
              simp only [hG, setSides, hne hqz.symm, hno', hbb, and_false, false_and, if_false]
          · intro b κ
            rw [hold c hcn]
            simp only [setSides, hne hcq, hne hcz, false_and, if_false]
            rw [hLm c hcn]
            simp only [hG, setSides, hne hcq, hne hcz, false_and, if_false]
      · refine hbs up j k ?_ ?_ ?_ ?_ <;> simp only [vA0, vB0, hbb, if_true, if_false] <;> linarith
      · refine hbs up j k ?_ ?_ ?_ ?_ <;> simp only [vA1, vB1, hbb, if_true, if_false] <;> linarith
    exact ⟨hall true κ, hall false κ⟩

end WFoamB.SKTG
