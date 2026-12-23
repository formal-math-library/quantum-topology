import Canon.Lemmas.WFoam.SKTG.Isotopy.Weave

/-!
# The pieces of a Gauss diagram determine the diagram

The marks on the edges and closed components of a Gauss diagram cut them into pieces, each from one
place to another. An edge is followed piece by piece from its start, and a closed component from any
mark on it. So two diagrams with the same pieces have the same edges and closed components. The
pieces are determined by the values that follow the diagram.

## Main results

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `strands_perm_of_links`, `exists_isRotated_of_links`: diagrams with the same pieces have the same
  edges and closed components.
* `relisted_of_links`: they are the same diagram written differently.
* `links_of_follows`, `meets_of_follows`, `nextTo_of_follows`: the values that follow a diagram
  determine its pieces, and tell which marks follow each other and which are next to an end.
* `relisted_of_follows`: the values that follow a diagram determine it.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG

variable {a b b' : Port} {t t' : List Mark} {x y : Mark} {ε : End}

/-- The pieces of an edge before and after a mark. -/
theorem wordLinks_append (a b : Port) (u v : List Mark) (x : Mark) :
    wordLinks a (u ++ x :: v) b =
      wordLinks a u (Sum.inl (x, false)) ++ wordLinks (Sum.inl (x, true)) v b := by
  induction u generalizing a with
  | nil => rfl
  | cons y u ih => exact congrArg _ (ih _)

/-- A piece begins at the start of the edge or on the far side of a mark. -/
theorem fst_of_mem_wordLinks {l : Port × Port} (h : l ∈ wordLinks a t b) :
    l.1 = a ∨ ∃ x, l.1 = Sum.inl (x, true) := by
  induction t generalizing a with
  | nil => exact .inl (by rw [List.mem_singleton.1 h])
  | cons x t ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl rfl
    · exact .inr ((ih h).elim (fun e => ⟨x, e⟩) id)

/-- Edges that consist of the same pieces are equal, when every place begins one piece. -/
theorem wordLinks_unique {R : Port × Port → Prop}
    (hR : ∀ a b b', R (a, b) → R (a, b') → b = b') (h : ∀ l ∈ wordLinks a t b, R l)
    (h' : ∀ l ∈ wordLinks a t' b', R l) (hb : ∀ x ∈ t', b ≠ Sum.inl (x, false))
    (hb' : ∀ x ∈ t, b' ≠ Sum.inl (x, false)) : t = t' ∧ b = b' := by
  induction t generalizing a t' with
  | nil =>
    rcases t' with _ | ⟨y, t'⟩
    · exact ⟨rfl, hR _ _ _ (h _ List.mem_cons_self) (h' _ List.mem_cons_self)⟩
    · exact absurd (hR _ _ _ (h _ List.mem_cons_self) (h' _ List.mem_cons_self))
        (hb y List.mem_cons_self)
  | cons x t ih =>
    rcases t' with _ | ⟨y, t'⟩
    · exact absurd (hR _ _ _ (h' _ List.mem_cons_self) (h _ List.mem_cons_self))
        (hb' x List.mem_cons_self)
    · have e := hR _ _ _ (h _ List.mem_cons_self) (h' _ List.mem_cons_self)
      obtain rfl : x = y := (Prod.mk.inj (Sum.inl.inj e)).1
      obtain ⟨h1, h2⟩ := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
        (fun l hl => h' l (List.mem_cons_of_mem _ hl))
        (fun z hz => hb z (List.mem_cons_of_mem _ hz)) fun z hz => hb' z (List.mem_cons_of_mem _ hz)
      exact ⟨congrArg _ h1, h2⟩

variable {d d' : Diagram Bool}

/-- Every place begins at most one piece. -/
theorem eq_of_mem_links (h : IsOpen d) (a b b' : Port) (hb : (a, b) ∈ links d)
    (hb' : (a, b') ∈ links d) : b = b' :=
  (h.across hb).1.symm.trans (h.across hb').1

/-- An edge all of whose pieces belong to a diagram is an edge of it. -/
theorem mem_strands_of_links (hd : IsOpen d') (h : ∀ l ∈ links d, l ∈ links d') {s : Strand}
    (hs : s ∈ d.strands) : s ∈ d'.strands := by
  have h1 : ∀ l ∈ wordLinks (Sum.inr s.1) s.2.1 (Sum.inr s.2.2), l ∈ links d' := fun l hl =>
    h l (List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, hl⟩))
  obtain ⟨p, hp⟩ : ∃ p, (Sum.inr s.1, p) ∈ links d' := by
    rcases e : s.2.1 with _ | ⟨x, t⟩ <;> rw [e] at h1
    · exact ⟨_, h1 _ List.mem_cons_self⟩
    · exact ⟨_, h1 _ List.mem_cons_self⟩
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨s', hs', hp⟩ := List.mem_flatMap.1 hp
    obtain e : s.1 = s'.1 := (fst_of_mem_wordLinks hp).elim (fun e => Sum.inr.inj e)
      fun ⟨x, e⟩ => by cases e
    have h2 := wordLinks_unique (eq_of_mem_links hd) h1 (fun l hl =>
      List.mem_append_left _ (List.mem_flatMap.2 ⟨s', hs', e ▸ hl⟩)) (by simp) (by simp)
    rwa [show s = s' from Prod.ext e (Prod.ext h2.1 (Sum.inr.inj h2.2))]
  · obtain ⟨w, -, hp⟩ := List.mem_flatMap.1 hp
    rcases w with _ | ⟨x, t⟩
    · simp at hp
    · obtain e | ⟨x, e⟩ := fst_of_mem_wordLinks hp <;> cases e

/-- The edges of a diagram with simple ends are pairwise different. -/
theorem nodup_strands (h : IsOpen d) : d.strands.Nodup :=
  (List.nodup_flatMap.1 h.ends).2.imp fun {s s'} hs e => hs (a := s.1) (by simp) (by simp [← e])

/-- **Diagrams with the same pieces have the same edges.** -/
theorem strands_perm_of_links (hd : IsOpen d) (hd' : IsOpen d')
    (hl : ∀ l, l ∈ links d' ↔ l ∈ links d) : d'.strands.Perm d.strands :=
  (List.perm_ext_iff_of_nodup (nodup_strands hd') (nodup_strands hd)).2 fun _ =>
    ⟨mem_strands_of_links hd fun l => (hl l).1, mem_strands_of_links hd' fun l => (hl l).2⟩

/-- A closed component is followed from any mark on it. -/
theorem exists_isRotated (d : Diagram Bool) {w : List Mark} (hw : w ∈ d.loops) (hx : x ∈ w) :
    ∃ v, w ~r x :: v ∧ ∀ l ∈ wordLinks (Sum.inl (x, true)) v (Sum.inl (x, false)), l ∈ links d := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
  refine ⟨v ++ u, List.isRotated_append, fun l hl =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hw, ?_⟩)⟩
  rcases u with _ | ⟨y, u⟩
  · simpa using hl
  · rw [wordLinks_append, List.mem_append] at hl
    show l ∈ wordLinks _ (u ++ x :: v) _
    rw [wordLinks_append, List.mem_append]
    exact hl.symm

/-- Closed components of diagrams with the same pieces are equal when they have a mark in common. -/
theorem isRotated_of_links (hd : IsOpen d) (hd' : IsOpen d') (hl : ∀ l ∈ links d, l ∈ links d')
    {w w' : List Mark} (hw : w ∈ d.loops) (hw' : w' ∈ d'.loops) (hx : x ∈ w) (hx' : x ∈ w') :
    w ~r w' := by
  obtain ⟨v, hv, hvl⟩ := exists_isRotated d hw hx
  obtain ⟨v', hv', hvl'⟩ := exists_isRotated d' hw' hx'
  have hn : ∀ {d : Diagram Bool} {w v : List Mark}, IsOpen d → w ∈ d.loops → w ~r x :: v →
      ∀ y ∈ v, (Sum.inl (x, false) : Port) ≠ Sum.inl (y, false) := by
    intro d w v hd hm hr y hy e
    obtain rfl : x = y := (Prod.mk.inj (Sum.inl.inj e)).1
    have h := (List.nodup_flatten.1 hd.marks).1 w (List.mem_append_right _ hm)
    exact (List.nodup_cons.1 (hr.nodup_iff.1 h)).1 hy
  obtain ⟨rfl, -⟩ := wordLinks_unique (eq_of_mem_links hd') (fun l h => hl l (hvl l h)) hvl'
    (hn hd' hw' hv') (hn hd hw hv)
  exact hv.trans hv'.symm

/-- A side of a mark is a place exactly when the mark is on the diagram. -/
theorem isPlace_inl {i : Bool} : IsPlace d (Sum.inl (x, i)) ↔ x ∈ d.marks := by
  rw [isPlace_iff]
  constructor
  · rintro (⟨ε, -, e⟩ | ⟨y, hy, j, e⟩)
    · cases e
    · cases e
      exact hy
  · exact fun h => Or.inr ⟨x, h, i, rfl⟩

/-- An end is a place exactly when it is an end of an edge. -/
theorem isPlace_inr : IsPlace d (Sum.inr ε) ↔ ε ∈ d.strandEnds := by
  rw [isPlace_iff]
  constructor
  · rintro (⟨ε', h, e⟩ | ⟨y, hy, j, e⟩)
    · cases e
      exact h
    · cases e
  · exact fun h => Or.inl ⟨ε, h, rfl⟩

/-- **Diagrams with the same pieces have the same closed components**, apart from those without
marks. -/
theorem exists_isRotated_of_links (hd : IsOpen d) (hd' : IsOpen d')
    (hl : ∀ l, l ∈ links d' ↔ l ∈ links d) {w : List Mark} (hw : w ∈ d.loops) (hne : w ≠ []) :
    ∃ w' ∈ d'.loops, w ~r w' := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil w hne
  have h1 : x ∈ d'.marks := by
    obtain ⟨l, h, e⟩ := (isPlace_inl (i := true)).2 (mem_marks.2 (Or.inr ⟨w, hw, hx⟩) : x ∈ d.marks)
    exact isPlace_inl.1 ⟨l, (hl l).2 h, e⟩
  rcases mem_marks.1 h1 with ⟨s, hs, hx'⟩ | ⟨w', hw', hx'⟩
  · have h2 := hd.marks
    rw [marks, words, List.flatten_append, List.nodup_append] at h2
    exact absurd rfl (h2.2.2 x (List.mem_flatten.2 ⟨_, List.mem_map_of_mem
      ((strands_perm_of_links hd hd' hl).mem_iff.1 hs), hx'⟩) x (List.mem_flatten.2 ⟨w, hw, hx⟩))
  · exact ⟨w', hw', isRotated_of_links hd hd' (fun l => (hl l).2) hw hw' hx hx'⟩

/-- In a valid diagram without wens every end belongs to one edge and every mark occurs once. -/
theorem isOpen_of_valid (hd : d.Valid) (hw : Mark.wen ∉ d.marks) : IsOpen d := by
  refine ⟨?_, hd.1.nodup_iff.2 (nodup_skeletonEnds d)⟩
  have h := hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  rwa [List.filter_eq_self.2 fun z hz => by simpa using fun e : z = Mark.wen => hw (e ▸ hz)] at h

/-- **The pieces of a Gauss diagram determine it**: two diagrams with the same pieces are the same
diagram written differently, when their closed components with the same number have a mark in common
or are both without marks. -/
theorem relisted_of_links (hd : IsOpen d) (hd' : IsOpen d') (hends : d'.ends = d.ends)
    (hvert : d'.vertices = d.vertices) (hcaps : d'.caps = d.caps) (hchords : d'.chords = d.chords)
    (hl : ∀ l, l ∈ links d' ↔ l ∈ links d)
    (hloops : List.Forall₂ (fun w w' => (∃ x ∈ w, x ∈ w') ∨ w = [] ∧ w' = []) d.loops d'.loops) :
    Relisted d d' := by
  refine (ChordRel.relisted_iff _ _).2 ⟨hends, hvert, hcaps, hchords,
    strands_perm_of_links hd hd' hl,
    List.ext_getElem (by simp [hloops.length_eq]) fun i h1 h2 => ?_⟩
  rw [List.length_map] at h1 h2
  rw [List.getElem_map, List.getElem_map, Cycle.coe_eq_coe]
  obtain ⟨x, hx, hx'⟩ | ⟨e, e'⟩ := hloops.get h2 h1
  · exact (isRotated_of_links hd hd' (fun l => (hl l).2) (List.getElem_mem h2) (List.getElem_mem h1)
      hx hx').symm
  · change d.loops[i] = [] at e
    change d'.loops[i] = [] at e'
    rw [e, e']

/-! ### Values that follow a diagram -/

/-- The piece of a diagram that ends at a place, named by the place where it starts, and whether it
ends or starts there. -/
def pieceAt (d : Diagram Bool) (p : Port) : Port × Bool :=
  if leaves d p then (p, false) else (across d p, true)

/-- The pieces of a diagram are values that follow it. -/
theorem follows_pieceAt (hd : IsOpen d) :
    Follows (fun a : Port × Bool => (a.1, !a.2)) (fun x i => pieceAt d (Sum.inl (x, i)))
      (fun ε => pieceAt d (Sum.inr ε)) (fun ε => pieceAt d (Sum.inr ε)) d := by
  refine (forall_mem_links_iff (fun a => by simp)).1 fun l hl => ?_
  rw [pieceAt, pieceAt, (hd.leaves_link hl).1, (hd.leaves_link hl).2, (hd.across hl).2.1]
  rfl

/-- A piece is determined by the place where it ends. -/
theorem mem_links_of_pieceAt (hd : IsOpen d) (hb : IsPlace d b) (h : pieceAt d b = (a, true)) :
    (a, b) ∈ links d := by
  obtain ⟨l, hl, rfl | rfl⟩ := hb
  · rw [pieceAt, (hd.leaves_link hl).1] at h
    cases h
  · rw [pieceAt, (hd.leaves_link hl).2, (hd.across hl).2.1] at h
    cases h
    exact hl

/-- A place where an edge leaves begins a piece. -/
theorem exists_mem_links_of_leaves (hd : IsOpen d) (ha : IsPlace d a) (h : leaves d a = true) :
    ∃ b, (a, b) ∈ links d := by
  obtain ⟨l, hl, rfl | rfl⟩ := ha
  · exact ⟨l.2, hl⟩
  · rw [(hd.leaves_link hl).2] at h
    cases h

/-- **The values that follow a diagram determine its pieces.** -/
theorem links_of_follows (hd : IsOpen d) (hd' : IsOpen d') (hm : ∀ x, x ∈ d'.marks ↔ x ∈ d.marks)
    (hs : ∀ ε, ε ∈ d'.starts ↔ ε ∈ d.starts) (ht : ∀ ε, ε ∈ d'.stops ↔ ε ∈ d.stops)
    (h : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α), Function.Involutive ι →
      Follows ι F E E d → Follows ι F E E d') (l : Port × Port) : l ∈ links d' ↔ l ∈ links d := by
  have hle : ∀ p, leaves d' p = leaves d p := by
    rintro (⟨x, i⟩ | ε)
    · rfl
    · exact Bool.eq_iff_iff.2
        (strandFrom_isSome_iff.trans ((hs ε).trans strandFrom_isSome_iff.symm))
  have hpl : ∀ p, IsPlace d' p ↔ IsPlace d p := by
    rintro (⟨x, i⟩ | ε)
    · rw [isPlace_inl, isPlace_inl, hm]
    · have e : ∀ d : Diagram Bool, ε ∈ d.strandEnds ↔ ε ∈ d.starts ∨ ε ∈ d.stops := fun d => by
        rw [← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff, count_strandEnds]
        omega
      rw [isPlace_inr, isPlace_inr, e, e, hs, ht]
  have h1 := (forall_mem_links_iff (fun a => by simp)).2 (h _ _ _ _ (fun a => by simp)
    (follows_pieceAt hd))
  have h2 : ∀ l ∈ links d', l ∈ links d := fun l hl => by
    have h3 := h1 l hl
    rw [show pieceAt d l.1 = (l.1, false) by rw [pieceAt, ← hle, (hd'.leaves_link hl).1]; rfl] at h3
    exact mem_links_of_pieceAt hd ((hpl _).1 ⟨l, hl, Or.inr rfl⟩) h3
  refine ⟨h2 l, fun hl => ?_⟩
  obtain ⟨b, hb⟩ := exists_mem_links_of_leaves hd' ((hpl _).2 ⟨l, hl, Or.inl rfl⟩)
    ((hle _).trans (hd.leaves_link hl).1)
  rwa [show l = (l.1, b) from Prod.ext rfl (eq_of_mem_links hd _ _ _ hl (h2 _ hb))]

/-- The piece that begins on the far side of a mark ends at the next mark or at the end of the
edge. -/
theorem next_of_mem_wordLinks {z : Mark} (h : (Sum.inl (x, true), b') ∈
    wordLinks (Sum.inl (z, true)) t b) : (∃ y, b' = Sum.inl (y, false) ∧ [x, y] <:+: z :: t) ∨
      b' = b ∧ (z :: t).getLast? = some x := by
  induction t generalizing z with
  | nil =>
    cases List.mem_singleton.1 h
    exact Or.inr ⟨rfl, rfl⟩
  | cons y t ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h
      exact Or.inl ⟨y, rfl, [], t, rfl⟩
    · exact (ih h).imp (fun ⟨y, e, h⟩ => ⟨y, e, h.trans (List.suffix_cons _ _).isInfix⟩)
        fun ⟨e, h⟩ => ⟨e, by rwa [List.getLast?_cons_cons]⟩

/-- Marks joined by a piece follow each other. -/
theorem meets_of_mem_links (h : (Sum.inl (x, true), Sum.inl (y, false)) ∈ links d) :
    Meets x y d := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
    rcases e : s.2.1 with _ | ⟨z, t⟩ <;> rw [e] at h
    · simp [wordLinks] at h
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · obtain ⟨y', e', h⟩ | ⟨e', -⟩ := next_of_mem_wordLinks h
        · cases e'
          exact Or.inl ⟨_, List.mem_append_left _ (List.mem_map_of_mem hs), e ▸ h⟩
        · cases e'
  · obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
    rcases w with _ | ⟨z, t⟩
    · simp at h
    · obtain ⟨y', e', h⟩ | ⟨e', h⟩ := next_of_mem_wordLinks h
      · cases e'
        exact Or.inl ⟨_, List.mem_append_right _ hw, h⟩
      · cases e'
        exact Or.inr ⟨_, hw, h, rfl⟩

/-- **The values that follow a diagram tell which marks follow each other.** -/
theorem meets_of_follows (hd : IsOpen d) (hy : y ∈ d.marks)
    (h : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α), Function.Involutive ι →
      Follows ι F E E d → F y false = ι (F x true)) : Meets x y d :=
  meets_of_mem_links (mem_links_of_pieceAt hd (isPlace_inl.2 hy)
    (h _ _ _ _ (fun a => by simp) (follows_pieceAt hd)))

/-- A mark that a piece joins to the start of an edge is next to it. -/
theorem nextTo_of_mem_links (h : (Sum.inr ε, Sum.inl (x, false)) ∈ links d) : NextTo x ε d := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
    rcases e : s.2.1 with _ | ⟨z, t⟩ <;> rw [e] at h
    · simp [wordLinks] at h
    · rcases List.mem_cons.1 h with h | h
      · cases h
        exact ⟨s, hs, Or.inl ⟨rfl, by rw [e]; rfl⟩⟩
      · obtain e | ⟨y, e⟩ := fst_of_mem_wordLinks h <;> cases e
  · obtain ⟨w, -, h⟩ := List.mem_flatMap.1 h
    rcases w with _ | ⟨z, t⟩
    · simp at h
    · obtain e | ⟨y, e⟩ := fst_of_mem_wordLinks h <;> cases e

/-- A mark that a piece joins to the stop of an edge is next to it. -/
theorem nextTo_of_mem_links' (h : (Sum.inl (x, true), Sum.inr ε) ∈ links d) : NextTo x ε d := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
    rcases e : s.2.1 with _ | ⟨z, t⟩ <;> rw [e] at h
    · simp [wordLinks] at h
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · obtain ⟨y, e', -⟩ | ⟨e', h⟩ := next_of_mem_wordLinks h
        · cases e'
        · exact ⟨s, hs, Or.inr ⟨(Sum.inr.inj e').symm, by rw [e]; exact h⟩⟩
  · obtain ⟨w, -, h⟩ := List.mem_flatMap.1 h
    rcases w with _ | ⟨z, t⟩
    · simp at h
    · obtain ⟨y, e, -⟩ | ⟨e, -⟩ := next_of_mem_wordLinks h <;> cases e

/-- **The values that follow a diagram tell which marks are next to an end.** -/
theorem nextTo_of_follows (hd : IsOpen d) (hx : x ∈ d.marks) (hε : ε ∈ d.strandEnds)
    (h : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α), Function.Involutive ι →
      Follows ι F E E d → F x (!(d.strandFrom ε).isSome) = ι (E ε)) : NextTo x ε d := by
  have h1 := h _ _ _ _ (fun a => by simp) (follows_pieceAt hd)
  have hl : leaves d (Sum.inr ε) = (d.strandFrom ε).isSome := rfl
  cases hs : (d.strandFrom ε).isSome <;> rw [hs] at h1 hl
  · refine nextTo_of_mem_links' (mem_links_of_pieceAt hd (isPlace_inr.2 hε) ?_)
    have h2 : pieceAt d (Sum.inr ε) = (across d (Sum.inr ε), true) := by
      rw [pieceAt, hl]
      rfl
    rw [h2] at h1 ⊢
    exact congrArg (fun a => (a.1, true)) h1.symm
  · refine nextTo_of_mem_links (mem_links_of_pieceAt hd (isPlace_inl.2 hx) (h1.trans ?_))
    rw [pieceAt, hl]
    rfl

/-- **The values that follow a diagram determine it**, when a function tells for every mark of a
closed component the number of this component. -/
theorem relisted_of_follows (hd : IsOpen d) (hd' : IsOpen d') (hends : d'.ends = d.ends)
    (hvert : d'.vertices = d.vertices) (hcaps : d'.caps = d.caps) (hchords : d'.chords = d.chords)
    (hm : ∀ x, x ∈ d'.marks ↔ x ∈ d.marks) (hs : ∀ ε, ε ∈ d'.starts ↔ ε ∈ d.starts)
    (ht : ∀ ε, ε ∈ d'.stops ↔ ε ∈ d.stops)
    (h : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α), Function.Involutive ι →
      Follows ι F E E d → Follows ι F E E d')
    (hlen : d'.loops.length = d.loops.length) {f : Mark → ℕ}
    (hf : ∀ k (hk : k < d.loops.length), ∀ x ∈ d.loops[k], f x = k)
    (hf' : ∀ k (hk : k < d'.loops.length), ∀ x ∈ d'.loops[k], f x = k) : Relisted d d' := by
  have hl := links_of_follows hd hd' hm hs ht h
  refine relisted_of_links hd hd' hends hvert hcaps hchords hl
    (List.forall₂_iff_get.2 ⟨hlen.symm, fun k hk hk' => ?_⟩)
  have key : ∀ {d d' : Diagram Bool} (hd : IsOpen d) (hd' : IsOpen d')
      (hl : ∀ l, l ∈ links d' ↔ l ∈ links d)
      (hf : ∀ k (hk : k < d.loops.length), ∀ x ∈ d.loops[k], f x = k)
      (hf' : ∀ k (hk : k < d'.loops.length), ∀ x ∈ d'.loops[k], f x = k)
      (hk : k < d.loops.length) (hk' : k < d'.loops.length), d.loops[k] ≠ [] →
        ∃ x ∈ d.loops[k], x ∈ d'.loops[k] := by
    intro d d' hd hd' hl hf hf' hk hk' hne
    obtain ⟨w, hw, hr⟩ := exists_isRotated_of_links hd hd' hl (List.getElem_mem hk) hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have h1 := hf k hk x hx
    have h2 := hf' j hj x (hr.mem_iff.1 hx)
    obtain rfl : k = j := h1.symm.trans h2
    exact ⟨x, hx, hr.mem_iff.1 hx⟩
  by_cases h1 : d.loops[k] = []
  · by_cases h2 : d'.loops[k] = []
    · exact Or.inr ⟨h1, h2⟩
    · obtain ⟨x, hx, hx'⟩ := key hd' hd (fun l => (hl l).symm) hf' hf hk' hk h2
      exact Or.inl ⟨x, hx', hx⟩
  · exact Or.inl (key hd hd' hl hf hf' hk hk' h1)

end RefinedNotions.TrivalentIsotopy
