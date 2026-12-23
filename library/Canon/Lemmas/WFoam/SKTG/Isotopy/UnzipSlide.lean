import Canon.Lemmas.WFoam.Eval.UnzipFrames
import Canon.Lemmas.WFoam.RelSpan.Frame
import Canon.Lemmas.WFoam.SKTG.Isotopy.UnzipMoves
import Canon.Lemmas.WFoam.Symbol.LocalEdits

/-!
# The fourth Reidemeister move and the unzip

A piece of an edge that crosses a leg of a vertex next to it is moved across the vertex. When the
vertex is no end of the unzipped edge, the unzips differ by one such move for every copy of the
piece. When the piece crosses the unzipped edge and is moved across an end of it, the two copies of
the edge are crossed by the piece anyway, and the unzips are the same diagram with other names for
its crossings.

## Main results

* `WFoamB.SKTG.isotopic_unzipFrom_slide`: the two diagrams have isotopic unzips.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram ChordRel ArrowFlow Function

variable {s : ℕ → Bool} {d e e' Z : Diagram Bool} {v v' : ℕ}

/-! ### Words next to an end -/

theorem hasSkeleton_bindMarks (h : d.HasSkeleton) (f : Mark → List Mark) :
    (d.bindMarks f).HasSkeleton := by
  unfold HasSkeleton
  rw [strandEnds_bindMarks]
  exact h

theorem exists_notMem (L : List Mark) : ∃ m, m ∉ L := by
  have : Infinite Mark := inferInstanceAs (Infinite ((ℕ ⊕ ℕ) ⊕ Unit))
  simpa using Infinite.exists_notMem_finset L.toFinset

/-- To put a word next to an end is to put a mark there and to replace it by the word. -/
theorem bindMarks_insertAt {m : Mark} (hm : m ∉ d.marks) (ε : End) (u : List Mark) :
    (insertAt ε m d).bindMarks (fun x => if x = m then u else [x]) = insertWord ε u d := by
  rw [← insertWord_singleton, insertWord_bindMarks, List.flatMap_singleton, if_pos rfl,
    bindMarks_of_forall fun x hx => if_neg fun e => hm (by rwa [← e])]

/-- A closing step commutes with putting a word next to an end that stays. -/
theorem finish_insertWord {P : Closing} (hd : P.Ready d) {ε : End} (hε : P.Stays ε d)
    (h : ε ∈ d.starts → ε ∉ d.stops) (u : List Mark) :
    P.finish (insertWord ε u d) = insertWord (P.ren ε) u (P.finish d) := by
  obtain ⟨m, hm⟩ := exists_notMem d.marks
  rw [← bindMarks_insertAt hm, Closing.finish_bindMarks, Closing.finish_insertAt hd hε h,
    bindMarks_insertAt fun h => hm ((Closing.marks_finish_perm P d).subset h)]

/-- Words next to the legs at which the two copies of an unzipped edge start or stop may be put on
these copies. -/
theorem relisted_unzip_word (hZ : EdgeCut v v' Z) (ne : ℕ) (vs : List Bool) (u a b : List Mark) :
    let F := fun X : Diagram Bool => (unzipClosing v v' ne vs).finish X
    Relisted (F (unzipPre v v' a b (insertWord (End.leg v 1) u Z)))
        (F (unzipPre v v' (u ++ a) b Z)) ∧
      Relisted (F (unzipPre v v' a b (insertWord (End.leg v 2) u Z)))
        (F (unzipPre v v' a (u ++ b) Z)) ∧
      Relisted (F (unzipPre v v' a b (insertWord (End.leg v' 1) u Z)))
        (F (unzipPre v v' a (b ++ u) Z)) ∧
      Relisted (F (unzipPre v v' a b (insertWord (End.leg v' 2) u Z)))
        (F (unzipPre v v' (a ++ u) b Z)) := by
  intro F
  obtain ⟨m, hm⟩ := exists_notMem (a ++ b ++ Z.marks)
  simp only [List.mem_append, not_or] at hm
  obtain ⟨⟨ha, hb⟩, hZm⟩ := hm
  set g : Mark → List Mark := fun x => if x = m then u else [x] with hg
  have hself : ∀ {w : List Mark}, m ∉ w → w.flatMap g = w := fun {w} hw => by
    conv_rhs => rw [← List.flatMap_singleton' w]
    exact List.flatMap_congr fun x hx => if_neg fun e => hw (by rwa [← e])
  have hm' : g m = u := if_pos rfl
  have hb' : Z.bindMarks g = Z := bindMarks_of_forall fun x hx => if_neg fun e => hZm (by rwa [← e])
  have key : ∀ {a₁ b₁ a₂ b₂ : List Mark} {Z₁ Z₂ : Diagram Bool},
      Relisted (F (unzipPre v v' a₁ b₁ Z₁)) (F (unzipPre v v' a₂ b₂ Z₂)) →
      Relisted (F (unzipPre v v' (a₁.flatMap g) (b₁.flatMap g) (Z₁.bindMarks g)))
        (F (unzipPre v v' (a₂.flatMap g) (b₂.flatMap g) (Z₂.bindMarks g))) := fun h => by
    have := relisted_bindMarks h g
    rwa [← Closing.finish_bindMarks, ← Closing.finish_bindMarks] at this
  obtain ⟨h1, h2, h3, h4⟩ := relisted_unzip_slide hZ ne vs m a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key h1
    rwa [bindMarks_insertAt hZm, List.flatMap_cons, hself ha, hself hb, hb', hm'] at this
  · have := key h2
    rwa [bindMarks_insertAt hZm, List.flatMap_cons, hself ha, hself hb, hb', hm'] at this
  · have := key h3
    rwa [bindMarks_insertAt hZm, List.flatMap_append, List.flatMap_singleton, hself ha, hself hb,
      hb', hm'] at this
  · have := key h4
    rwa [bindMarks_insertAt hZm, List.flatMap_append, List.flatMap_singleton, hself ha, hself hb,
      hb', hm'] at this

/-! ### The copies of the crossings of a piece that is moved -/

/-- The name of the crossing of two copies of the strands at the crossing `c`; `i` says whether the
copy of the strand with the passage `WFoamB.pieceMark o c` is the far one, `j` says this for the
other strand. -/
def copyAt (o : Bool) (c : ℕ) (i j : Bool) : ℕ :=
  if o then copyName c i j else copyName c j i

theorem copyAt_div (o : Bool) (c : ℕ) (i j : Bool) : copyAt o c i j / 4 = c := by
  cases o <;> exact copyName_div _ _ _

theorem copyAt_inj {o : Bool} {c c' : ℕ} {i i' j j' : Bool} :
    copyAt o c i j = copyAt o c' i' j' ↔ c = c' ∧ i = i' ∧ j = j' := by
  cases o <;> simp [copyAt, copyName_inj, and_comm]

theorem copyAt_not (o : Bool) (c : ℕ) (i j : Bool) : copyAt (!o) c i j = copyAt o c j i := by
  cases o <;> rfl

theorem double_pieceMark (t : Bool) (w : List Mark) (far o : Bool) (c : ℕ) :
    double s t w far (pieceMark o c) = if pieceMark (!o) c ∈ w then
      [pieceMark o (copyAt o c far ((s c == t) == o)),
        pieceMark o (copyAt o c far !((s c == t) == o))]
      else [pieceMark o (copyAt o c far false)] := by
  cases o
  · show double s t w far (Mark.under c) = if Mark.over c ∈ w then _ else _
    cases h : s c == t <;> simp [double, h, copyAt] <;> rfl
  · show double s t w far (Mark.over c) = if Mark.under c ∈ w then _ else _
    cases h : s c == t <;> simp [double, h, copyAt] <;> rfl

theorem slidMark_swap (up : Bool) (c a b : ℕ) (q : Bool) :
    slidMark up c a b q = slidMark up c b a !q := by
  funext z
  cases q <;> rfl

theorem mem_flatMap_slidMark {up : Bool} {c a b : ℕ} {q : Bool} {w : List Mark} {z : Mark} :
    z ∈ w.flatMap (slidMark up c a b q) ↔
      (z = pieceMark up a ∨ z = pieceMark up b) ∧ pieceMark up c ∈ w ∨
        z ∈ w ∧ z ≠ legMark up c ∧ z ≠ pieceMark up c := by
  have h := (legMark_ne_pieceMark up c c).symm
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, hz⟩
    unfold slidMark pair at hz
    split_ifs at hz with h1 h2 h3
    · exact absurd hz List.not_mem_nil
    · exact Or.inl ⟨by simpa using hz, h2 ▸ hy⟩
    · exact Or.inl ⟨by simpa [or_comm] using hz, h2 ▸ hy⟩
    · obtain rfl := List.mem_singleton.1 hz
      exact Or.inr ⟨hy, h1, h2⟩
  · rintro (⟨hz, hc⟩ | ⟨hz, h1, h2⟩)
    · refine ⟨_, hc, ?_⟩
      unfold slidMark pair
      rw [if_neg h, if_pos rfl]
      cases q <;> simpa [or_comm] using hz
    · refine ⟨z, hz, ?_⟩
      unfold slidMark
      rw [if_neg h1, if_neg h2]
      exact List.mem_singleton_self z

/-- The exchange of the names of the copies of the crossing `c` with names of copies of `a` and
`b`: those at the copy `t` of the other strand with those of `a`, the others with those of `b`. -/
def moveCopies (o t : Bool) (c a b : ℕ) : Equiv.Perm ℕ :=
  ((Equiv.swap (copyAt o c false t) (copyAt o a false false)).trans
    (Equiv.swap (copyAt o c true t) (copyAt o a true false))).trans
  ((Equiv.swap (copyAt o c false !t) (copyAt o b false false)).trans
    (Equiv.swap (copyAt o c true !t) (copyAt o b true false)))

theorem moveCopies_copyAt {o t : Bool} {c a b : ℕ} (ha : c ≠ a) (hb : c ≠ b) (hab : a ≠ b)
    (i j : Bool) : moveCopies o t c a b (copyAt o c i j) =
      copyAt o (if j = t then a else b) i false := by
  cases i <;> cases j <;> cases t <;>
    simp [moveCopies, Equiv.swap_apply_def, copyAt_inj, ha, ha.symm, hb, hb.symm, hab]

theorem moveCopies_of_ne {o t : Bool} {c a b k : ℕ} (hc : k / 4 ≠ c) (ha : k / 4 ≠ a)
    (hb : k / 4 ≠ b) : moveCopies o t c a b k = k := by
  have h : ∀ {c i j}, k / 4 ≠ c → k ≠ copyAt o c i j := fun h e => h (by rw [e, copyAt_div])
  simp [moveCopies, Equiv.swap_apply_def, h hc, h ha, h hb]

theorem sgn_moveCopies {o t : Bool} {c a b : ℕ} (ha : s a = s c) (hb : s b = s c) (k : ℕ) :
    s (moveCopies o t c a b k / 4) = s (k / 4) := by
  have h : ∀ {x y : ℕ}, s (x / 4) = s (y / 4) → ∀ k, s (Equiv.swap x y k / 4) = s (k / 4) := by
    intro x y h k
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  unfold moveCopies
  simp only [Equiv.trans_apply]
  rw [h, h, h, h] <;> simp only [copyAt_div, ha, hb]

/-- The copies of a mark on a piece that crosses the unzipped edge next to one of its ends, and the
copies of what it becomes when the piece is moved across this end. -/
theorem double_slidMark {up t far : Bool} {c a b : ℕ} {w : List Mark} {y : Mark}
    (hc : legMark up c ∈ w) (hw : ∀ x ∈ y :: w, x.chord ≠ some a ∧ x.chord ≠ some b)
    (hab : a ≠ b) (hy : y ≠ legMark up c) :
    (double s t w far y).map (Mark.map (moveCopies up t c a b)) =
      (slidMark up c a b (s c == up) y).flatMap
        (double s t (w.flatMap (slidMark up c a b (s c == up))) far) := by
  have hl := chord_legMark up
  have hca : c ≠ a := fun e => (hw _ (List.mem_cons_of_mem _ hc)).1 (e ▸ hl c)
  have hcb : c ≠ b := fun e => (hw _ (List.mem_cons_of_mem _ hc)).2 (e ▸ hl c)
  have hlp : ∀ k k', legMark up k ≠ pieceMark up k' := fun k k' =>
    legMark_ne_pieceMark up k k'
  set w' := w.flatMap (slidMark up c a b (s c == up)) with hw'
  by_cases hy' : y = pieceMark up c
  · subst hy'
    have h1 : ∀ x, x = a ∨ x = b → pieceMark (!up) x ∉ w' := by
      intro x hx h
      rw [← legMark_eq, hw', mem_flatMap_slidMark] at h
      rcases h with ⟨h | h, -⟩ | ⟨h, -⟩
      · exact hlp _ _ h
      · exact hlp _ _ h
      · have := hw _ (List.mem_cons_of_mem _ h)
        rw [hl] at this
        rcases hx with rfl | rfl
        exacts [this.1 rfl, this.2 rfl]
    have h2 : slidMark up c a b (s c == up) (pieceMark up c) = pair up (s c == up) a b := by
      unfold slidMark
      rw [if_neg (hlp _ _).symm, if_pos rfl]
    rw [h2, double_pieceMark, ← legMark_eq, if_pos hc, List.map_cons, List.map_singleton,
      map_pieceMark, map_pieceMark, moveCopies_copyAt hca hcb hab, moveCopies_copyAt hca hcb hab]
    have h3 : ∀ x, x = a ∨ x = b → double s t w' far (pieceMark up x) =
        [pieceMark up (copyAt up x far false)] := fun x hx => by
      rw [double_pieceMark, if_neg (h1 x hx)]
    cases s c <;> cases up <;> cases t <;> simp [pair, h3]
  · have h1 : slidMark up c a b (s c == up) y = [y] := by
      unfold slidMark
      rw [if_neg hy, if_neg hy']
    have h2 : ∀ k, y.chord = some k → k ≠ c ∧ k ≠ a ∧ k ≠ b := fun k hk => by
      have := hw y List.mem_cons_self
      rw [hk] at this
      refine ⟨?_, fun e => this.1 (e ▸ rfl), fun e => this.2 (e ▸ rfl)⟩
      rintro rfl
      rcases y with (i | i) | ⟨⟩ <;> cases hk <;> cases up <;>
        first | exact hy rfl | exact hy' rfl
    have h3 : double s t w' far y = double s t w far y := double_congr fun k hk => by
      obtain ⟨k1, k2, k3⟩ := h2 k hk
      have key : ∀ z : Mark, z.chord = some k → (z ∈ w' ↔ z ∈ w) := fun z hz => by
        have hz' : ∀ {o i}, k ≠ i → z ≠ pieceMark o i := fun h e => h (by
          rw [e, chord_pieceMark] at hz
          exact (Option.some.inj hz).symm)
        rw [hw', mem_flatMap_slidMark, legMark_eq]
        simp [hz' k1, hz' k2, hz' k3]
      exact ⟨rfl, key _ rfl, key _ rfl⟩
    rw [h1, List.flatMap_singleton, h3]
    conv_rhs => rw [← List.map_id (double s t w far y)]
    refine List.map_congr_left fun z hz => ?_
    rcases z with (i | i) | ⟨⟩
    · obtain ⟨k1, k2, k3⟩ := h2 _ (chord_double hz rfl)
      exact congrArg Mark.over (moveCopies_of_ne k1 k2 k3)
    · obtain ⟨k1, k2, k3⟩ := h2 _ (chord_double hz rfl)
      exact congrArg Mark.under (moveCopies_of_ne k1 k2 k3)
    · rfl

/-- The copies of a passage on the unzipped edge next to one of its ends, and those of the passages
on the two other legs when the piece is moved across this end. -/
theorem double_legMark {up t : Bool} {c a b : ℕ} {w : List Mark}
    (hc : legMark up c ∈ w) (hw : ∀ x ∈ w, x.chord ≠ some a ∧ x.chord ≠ some b)
    (hab : a ≠ b) (ha : s a = s c) (hb : s b = s c) (far : Bool) :
    (double s t w far (legMark up c)).map (Mark.map (moveCopies up t c a b)) =
      double s t (w.flatMap (slidMark up c a b (s c == up))) false
        (legMark up (if far = t then a else b)) := by
  have hl := chord_legMark up
  have hca : c ≠ a := fun e => (hw _ hc).1 (e ▸ hl c)
  have hcb : c ≠ b := fun e => (hw _ hc).2 (e ▸ hl c)
  have hsx : s (if far = t then a else b) = s c := by split_ifs <;> assumption
  have hm : pieceMark up (if far = t then a else b) ∈
      w.flatMap (slidMark up c a b (s c == up)) ↔ pieceMark up c ∈ w := by
    rw [mem_flatMap_slidMark]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · have := hw _ h
        rw [chord_pieceMark] at this
        split_ifs at this
        exacts [absurd rfl this.1, absurd rfl this.2]
    · exact fun h => Or.inl ⟨by split_ifs <;> simp, h⟩
  rw [legMark_eq, legMark_eq, double_pieceMark, double_pieceMark, Bool.not_not, hsx]
  simp only [hm, copyAt_not]
  split_ifs <;> simp_all [map_pieceMark, moveCopies_copyAt]

/-- The unzip of a diagram in which a piece is moved across a vertex. -/
theorem unzipNamed_slid (hd : d.HasSkeleton) (hu : UnzipAt v v' d) {u : ℕ} {l : Leg}
    (h₁ : End.leg u (l + 1) ≠ End.leg v 0 ∧ End.leg u (l + 1) ≠ End.leg v' 0)
    (h₂ : End.leg u (l + 2) ≠ End.leg v 0 ∧ End.leg u (l + 2) ≠ End.leg v' 0)
    (up : Bool) (c a b : ℕ) (q : Bool) :
    let t := d.vertices.getD v true
    let w := (edgeWord v d).flatMap (slidMark up c a b q)
    unzipNamed s v v' (slid up u l c a b q d) =
      (unzipClosing v v' d.ends d.vertices).finish (unzipPre v v' (w.flatMap (double s t w t))
        (w.flatMap (double s t w !t)) (insertWord (End.leg u (l + 2))
          (double s t w false (legMark up b)) (insertWord (End.leg u (l + 1))
            (double s t w false (legMark up a)) (((edgeRest v d).bindMarks
              (slidMark up c a b q)).bindMarks (double s t w false))))) := by
  intro t w
  set D := d.bindMarks (slidMark up c a b q) with hD
  have key : ∀ {X : Diagram Bool} {ε : End} {m : Mark}, X.HasSkeleton → UnzipAt v v' X →
      ε ≠ End.leg v 0 ∧ ε ≠ End.leg v' 0 →
        edgeRest v (insertAt ε m X) = insertAt ε m (edgeRest v X) ∧
        edgeWord v (insertAt ε m X) = edgeWord v X := fun hX hXu h => by
    obtain ⟨w, hs, -⟩ := hXu.exists_word hX
    exact edgeRest_insertAt_of_ne hs h.1 h.2 _
  have hDs : D.HasSkeleton := hasSkeleton_bindMarks hd _
  have hDu : UnzipAt v v' D := hu.congr (sameShape_bindMarks _ d)
  obtain ⟨k1, k2⟩ := key (m := legMark up a) hDs hDu h₁
  obtain ⟨k3, k4⟩ := key (m := legMark up b)
    ((hasSkeleton_insertWord (End.leg u (l + 1)) [legMark up a] D).2 hDs)
    (hDu.congr (sameShape_insertAt _ (legMark up a) D)) h₂
  rw [insertWord_singleton] at k3 k4
  have e1 : edgeWord v (slid up u l c a b q d) = w :=
    k4.trans (k2.trans (edgeWord_bindMarks _ _ _))
  have e2 : edgeRest v (slid up u l c a b q d) = insertAt (End.leg u (l + 2)) (legMark up b)
      (insertAt (End.leg u (l + 1)) (legMark up a) ((edgeRest v d).bindMarks
        (slidMark up c a b q))) :=
    k3.trans (congrArg _ (k1.trans (congrArg _ (edgeRest_bindMarks _ _ _))))
  unfold unzipNamed
  rw [e1, e2]
  simp only [← insertWord_singleton, insertWord_bindMarks, List.flatMap_singleton]
  rfl

/-- The word of the unzipped edge with a mark next to one of its ends. -/
theorem edgeWord_of_nextTo (hd : d.HasSkeleton) (hu : UnzipAt v v' d) {x : Mark} :
    (NextTo x (End.leg v 0) d → ∃ w, edgeWord v d = x :: w) ∧
      (NextTo x (End.leg v' 0) d → ∃ w, edgeWord v d = w ++ [x]) := by
  obtain ⟨w, hs, hw⟩ := hu.exists_word hd
  have hm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have h0 : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hm, rfl⟩
  have h0' : End.leg v' 0 ∈ d.stops := List.mem_map.2 ⟨_, hm, rfl⟩
  rw [hw]
  constructor
  · rintro ⟨r, hr, ⟨h1, h2⟩ | ⟨h1, -⟩⟩
    · obtain rfl := List.inj_on_of_nodup_map hd.nodup_starts hr hm h1
      cases w with
      | nil => cases h2
      | cons y w => exact ⟨w, by rw [Option.some.inj h2]⟩
    · exact absurd (List.mem_map.2 ⟨r, hr, h1⟩) (hd.not_mem_stops h0)
  · rintro ⟨r, hr, ⟨h1, -⟩ | ⟨h1, h2⟩⟩
    · exact absurd h0' (hd.not_mem_stops (List.mem_map.2 ⟨r, hr, h1⟩))
    · obtain rfl := List.inj_on_of_nodup_map hd.nodup_stops hr hm h1
      obtain ⟨w, rfl⟩ := List.getLast?_eq_some_iff.1 h2
      exact ⟨w, rfl⟩

/-- The unzip of a diagram in which a piece crosses the unzipped edge next to one of its ends, with
the names that the crossings have after the piece is moved across this end. -/
theorem mapMarks_unzipNamed {up : Bool} {c a b : ℕ} (hn : d.marks.Nodup)
    (hc : legMark up c ∈ edgeWord v d) (ha : a ∉ names d) (hb : b ∉ names d) (hab : a ≠ b) :
    let t := d.vertices.getD v true
    let ρ := Mark.map (moveCopies up t c a b)
    let θ := slidMark up c a b (s c == up)
    (unzipNamed s v v' d).mapMarks ρ = (unzipClosing v v' d.ends d.vertices).finish (unzipPre v v'
      ((edgeWord v d).flatMap fun y => (double s t (edgeWord v d) t y).map ρ)
      ((edgeWord v d).flatMap fun y => (double s t (edgeWord v d) (!t) y).map ρ)
      (((edgeRest v d).bindMarks θ).bindMarks (double s t ((edgeWord v d).flatMap θ) false))) := by
  intro t ρ θ
  have hp := marks_perm_edge_rest v d
  have hfresh : ∀ x ∈ d.marks, x.chord ≠ some a ∧ x.chord ≠ some b := fun x hx =>
    ⟨fun h => ha (mem_names hx h), fun h => hb (mem_names hx h)⟩
  have hR : ((edgeRest v d).bindMarks (double s t (edgeWord v d) false)).bindMarks (fun x => [ρ x])
    =
      ((edgeRest v d).bindMarks θ).bindMarks (double s t ((edgeWord v d).flatMap θ) false) := by
    rw [ChordRel.bindMarks_bindMarks, ChordRel.bindMarks_bindMarks, bindMarks_eq_reword,
      bindMarks_eq_reword]
    refine reword_congr (fun w hw => List.flatMap_congr fun y hy => ?_) _
    have hy' := mem_marks_of_mem_words hw hy
    rw [← List.map_eq_flatMap]
    refine double_slidMark hc (fun x hx => hfresh x ?_) hab fun e => ?_
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [hp.symm.subset (List.mem_append_right _ hy'), mem_marks_of_mem_edgeWord hx]
    · exact (List.nodup_append.1 (hp.nodup_iff.1 hn)).2.2 _ hc _ hy' e.symm
  unfold unzipNamed
  rw [ChordRel.mapMarks_eq_bindMarks, ← Closing.finish_bindMarks, ← hR]
  simp only [List.map_eq_flatMap, ← List.flatMap_assoc]
  rfl

theorem edgeCut_bindMarks (h : EdgeCut v v' Z) (f : Mark → List Mark) :
    EdgeCut v v' (Z.bindMarks f) :=
  h.congr (by simp [starts, bindMarks, Function.comp_def])
    (by simp [stops, bindMarks, Function.comp_def])

theorem edgeCut_insertWord (h : EdgeCut v v' Z) (ε : End) (u : List Mark) :
    EdgeCut v v' (insertWord ε u Z) := by
  refine h.congr ?_ ?_
  · unfold starts insertWord setStrands
    rw [strands_mk, List.map_map]
    exact List.map_congr_left fun s _ => by simp only [Function.comp_apply]; split_ifs <;> rfl
  · unfold stops insertWord setStrands
    rw [strands_mk, List.map_map]
    exact List.map_congr_left fun s _ => by simp only [Function.comp_apply]; split_ifs <;> rfl

/-- A copy of the unzipped edge, which a piece crosses at `c`, with the names that the crossings
have after the piece is moved across an end of the edge. -/
theorem flatMap_double_legMark {up t far : Bool} {c a b : ℕ} {p r W : List Mark}
    (hW : W = p ++ legMark up c :: r) (hn : W.Nodup)
    (hf : ∀ x ∈ W, x.chord ≠ some a ∧ x.chord ≠ some b) (hab : a ≠ b) (ha : s a = s c)
    (hb : s b = s c) :
    let θ := slidMark up c a b (s c == up)
    let D := double s t (W.flatMap θ)
    W.flatMap (fun y => (double s t W far y).map (Mark.map (moveCopies up t c a b))) =
      (p.flatMap θ).flatMap (D far) ++ (D false (legMark up (if far = t then a else b)) ++
        (r.flatMap θ).flatMap (D far)) := by
  intro θ D
  have hc : legMark up c ∈ W := by simp [hW]
  have key : ∀ w : List Mark, w ⊆ W → legMark up c ∉ w →
      w.flatMap (fun y => (double s t W far y).map (Mark.map (moveCopies up t c a b))) =
        (w.flatMap θ).flatMap (D far) := fun w hw hcw => by
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun z hz => double_slidMark hc (fun z' hz' => hf z' ?_) hab
      fun e => hcw (e ▸ hz)
    exact (List.mem_cons.1 hz').elim (fun e => e ▸ hw hz) id
  have hn' := List.nodup_middle.1 (hW ▸ hn)
  rw [List.nodup_cons, List.mem_append, not_or] at hn'
  have hsplit : ∀ f : Mark → List Mark, W.flatMap f = p.flatMap f ++
      (f (legMark up c) ++ r.flatMap f) :=
    fun f => by rw [hW, List.flatMap_append, List.flatMap_cons]
  rw [hsplit, key p (by simp [hW]) hn'.1.1, key r (fun x hx => by simp [hW, hx]) hn'.1.2,
    double_legMark hc hf hab ha hb far]

/-- **The fourth move at the unzipped edge.** When a piece that crosses the unzipped edge next to
one of its ends is moved across this end, the unzip does not change, but for the names of the
crossings. -/
theorem leads_unzipNamed_stem (hd : d.HasSkeleton) (hn : d.marks.Nodup) (hwen : Mark.wen ∉ d.marks)
    (hu : UnzipAt v v' d) {u : ℕ} (huv : u = v ∨ u = v') {up : Bool} {c a b : ℕ}
    (hc : NextTo (legMark up c) (End.leg u 0) d) (ha : a ∉ names d) (hb : b ∉ names d)
    (hab : a ≠ b) (hsa : s a = s c) (hsb : s b = s c) :
    Leads (fun k => s (k / 4)) (unzipNamed s v v' d)
      (unzipNamed s v v' (slid up u 0 c a b ((s c == decide (u = v)) == up) d)) := by
  have hvv : v ≠ v' := hu.1.1
  have hcut : EdgeCut v v' (edgeRest v d) :=
    hu.edgeCut hd fun h => hwen (mem_marks_of_mem_edgeWord h)
  have hfresh : ∀ x ∈ edgeWord v d, x.chord ≠ some a ∧ x.chord ≠ some b := fun x hx =>
    ⟨fun h => ha (mem_names (mem_marks_of_mem_edgeWord hx) h),
      fun h => hb (mem_names (mem_marks_of_mem_edgeWord hx) h)⟩
  have hWn : (edgeWord v d).Nodup :=
    (List.nodup_append.1 ((marks_perm_edge_rest v d).nodup_iff.1 hn)).1
  have hne : ∀ {x y : ℕ} {i : Leg}, i ≠ 0 → End.leg x i ≠ End.leg y 0 :=
    fun hi h => hi (leg_inj.1 h).2
  have hslid := unzipNamed_slid (s := s) hd hu (u := u) (l := 0) ⟨hne (by decide), hne (by decide)⟩
    ⟨hne (by decide), hne (by decide)⟩ up c
  have hnil : ∀ x y q, slidMark up c x y q (legMark up c) = [] := fun x y q => if_pos rfl
  set t := d.vertices.getD v true with ht
  have hcut' : ∀ x y q, EdgeCut v v' (((edgeRest v d).bindMarks (slidMark up c x y q)).bindMarks
      (double s t ((edgeWord v d).flatMap (slidMark up c x y q)) false)) := fun x y q =>
    edgeCut_bindMarks (edgeCut_bindMarks hcut _) _
  rcases huv with rfl | rfl
  · obtain ⟨w, hw⟩ := (edgeWord_of_nextTo hd hu).1 hc
    have hq : ((s c == decide (u = u)) == up) = (s c == up) := by simp
    refine (leads_rename (Equiv.injective (moveCopies up t c a b)).injOn
      fun k _ => sgn_moveCopies hsa hsb k).trans (leads_of_relisted (relisted_symm ?_))
    have hw' : (edgeWord u d).flatMap (slidMark up c a b (s c == up)) =
        w.flatMap (slidMark up c a b (s c == up)) := by
      rw [hw, List.flatMap_cons, hnil, List.nil_append]
    have e := fun far => flatMap_double_legMark (t := t) (far := far) (p := [])
      hw hWn hfresh hab hsa hsb
    simp only [List.flatMap_nil, List.nil_append, ← hw'] at e
    rw [hq, hslid, mapMarks_unzipNamed hn (hw ▸ List.mem_cons_self) ha hb hab, e, e, if_pos rfl,
      if_neg (Bool.not_ne_self _)]
    exact relisted_trans (relisted_unzip_word (edgeCut_insertWord (hcut' a b _) _ _) _ _ _ _ _).2.1
      (relisted_unzip_word (hcut' a b _) _ _ _ _ _).1
  · obtain ⟨w, hw⟩ := (edgeWord_of_nextTo hd hu).2 hc
    have hq : slidMark up c a b ((s c == decide (u = v)) == up) =
        slidMark up c b a (s c == up) := by
      rw [slidMark_swap, decide_eq_false hvv.symm]
      congr 1
      cases s c <;> cases up <;> rfl
    refine (leads_rename (Equiv.injective (moveCopies up t c b a)).injOn
      fun k _ => sgn_moveCopies hsb hsa k).trans (leads_of_relisted (relisted_symm ?_))
    have hw' : (edgeWord v d).flatMap (slidMark up c b a (s c == up)) =
        w.flatMap (slidMark up c b a (s c == up)) := by
      rw [hw, List.flatMap_append, List.flatMap_singleton, hnil, List.append_nil]
    have e := fun far => flatMap_double_legMark (t := t) (far := far) (r := []) hw hWn
      (fun x hx => (hfresh x hx).symm) hab.symm hsb hsa
    simp only [List.flatMap_nil, List.append_nil, ← hw'] at e
    rw [hslid, hq, mapMarks_unzipNamed hn (hw ▸ by simp) hb ha hab.symm, e, e, if_pos rfl,
      if_neg (Bool.not_ne_self _)]
    exact relisted_trans (relisted_unzip_word (edgeCut_insertWord (hcut' b a _) _ _)
      _ _ _ _ _).2.2.2
      (relisted_unzip_word (hcut' b a _) _ _ _ _ _).2.2.1

/-- The unzip of a diagram with a mark next to a vertex that is no end of the unzipped edge. -/
theorem unzipNamed_insertAt (hd : d.HasSkeleton) (hwen : Mark.wen ∉ d.marks) (hu : UnzipAt v v' d)
    {u : ℕ} (huv : u ≠ v) (huv' : u ≠ v') (l : Leg) (x : Mark) :
    unzipNamed s v v' (insertAt (End.leg u l) x d) =
      insertWord (End.leg (shiftDown [v, v'] u) l)
        (double s (d.vertices.getD v true) (edgeWord v d) false x) (unzipNamed s v v' d) := by
  obtain ⟨w, hs, -⟩ := hu.exists_word hd
  have hne : ∀ l' : Leg, End.leg u l ≠ End.leg v l' ∧ End.leg u l ≠ End.leg v' l' := fun l' =>
    ⟨fun h => huv (leg_inj.1 h).1, fun h => huv' (leg_inj.1 h).1⟩
  obtain ⟨h1, h2⟩ := edgeRest_insertAt_of_ne hs (hne 0).1 (hne 0).2 x
  have hcut := edgeCut_bindMarks (hu.edgeCut hd fun h => hwen (mem_marks_of_mem_edgeWord h))
    (double s (d.vertices.getD v true) (edgeWord v d) false)
  have hpre : ∀ a b r (Z : Diagram Bool), unzipPre v v' a b (insertWord (End.leg u l) r Z) =
      insertWord (End.leg u l) r (unzipPre v v' a b Z) := fun a b r Z => by
    simp [unzipPre, insertWord, setStrands, (hne _).1.symm, (hne _).2.symm]
  obtain ⟨h3, h4⟩ := stays_unzipPre hcut hne d.ends d.vertices ((edgeWord v d).flatMap
    (double s (d.vertices.getD v true) (edgeWord v d) (d.vertices.getD v true)))
    ((edgeWord v d).flatMap
      (double s (d.vertices.getD v true) (edgeWord v d) !(d.vertices.getD v true)))
  have h5 := finish_insertWord (ready_unzipPre hcut d.ends d.vertices _ _) h3 h4
    (double s (d.vertices.getD v true) (edgeWord v d) false x)
  rw [← hpre] at h5
  refine Eq.trans ?_ h5
  have h6 : ∀ f : Mark → List Mark, (insertAt (End.leg u l) x (edgeRest v d)).bindMarks f =
      insertWord (End.leg u l) (f x) ((edgeRest v d).bindMarks f) := fun f => by
    rw [← insertWord_singleton, insertWord_bindMarks, List.flatMap_singleton]
  unfold unzipNamed
  simp only [h1, h2, h6]
  rfl

/-- The unzip of a diagram with its marks replaced by words. -/
theorem unzipNamed_bindMarks {θ ψ : Mark → List Mark}
    (h : ∀ far, ∀ y ∈ d.marks, (far = true → y ∈ edgeWord v d) →
      (θ y).flatMap (double s (d.vertices.getD v true) ((edgeWord v d).flatMap θ) far) =
        (double s (d.vertices.getD v true) (edgeWord v d) far y).flatMap ψ) :
    unzipNamed s v v' (d.bindMarks θ) = (unzipNamed s v v' d).bindMarks ψ := by
  unfold unzipNamed
  rw [← Closing.finish_bindMarks, edgeWord_bindMarks, edgeRest_bindMarks]
  refine congrArg (unzipClosing v v' d.ends d.vertices).finish ?_
  have h1 : ∀ far, ((edgeWord v d).flatMap θ).flatMap
      (double s (d.vertices.getD v true) ((edgeWord v d).flatMap θ) far) =
        ((edgeWord v d).flatMap (double s (d.vertices.getD v true) (edgeWord v d) far)).flatMap ψ :=
    fun far => by
      rw [List.flatMap_assoc, List.flatMap_assoc]
      exact List.flatMap_congr fun y hy => h far y (mem_marks_of_mem_edgeWord hy) fun _ => hy
  have h2 : ((edgeRest v d).bindMarks θ).bindMarks
      (double s (d.vertices.getD v true) ((edgeWord v d).flatMap θ) false) =
        ((edgeRest v d).bindMarks
          (double s (d.vertices.getD v true) (edgeWord v d) false)).bindMarks
          ψ := by
    rw [ChordRel.bindMarks_bindMarks, ChordRel.bindMarks_bindMarks, bindMarks_eq_reword,
      bindMarks_eq_reword]
    exact reword_congr (fun w hw => List.flatMap_congr fun y hy => h false y
      (mem_marks_of_mem_edgeRest (mem_marks_of_mem_words hw hy)) (by simp)) _
  show unzipPre v v' (((edgeWord v d).flatMap θ).flatMap (double s (d.vertices.getD v true)
    ((edgeWord v d).flatMap θ) _)) (((edgeWord v d).flatMap θ).flatMap (double s
      (d.vertices.getD v true) ((edgeWord v d).flatMap θ) _))
        (((edgeRest v d).bindMarks θ).bindMarks
        (double s (d.vertices.getD v true) ((edgeWord v d).flatMap θ) false)) = _
  rw [h1, h1, h2]
  rfl

/-- The fourth move for a crossing next to a vertex that is given as a mark put there. -/
theorem leads_slide_insertAt {up : Bool} {u : ℕ} {l : Leg} {c a b : ℕ} {q : Bool}
    {away : Leg → Bool} (hu : u < d.vertices.length)
    (hl : ∃ r ∈ d.strands, r.1 = End.leg u l ∨ r.2.2 = End.leg u l)
    (ha : a ∉ names d) (hb : b ∉ names d) (hca : a ≠ c) (hcb : b ≠ c)
    (hab : a ≠ b) (haway : ∀ k, away k = (d.strandFrom (End.leg u k)).isSome)
    (hsa : s a = if away l != away (l + 1) then s c else !s c)
    (hsb : s b = if away l != away (l + 2) then s c else !s c)
    (hq : q = ((s c == away l) == up)) :
    Leads s (insertAt (End.leg u l) (legMark up c) d) (insertAt (End.leg u (l + 2)) (legMark up b)
      (insertAt (End.leg u (l + 1)) (legMark up a) (d.bindMarks (slidMark up c a b q)))) := by
  have hn : ∀ {k}, k ∉ names d → k ≠ c → k ∉ names (insertAt (End.leg u l) (legMark up c) d) := by
    intro k hk hkc h
    have key : ∀ x : Mark, x.chord = some k → x ∉ (insertAt (End.leg u l) (legMark up c) d).marks :=
      fun x hx hm => (eq_or_mem_of_mem_insertAt hm).elim
        (fun e : x = legMark up c => hkc (Option.some.inj (hx.symm.trans (e ▸ chord_legMark up c))))
        fun h => hk (mem_names h hx)
    exact h.elim (key _ rfl) (key _ rfl)
  have h := leads_slide (s := s) (d := insertAt (End.leg u l) (legMark up c) d) (away := away)
    (l := l) (up := up) hu (nextTo_insertAt hl) (hn ha hca) (hn hb hcb) hab
    (fun k => (haway k).trans (Bool.eq_iff_iff.2 (by
      rw [strandFrom_isSome_iff, strandFrom_isSome_iff, starts_insertAt_eq]))) hsa hsb hq
  have e : (insertAt (End.leg u l) (legMark up c) d).bindMarks (slidMark up c a b q) =
      d.bindMarks (slidMark up c a b q) := by
    rw [← insertWord_singleton, insertWord_bindMarks, List.flatMap_singleton,
      show slidMark up c a b q (legMark up c) = [] from if_pos rfl, insertWord_nil]
  rw [← e]
  exact h

/-- A closing step keeps the edges that start or stop at an end that stays. -/
theorem mem_starts_finish {P : Closing} (hd : P.Ready d) {ε : End} (hε : P.Stays ε d) :
    (P.ren ε ∈ (P.finish d).starts ↔ ε ∈ d.starts) ∧
      (P.ren ε ∈ (P.finish d).stops ↔ ε ∈ d.stops) := by
  have hmem := mem_foldr_fuse hd.2.2.1 hd.1 hd.2.1 hd.2.2.2
  have h1 : (P.finish d).starts = (P.fused.foldr Diagram.fuse d).starts.map P.ren :=
    starts_mapEnds _ _
  have h2 : (P.finish d).stops = (P.fused.foldr Diagram.fuse d).stops.map P.ren :=
    stops_mapEnds _ _
  rw [h1, h2, List.mem_map, List.mem_map]
  refine ⟨⟨?_, fun h => ⟨ε, (hmem ε).1.2 ⟨h, hε.1⟩, rfl⟩⟩, ?_,
    fun h => ⟨ε, (hmem ε).2.2 ⟨h, hε.1⟩, rfl⟩⟩
  · rintro ⟨x, hx, hxe⟩
    obtain ⟨hx, hxf⟩ := (hmem x).1.1 hx
    exact hε.2 x (List.mem_append_left _ hx) hxf hxe ▸ hx
  · rintro ⟨x, hx, hxe⟩
    obtain ⟨hx, hxf⟩ := (hmem x).2.1 hx
    exact hε.2 x (List.mem_append_right _ hx) hxf hxe ▸ hx

/-- The edges at a vertex that is no end of the unzipped edge, after the unzip. -/
theorem ends_unzipNamed (hd : d.HasSkeleton) (hwen : Mark.wen ∉ d.marks) (hu : UnzipAt v v' d)
    {u : ℕ} (huv : u ≠ v) (huv' : u ≠ v') (l : Leg) :
    (End.leg (shiftDown [v, v'] u) l ∈ (unzipNamed s v v' d).starts ↔ End.leg u l ∈ d.starts) ∧
      (End.leg (shiftDown [v, v'] u) l ∈ (unzipNamed s v v' d).stops ↔ End.leg u l ∈ d.stops) := by
  obtain ⟨w, hs, -⟩ := hu.exists_word hd
  have hne : ∀ l' : Leg, End.leg u l ≠ End.leg v l' ∧ End.leg u l ≠ End.leg v' l' := fun l' =>
    ⟨fun h => huv (leg_inj.1 h).1, fun h => huv' (leg_inj.1 h).1⟩
  have hcut := edgeCut_bindMarks (hu.edgeCut hd fun h => hwen (mem_marks_of_mem_edgeWord h))
    (double s (d.vertices.getD v true) (edgeWord v d) false)
  have h1 := mem_starts_finish (ready_unzipPre hcut d.ends d.vertices ((edgeWord v d).flatMap
    (double s (d.vertices.getD v true) (edgeWord v d) (d.vertices.getD v true)))
    ((edgeWord v d).flatMap (double s (d.vertices.getD v true) (edgeWord v d)
      !(d.vertices.getD v true)))) (stays_unzipPre hcut hne d.ends d.vertices _ _).1
  have hR : edgeRest v d = d.setStrands (d.strands.erase (End.leg v 0, w, End.leg v' 0)) := by
    unfold edgeRest
    rw [hs]
  have hm := mem_erase_ends hd (List.mem_of_find?_eq_some hs) (End.leg u l)
  refine ⟨h1.1.trans ?_, h1.2.trans ?_⟩
  · simp only [unzipPre, starts, setStrands, strands_mk, List.map_cons, List.mem_cons, (hne _).1,
      false_or]
    refine Iff.trans ?_ (hm.1.trans (and_iff_left (hne 0).1))
    rw [hR]
    simp [bindMarks, Function.comp_def, setStrands]
  · simp only [unzipPre, stops, setStrands, strands_mk, List.map_cons, List.mem_cons, (hne _).2,
      false_or]
    refine Iff.trans ?_ (hm.2.trans (and_iff_left (hne 0).2))
    rw [hR]
    simp [bindMarks, Function.comp_def, setStrands]

/-- Two marks on an edge next to one of its ends. -/
theorem insertWord_pair {ε : End} {a : Bool} (h : StartsAt d ε a) (F : Bool → Mark) (j : Bool) :
    insertWord ε [F j, F !j] d = insertAt ε (F (j == a)) (insertAt ε (F !(j == a)) d) := by
  have := insertWord_insertWord h [F !(j == a)] [F (j == a)]
  cases a <;> cases j <;> exact this.symm

/-- The unzip of a diagram in which a piece of an edge gets two crossings for one. -/
theorem unzipNamed_slidMark {up q : Bool} {c a b : ℕ} {ψ : Mark → List Mark}
    (hc : legMark up c ∉ d.marks) (ha : a ∉ names d) (hb : b ∉ names d)
    (h₁ : ∀ far, (far = true → pieceMark up c ∈ edgeWord v d) →
      ψ (pieceMark up (copyAt up c far false)) =
        pair up q (copyAt up a far false) (copyAt up b far false))
    (h₂ : ∀ z : Mark, (∀ k, z.chord = some k → k / 4 ≠ c) → ψ z = [z]) :
    unzipNamed s v v' (d.bindMarks (slidMark up c a b q)) = (unzipNamed s v v' d).bindMarks ψ := by
  have hl := chord_legMark up
  have hL : ∀ x, x ∉ names d → legMark up x ∉ (edgeWord v d).flatMap (slidMark up c a b q) := by
    intro x hx h
    rcases mem_flatMap_slidMark.1 h with ⟨h | h, -⟩ | ⟨h, -⟩
    · exact legMark_ne_pieceMark _ _ _ h
    · exact legMark_ne_pieceMark _ _ _ h
    · exact hx (mem_names (mem_marks_of_mem_edgeWord h) (hl x))
  refine unzipNamed_bindMarks fun far y hy hfar => ?_
  have hyc : y ≠ legMark up c := fun e => hc (e ▸ hy)
  by_cases hy' : y = pieceMark up c
  · subst hy'
    have e : slidMark up c a b q (pieceMark up c) = pair up q a b :=
      (if_neg (legMark_ne_pieceMark _ _ _).symm).trans (if_pos rfl)
    rw [e, double_pieceMark, ← legMark_eq, if_neg fun h => hc (mem_marks_of_mem_edgeWord h),
      List.flatMap_singleton, h₁ far hfar]
    unfold pair
    split_ifs <;> simp only [List.flatMap_cons, List.flatMap_nil, double_pieceMark, ← legMark_eq,
      if_neg (hL a ha), if_neg (hL b hb), List.append_nil, List.cons_append, List.nil_append]
  · have e : slidMark up c a b q y = [y] := (if_neg hyc).trans (if_neg hy')
    have hyk : ∀ k, y.chord = some k → k ≠ c := by
      rintro k hk rfl
      rcases y with (i | i) | ⟨⟩ <;> cases hk <;> cases up <;>
        first | exact hyc rfl | exact hy' rfl
    rw [e, List.flatMap_singleton]
    refine Eq.trans (double_congr fun k hk => ?_) ((List.flatMap_singleton' _).symm.trans
      (List.flatMap_congr fun z hz => (h₂ z fun k hk => hyk _ (chord_double hz hk)).symm))
    have hkn : k ∈ names d := mem_names hy hk
    have key : ∀ z : Mark, z.chord = some k → (z ∈ (edgeWord v d).flatMap (slidMark up c a b q) ↔
        z ∈ edgeWord v d) := fun z hz => by
      have hz' : ∀ {o i}, k ≠ i → z ≠ pieceMark o i := fun h e => h (by
        rw [e, chord_pieceMark] at hz
        exact (Option.some.inj hz).symm)
      rw [mem_flatMap_slidMark, legMark_eq]
      simp [hz' (hyk k hk), hz' (show k ≠ a from fun e => ha (e ▸ hkn)),
        hz' (show k ≠ b from fun e => hb (e ▸ hkn))]
    exact ⟨rfl, key _ rfl, key _ rfl⟩

/-- The copies of a passage on an edge that is not unzipped. -/
theorem double_leg (t : Bool) (w : List Mark) (up : Bool) (c : ℕ) :
    double s t w false (legMark up c) = if pieceMark up c ∈ w then
      [legMark up (copyAt up c ((s c == t) == !up) false),
        legMark up (copyAt up c (!((s c == t) == !up)) false)]
      else [legMark up (copyAt up c false false)] := by
  simp only [legMark_eq, double_pieceMark, copyAt_not, Bool.not_not]

theorem names_insertAt {ε : End} {x : Mark} {k : ℕ} (h : k ∈ names (insertAt ε x d)) :
    x.chord = some k ∨ k ∈ names d := by
  have key : ∀ y : Mark, y.chord = some k → y ∈ (insertAt ε x d).marks →
      x.chord = some k ∨ k ∈ names d := fun y hy hm =>
    (eq_or_mem_of_mem_insertAt hm).imp (fun e : y = x => e ▸ hy)
      fun h => mem_names h hy
  exact h.elim (key _ rfl) (key _ rfl)

theorem names_slidMark {up q : Bool} {c a b k : ℕ}
    (h : k ∈ names (d.bindMarks (slidMark up c a b q))) : k = a ∨ k = b ∨ k ∈ names d := by
  have key : ∀ y : Mark, y.chord = some k → y ∈ (d.bindMarks (slidMark up c a b q)).marks →
      k = a ∨ k = b ∨ k ∈ names d := fun y hy hm => by
    rw [marks_bindMarks, mem_flatMap_slidMark] at hm
    rcases hm with ⟨rfl | rfl, -⟩ | ⟨h, -⟩
    · rw [chord_pieceMark] at hy
      exact Or.inl (Option.some.inj hy).symm
    · rw [chord_pieceMark] at hy
      exact Or.inr (Or.inl (Option.some.inj hy).symm)
    · exact Or.inr (Or.inr (mem_names h hy))
  exact h.elim (key _ rfl) (key _ rfl)

/-- The fourth move at two crossings next to a vertex, one after the other. -/
theorem leads_slide_pair {up : Bool} {u : ℕ} {l : Leg} {c c' a a' b b' : ℕ} {q : Bool}
    {away : Leg → Bool} (hu : u < d.vertices.length)
    (hl : ∃ r ∈ d.strands, r.1 = End.leg u l ∨ r.2.2 = End.leg u l)
    (hn : ∀ k ∈ [a, a', b, b'], k ∉ names d) (hne : [c, c', a, a', b, b'].Nodup)
    (haway : ∀ k, away k = (d.strandFrom (End.leg u k)).isSome)
    (hsa : s a = if away l != away (l + 1) then s c else !s c)
    (hsb : s b = if away l != away (l + 2) then s c else !s c)
    (hq : q = ((s c == away l) == up)) (hc : s c' = s c) (ha : s a' = s a) (hb : s b' = s b) :
    Leads s (insertAt (End.leg u l) (legMark up c) (insertAt (End.leg u l) (legMark up c') d))
      (insertAt (End.leg u (l + 2)) (legMark up b') (insertAt (End.leg u (l + 2)) (legMark up b)
        (insertAt (End.leg u (l + 1)) (legMark up a') (insertAt (End.leg u (l + 1)) (legMark up a)
          ((d.bindMarks (slidMark up c a b q)).bindMarks (slidMark up c' a' b' q)))))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hne hn
  obtain ⟨⟨hcc, hca, hca', hcb, hcb'⟩, ⟨hc'a, hc'a', hc'b, hc'b'⟩, ⟨haa', hab, hab'⟩,
    ⟨ha'b, ha'b'⟩, hbb'⟩ := hne
  have hl' : ∀ {x : Mark} {X : Diagram Bool} {ε : End},
      (∃ r ∈ X.strands, r.1 = End.leg u l ∨ r.2.2 = End.leg u l) →
        ∃ r ∈ (insertAt ε x X).strands, r.1 = End.leg u l ∨ r.2.2 = End.leg u l := by
    rintro x X ε ⟨r, hr, h⟩
    refine ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, ?_⟩
    split_ifs <;> exact h
  have hlm := chord_legMark up
  have hins : ∀ {k j ε} {X : Diagram Bool}, k ∉ names X → j ≠ k →
      k ∉ names (insertAt ε (legMark up j) X) := fun h h' hk =>
    (names_insertAt hk).elim (fun e => h' (Option.some.inj ((hlm _).symm.trans e))) h
  have haw : ∀ {x : Mark} {X : Diagram Bool} {ε : End},
      (∀ k, away k = (X.strandFrom (End.leg u k)).isSome) →
        ∀ k, away k = ((insertAt ε x X).strandFrom (End.leg u k)).isSome := fun h k => by
    rw [h, Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff, starts_insertAt_eq]
  have hleg : ∀ l : Leg, l ≠ l + 1 ∧ l ≠ l + 2 ∧ l + 1 ≠ l + 2 := by decide
  have hne : ∀ {i j : Leg}, i ≠ j → End.leg u i ≠ End.leg u j := fun h e => h (leg_inj.1 e).2
  have hcomm : ∀ {i j : Leg} {x y : Mark} {X : Diagram Bool}, i ≠ j →
      insertAt (End.leg u i) x (insertAt (End.leg u j) y X) =
        insertAt (End.leg u j) y (insertAt (End.leg u i) x X) := fun h =>
    insertWord_comm (hne h) [_] [_] _
  have hbind : ∀ {x y z j q' ε} {X : Diagram Bool}, j ≠ x →
      (insertAt ε (legMark up j) X).bindMarks (slidMark up x y z q') =
        insertAt ε (legMark up j) (X.bindMarks (slidMark up x y z q')) :=
          fun {x y z j q' ε X} h => by
    rw [← insertWord_singleton, insertWord_bindMarks, List.flatMap_singleton,
      show slidMark up x y z q' (legMark up j) = [legMark up j] from
        (if_neg fun e => h (Option.some.inj
          ((hlm _).symm.trans ((congrArg Mark.chord e).trans (hlm _))))).trans
          (if_neg (legMark_ne_pieceMark _ _ _))]
    rfl
  have hσ : ∀ {k}, k ∉ names d → k ≠ a → k ≠ b → k ∉ names (d.bindMarks (slidMark up c a b q)) :=
    fun h h' h'' hk => (names_slidMark hk).elim h' fun hk => hk.elim h'' h
  have h1 := leads_slide_insertAt (s := s) (d := insertAt (End.leg u l) (legMark up c') d) (q := q)
    (up := up) hu (hl' hl) (hins (hn a (by simp)) hc'a) (hins (hn b (by simp)) hc'b)
      (Ne.symm hca) (Ne.symm hcb) hab
    (haw haway) hsa hsb hq
  have h2 := leads_slide_insertAt (s := s) (d := insertAt (End.leg u (l + 2)) (legMark up b)
    (insertAt (End.leg u (l + 1)) (legMark up a) (d.bindMarks (slidMark up c a b q)))) (q := q)
    (up := up) (c := c') (a := a') (b := b') hu
    (hl' (hl' (hl.elim fun r hr => ⟨_, List.mem_map_of_mem hr.1, hr.2⟩)))
    (hins (hins (hσ (hn a' (by simp)) (Ne.symm haa') ha'b) haa') (Ne.symm ha'b))
    (hins (hins (hσ (hn b' (by simp)) (Ne.symm hab') (Ne.symm hbb')) hab') hbb')
      (Ne.symm hc'a') (Ne.symm hc'b')
    ha'b' (haw (haw fun k => by rw [haway, strandFrom_bindMarks, Option.isSome_map]))
    (by rw [ha, hc, hsa]) (by rw [hb, hc, hsb]) (by rw [hc, hq])
  rw [hbind (Ne.symm hcc), hcomm (hleg l).1.symm, hcomm (hleg l).2.1.symm] at h1
  rw [hbind (Ne.symm hc'b), hbind (Ne.symm hc'a), hcomm (hleg l).2.2] at h2
  exact h1.trans h2

/-- The unzip of a diagram with two marks next to a vertex that is no end of the unzipped edge. -/
theorem unzipNamed_insertAt_insertAt (hd : d.HasSkeleton) (hwen : Mark.wen ∉ d.marks)
    (hu : UnzipAt v v' d) {u : ℕ} (huv : u ≠ v) (huv' : u ≠ v') (i j : Leg) {x y : Mark}
    (hy : y ≠ Mark.wen) :
    unzipNamed s v v' (insertAt (End.leg u i) x (insertAt (End.leg u j) y d)) =
      insertWord (End.leg (shiftDown [v, v'] u) i)
        (double s (d.vertices.getD v true) (edgeWord v d) false x)
        (insertWord (End.leg (shiftDown [v, v'] u) j)
          (double s (d.vertices.getD v true) (edgeWord v d) false y) (unzipNamed s v v' d)) := by
  obtain ⟨w, hs, -⟩ := hu.exists_word hd
  have h1 := (edgeRest_insertAt_of_ne hs (ε := End.leg u j) (fun h => huv (leg_inj.1 h).1)
    (fun h => huv' (leg_inj.1 h).1) y).2
  rw [← unzipNamed_insertAt hd hwen hu huv huv' j y, ← h1]
  exact unzipNamed_insertAt ((hasSkeleton_insertWord (End.leg u j) [y] d).2 hd)
    (fun h => (eq_or_mem_of_mem_insertAt h).elim hy.symm hwen)
    (hu.congr (sameShape_insertAt (End.leg u j) y d)) huv huv' i x

/-- **The fourth move away from the unzipped edge.** -/
theorem leads_unzipNamed_away (hd : d.Valid) (hwen : Mark.wen ∉ d.marks) (hu : UnzipAt v v' d)
    {u : ℕ} (huv : u ≠ v) (huv' : u ≠ v') (hul : u < d.vertices.length) {up q : Bool} {l : Leg}
    {c a b : ℕ} {away : Leg → Bool} (hc : NextTo (legMark up c) (End.leg u l) d)
    (ha : a ∉ names d) (hb : b ∉ names d) (hab : a ≠ b)
    (haway : ∀ k, away k = (d.strandFrom (End.leg u k)).isSome)
    (hsa : s a = if away l != away (l + 1) then s c else !s c)
    (hsb : s b = if away l != away (l + 2) then s c else !s c)
    (hq : q = ((s c == away l) == up)) :
    Leads (fun k => s (k / 4)) (unzipNamed s v v' d)
      (unzipNamed s v v' (slid up u l c a b q d)) := by
  have hlw : legMark up c ≠ Mark.wen := fun h =>
    nomatch (chord_legMark up c).symm.trans (congrArg _ h)
  have hins := ArrowSpace.insertAt_bindMarks_of_nextTo hd hlw hc
  set d₀ := d.bindMarks fun e => if e = legMark up c then [] else [e] with hd₀
  have hm₀ : ∀ x ∈ d₀.marks, x ∈ d.marks ∧ x ≠ legMark up c := fun x hx => by
    rw [hd₀, marks_bindMarks] at hx
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx
    split_ifs at hxy with h
    · exact absurd hxy List.not_mem_nil
    · obtain rfl := List.mem_singleton.1 hxy
      exact ⟨hy, h⟩
  have hn₀ : ∀ {k}, k ∉ names d → k ∉ names d₀ := fun hk h =>
    hk (h.imp (fun h => (hm₀ _ h).1) fun h => (hm₀ _ h).1)
  have hs₀ : d₀.HasSkeleton := hasSkeleton_bindMarks hd.1 _
  have hu₀ : UnzipAt v v' d₀ := hu.congr (sameShape_bindMarks _ d)
  have hw₀ : Mark.wen ∉ d₀.marks := fun h => hwen (hm₀ _ h).1
  set θ := slidMark up c a b q with hθ
  have hdθ : d.bindMarks θ = d₀.bindMarks θ := by
    conv_lhs => rw [← hins]
    rw [← insertWord_singleton, insertWord_bindMarks, List.flatMap_singleton,
      show θ (legMark up c) = [] from if_pos rfl, insertWord_nil]
  set t := d.vertices.getD v true with ht
  set u' := shiftDown [v, v'] u with hu'
  set U := unzipNamed s v v' d₀ with hU
  set W := edgeWord v d₀ with hW
  -- the legs of the vertex
  have hends := fun k => ends_unzipNamed (s := s) hs₀ hw₀ hu₀ huv huv' k
  have hst₀ : ∀ e, e ∈ d₀.starts ↔ e ∈ d.starts :=
    fun e => by simp [hd₀, starts, bindMarks, Function.comp_def]
  have hsp₀ : ∀ e, e ∈ d₀.stops ↔ e ∈ d.stops :=
    fun e => by simp [hd₀, stops, bindMarks, Function.comp_def]
  have haway' : ∀ k, away k = (U.strandFrom (End.leg u' k)).isSome := fun k => by
    rw [haway, Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff, (hends k).1, hst₀]
  have hstart : ∀ k, StartsAt U (End.leg u' k) (away k) := fun k r hr => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [haway', strandFrom_isSome_iff]
      exact List.mem_map.2 ⟨r, hr, h⟩
    · have h1 := (hends k).2.1 (List.mem_map.2 ⟨r, hr, h⟩)
      rw [haway, Bool.eq_false_iff, Ne, strandFrom_isSome_iff]
      exact fun h2 => HasSkeleton.not_mem_stops hd.1 h2 ((hsp₀ _).1 h1)
  have hleg : ∃ r ∈ U.strands, r.1 = End.leg u' l ∨ r.2.2 = End.leg u' l := by
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 (mem_strandEnds_leg hd.1 hul l)
    have h' : End.leg u l ∈ d.starts ∨ End.leg u l ∈ d.stops := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.imp (fun h => List.mem_map.2 ⟨r, hr, h.symm⟩) fun h => List.mem_map.2 ⟨r, hr, h.symm⟩
    rcases h' with h | h
    · obtain ⟨r, hr, h⟩ := List.mem_map.1 ((hends l).1.2 ((hst₀ _).2 h))
      exact ⟨r, hr, Or.inl h⟩
    · obtain ⟨r, hr, h⟩ := List.mem_map.1 ((hends l).2.2 ((hsp₀ _).2 h))
      exact ⟨r, hr, Or.inr h⟩
  have hvert : u' < U.vertices.length := by
    obtain ⟨w, hs, -⟩ := hu.exists_word hd.1
    have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
    have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.1.mem_iff.1
      (mem_strandEnds_of_mem_starts (List.mem_map.2 ⟨_, hsm, rfl⟩)))
    have hv' : v' < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.1.mem_iff.1
      (mem_strandEnds_of_mem_stops (List.mem_map.2 ⟨_, hsm, rfl⟩)))
    have h1 := shiftDown_pair_lt hv hv' hul hu.1.1 huv huv'
    have h2 : U.vertices.length = d.vertices.length - 2 := by
      show ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v')).length = _
      have := hu.1.1
      rw [List.length_eraseIdx, List.length_eraseIdx]
      split_ifs <;> omega
    omega
  -- the copies of the crossings
  have hcn : c ∈ names d := by
    obtain ⟨r, hr, h⟩ := hc
    refine mem_names (mem_marks_of_mem_words (List.mem_append_left _ (List.mem_map_of_mem hr)) ?_)
      (chord_legMark up c)
    exact h.elim (fun h => List.mem_of_mem_head? h.2) fun h => List.mem_of_getLast? h.2
  have hnU : ∀ {x i}, x ∉ names d → copyAt up x i false ∉ names U := fun {x i} hx h => by
    have := names_unzipNamed h
    rw [copyAt_div] at this
    exact hn₀ hx this
  have hca : c ≠ a := fun e => ha (e ▸ hcn)
  have hcb : c ≠ b := fun e => hb (e ▸ hcn)
  have e₁ : unzipNamed s v v' d =
      insertWord (End.leg u' l) (double s t W false (legMark up c)) U := by
    conv_lhs => rw [← hins]
    exact unzipNamed_insertAt hs₀ hw₀ hu₀ huv huv' l _
  have e₂ : unzipNamed s v v' (slid up u l c a b q d) =
      insertWord (End.leg u' (l + 2)) (double s t (W.flatMap θ) false (legMark up b))
        (insertWord (End.leg u' (l + 1)) (double s t (W.flatMap θ) false (legMark up a))
          (unzipNamed s v v' (d₀.bindMarks θ))) := by
    have hsθ : (d₀.bindMarks θ).HasSkeleton := hasSkeleton_bindMarks hs₀ _
    have huθ : UnzipAt v v' (d₀.bindMarks θ) := hu₀.congr (sameShape_bindMarks _ d₀)
    have hwθ : Mark.wen ∉ (d₀.bindMarks θ).marks := by
      rw [marks_bindMarks, mem_flatMap_slidMark]
      rintro (⟨h | h, -⟩ | ⟨h, -⟩)
      · exact nomatch (congrArg Mark.chord h).trans (chord_pieceMark up a)
      · exact nomatch (congrArg Mark.chord h).trans (chord_pieceMark up b)
      · exact hw₀ h
    have h := unzipNamed_insertAt_insertAt (s := s) hsθ hwθ huθ huv huv' (l + 2) (l + 1)
      (x := legMark up b) (y := legMark up a)
      fun h => nomatch (chord_legMark up a).symm.trans (congrArg _ h)
    rw [edgeWord_bindMarks, ← hdθ] at h
    rw [← hdθ]
    exact h
  have hψ := fun ψ h₁ h₂ => unzipNamed_slidMark (s := s) (v := v) (v' := v') (q := q) (ψ := ψ)
    (fun h => (hm₀ _ h).2 rfl) (hn₀ ha) (hn₀ hb) h₁ h₂
  have hWa : ∀ x, x = a ∨ x = b → (pieceMark up x ∈ W.flatMap θ ↔ pieceMark up c ∈ W) := by
    intro x hx
    rw [hθ, mem_flatMap_slidMark]
    refine ⟨fun h => h.elim And.right fun h => absurd (mem_names
      (hm₀ _ (mem_marks_of_mem_edgeWord h.1)).1 (chord_pieceMark up x))
        (by rcases hx with rfl | rfl <;> assumption),
      fun h => Or.inl ⟨hx.imp (congrArg _) (congrArg _), h⟩⟩
  have hσ : ∀ {i z}, (∀ k, z.chord = some k → k / 4 ≠ c) → slidMark up (copyAt up c i false)
      (copyAt up a i false) (copyAt up b i false) q z = [z] := fun {i z} h =>
    (if_neg fun e => h _ ((congrArg _ e).trans (chord_legMark _ _)) (copyAt_div _ _ _ _)).trans
      (if_neg fun e => h _ ((congrArg _ e).trans (chord_pieceMark _ _)) (copyAt_div _ _ _ _))
  have hσ' : ∀ i j, slidMark up (copyAt up c i false) (copyAt up a i false) (copyAt up b i false) q
      (pieceMark up (copyAt up c j false)) =
        if i = j then pair up q (copyAt up a i false) (copyAt up b i false)
        else [pieceMark up (copyAt up c j false)] := fun i j => by
    refine (if_neg (legMark_ne_pieceMark _ _ _).symm).trans ?_
    simp only [pieceMark_eq_iff, copyAt_inj, true_and, and_true, eq_comm (a := j)]
  rw [e₁, e₂]
  simp only [double_leg, hWa a (Or.inl rfl), hWa b (Or.inr rfl)]
  by_cases hP : pieceMark up c ∈ W
  · simp only [if_pos hP]
    set i := ((s c == t) == !up) == away l with hi
    have ia : (((s a == t) == !up) == away (l + 1)) = !i := by
      rw [hi, hsa]
      cases s c <;> cases t <;> cases up <;> cases away l <;> cases away (l + 1) <;> rfl
    have ib : (((s b == t) == !up) == away (l + 2)) = !i := by
      rw [hi, hsb]
      cases s c <;> cases t <;> cases up <;> cases away l <;> cases away (l + 2) <;> rfl
    have h1 := insertWord_pair (hstart l) (fun i => legMark up (copyAt up c i false))
      ((s c == t) == !up)
    have h2 := fun X (hX : StartsAt X (End.leg u' (l + 1)) (away (l + 1))) =>
      insertWord_pair hX (fun i => legMark up (copyAt up a i false)) ((s a == t) == !up)
    have h3 := fun X (hX : StartsAt X (End.leg u' (l + 2)) (away (l + 2))) =>
      insertWord_pair hX (fun i => legMark up (copyAt up b i false)) ((s b == t) == !up)
    simp only [ia, ib, Bool.not_not, ← hi] at h1 h2 h3
    rw [hψ (fun z => (slidMark up (copyAt up c i false) (copyAt up a i false) (copyAt up b i false)
      q z).flatMap (slidMark up (copyAt up c (!i) false) (copyAt up a (!i) false)
        (copyAt up b (!i) false) q)) ?_ ?_, ← ChordRel.bindMarks_bindMarks, h1, h3, h2]
    · refine leads_slide_pair hvert hleg (fun k hk => ?_) ?_ haway' ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl
        exacts [hnU ha, hnU ha, hnU hb, hnU hb]
      · simp [copyAt_inj, hca, hcb, hab]
      all_goals simp only [copyAt_div]
      exacts [hsa, hsb, hq]
    · exact ((hstart _).bindMarks _).bindMarks _
    · exact (((hstart _).bindMarks _).bindMarks _).insertWord _ _
    · intro far _
      rw [hσ']
      by_cases h : i = far
      · have h4 : ∀ x, c ≠ x → ∀ j, slidMark up (copyAt up c (!i) false) (copyAt up a (!i) false)
            (copyAt up b (!i) false) q (pieceMark up (copyAt up x j false)) =
              [pieceMark up (copyAt up x j false)] := fun x hx j => hσ fun k hk => by
          rw [chord_pieceMark] at hk
          rw [← Option.some.inj hk, copyAt_div]
          exact hx.symm
        rw [if_pos h, ← h]
        unfold pair
        split_ifs <;> simp only [List.flatMap_cons, List.flatMap_nil, h4 a hca, h4 b hcb,
          List.append_nil, List.cons_append, List.nil_append]
      · rw [if_neg h, List.flatMap_singleton, hσ', if_pos (Bool.not_eq.2 h),
          Bool.not_eq.2 h]
    · intro z hz
      rw [hσ hz, List.flatMap_singleton, hσ hz]
  · simp only [if_neg hP]
    rw [hψ (slidMark up (copyAt up c false false) (copyAt up a false false)
      (copyAt up b false false) q) ?_ ?_]
    · exact leads_slide_insertAt hvert hleg (hnU ha) (hnU hb) (fun h => hca (copyAt_inj.1 h).1.symm)
        (fun h => hcb (copyAt_inj.1 h).1.symm) (fun h => hab (copyAt_inj.1 h).1) haway'
        (by simp only [copyAt_div]; exact hsa) (by simp only [copyAt_div]; exact hsb)
        (by simp only [copyAt_div]; exact hq)
    · intro far hfar
      have : far = false := Bool.eq_false_iff.2 fun h => hP (hfar h)
      rw [this, hσ', if_pos rfl]
    · exact fun z hz => hσ hz

/-- **The fourth move and the unzip**, when a piece is moved across a vertex that is no end of the
unzipped edge, or away from this edge across one of its ends. -/
theorem isotopic_unzipFrom_slide (he : IsDiagram e) (hu : UnzipAt v v' e) {u : ℕ} {up : Bool}
    {l : Leg} {c : ℕ} (hul : u < e.vertices.length) (hc : c < e.chords.length)
    (hn : NextTo (legMark up c) (End.leg u l) e) (hl : u = v ∨ u = v' → l = 0) :
    Isotopic (unzipFrom v e) (unzipFrom v (slide up u l c e)) := by
  set n := e.chords.length with hn'
  set away : Leg → Bool := fun k => (e.strandFrom (End.leg u k)).isSome with haway
  set s : ℕ → Bool := fun k => if k = n then (if away l != away (l + 1) then sgn e c else !sgn e c)
    else if k = n + 1 then (if away l != away (l + 2) then sgn e c else !sgn e c)
      else sgn e k with hs
  have hlt : ∀ {k}, k ∈ names e → k < n := fun h =>
    h.elim (fun h => he.1.chord_lt h rfl) fun h => he.1.chord_lt h rfl
  have hse : ∀ k < n, s k = sgn e k := fun k hk => by
    simp only [hs]
    rw [if_neg (by omega), if_neg (by omega)]
  have hsa : s n = if away l != away (l + 1) then s c else !s c := by
    rw [hse c hc]
    exact if_pos rfl
  have hsb : s (n + 1) = if away l != away (l + 2) then s c else !s c := by
    rw [hse c hc]
    exact (if_neg (by omega)).trans (if_pos rfl)
  have ha : n ∉ names e := fun h => lt_irrefl _ (hlt h)
  have hb : n + 1 ∉ names e := fun h => absurd (hlt h) (by omega)
  have hf : Numbers id s e e :=
    { numbers_self he.1 with sgn_eq := fun k hk => (hse k (hlt hk)).symm }
  have he' : IsDiagram (slide up u l c e) := he.slide ⟨up, u, List.mem_range.2 hul, l, c,
    List.mem_range.2 hc, by rwa [← legMark_def], rfl⟩
  obtain ⟨f', hf'⟩ := hf.slide (up := up) (l := l) (v := u) (c := c) (away := away)
    (Or.inl (he.1.mem_marks hc).1) ha hb (by omega) (fun _ => rfl) hsa hsb rfl he'.1
  have hu' : UnzipAt v v' (slide up u l (id c) e) := by
    rw [← hf'.relabel_eq]
    exact unzipAt_reword (hu.congr (((sameShape_bindMarks (slidMark up c n (n + 1)
      ((s c == away l) == up)) e).trans
        (sameShape_insertAt (End.leg u (l + 1)) (legMark up n) _)).trans
        (sameShape_insertAt (End.leg u (l + 2)) (legMark up (n + 1)) _))) _ _
  obtain ⟨g, hg⟩ := numbers_unzipNamed hf he hu
  obtain ⟨g', hg'⟩ := numbers_unzipNamed hf' he' hu'
  refine (Leads.isotopic ?_ hg (he.unzipFrom v) hg').2
  by_cases h : u = v ∨ u = v'
  · obtain rfl := hl h
    obtain ⟨w, hw, -⟩ := hu.exists_word he.1.1
    have hm : (End.leg v 0, w, End.leg v' 0) ∈ e.strands := List.mem_of_find?_eq_some hw
    have h0 : End.leg v 0 ∈ e.starts := List.mem_map.2 ⟨_, hm, rfl⟩
    have h0' : End.leg v' 0 ∈ e.stops := List.mem_map.2 ⟨_, hm, rfl⟩
    obtain ⟨⟨hvv, -, h1, h2, h1', h2'⟩, -⟩ := id hu
    have hno : ∀ {ε}, ε ∈ e.stops → ε ∉ e.starts := fun h h' =>
      HasSkeleton.not_mem_stops he.1.1 h' h
    have key : ∀ k, away k = decide (u = v ↔ k = 0) := fun k => by
      rw [haway, Bool.eq_iff_iff, decide_eq_true_eq, strandFrom_isSome_iff]
      rcases h with rfl | rfl
      · fin_cases k
        · simpa using h0
        · simpa using hno (isOut_iff.1 h1)
        · simpa using hno (isOut_iff.1 h2)
      · fin_cases k
        · simpa [hvv.symm] using hno h0'
        · simpa [hvv.symm] using strandFrom_isSome_iff.1 h1'
        · simpa [hvv.symm] using strandFrom_isSome_iff.1 h2'
    have h1 := leads_unzipNamed_stem (s := s) he.1.1 ((numbers_self he.1).nodup he.2.2.1)
      he.2.2.1 hu h hn ha hb (by omega)
      (by rw [hsa, key, key]; by_cases h : u = v <;> simp [h])
      (by rw [hsb, key, key]; by_cases h : u = v <;> simp [h])
    rw [show decide (u = v) = away 0 by rw [key]; simp] at h1
    exact h1
  · rw [not_or] at h
    exact leads_unzipNamed_away he.1 he.2.2.1 hu h.1 h.2 hul hn ha hb (by omega) (fun _ => rfl) hsa
      hsb rfl

end WFoamB.SKTG
