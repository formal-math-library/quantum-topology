import Canon.Lemmas.WFoam.Eval.MoveFrames
import Canon.Lemmas.WFoam.Eval.R4Equation
import Canon.Lemmas.WFoam.Valid

/-!
# The frames before and after the fourth Reidemeister move

The slots of the boxes next to the vertex of a move R4 are numbered first. Sliding the slot of
the stem across the vertex, the frame before the move and the frame after it are regroupings of
one frame with three slots there, one for each of the outer edge, the inner edge and the moved
piece.

## Main results

* `WFoamB.valid_moveR4`: the move keeps validity.
* `WFoamB.R4Frame.frameWith_after`, `frameWith_before`, `slideFrame_before`.
-/

namespace WFoamB

open Diagram ArrowSpace

/-! ### The moved diagram -/

section Combinatorics

variable (up : Bool) (v c : ℕ) (d : Diagram Bool)

/-- The passage on the stem of the crossing number `k`. -/
def stemMark (k : ℕ) : Mark :=
  if up then Mark.under k else Mark.over k

/-- The passage on the moved piece of the crossing number `k`. -/
def movedMark (k : ℕ) : Mark :=
  if up then Mark.over k else Mark.under k

/-- Whether the moved piece meets the inner edge first. -/
def innerFirst : Bool :=
  up || ((sgn d c == (d.strandFrom (End.leg v 0)).isSome) == d.vertices.getD v true)

/-- The marks after the move, before the two crossings are put on the edges. -/
def r4Marks (z : Mark) : List Mark :=
  if z = stemMark up c then []
  else if z = movedMark up c then
    (if innerFirst up v c d then [movedMark up c, movedMark up d.chords.length]
      else [movedMark up d.chords.length, movedMark up c])
  else [z]

/-- The sign of the new crossing with the leg `l`. -/
def r4Sign (l : Leg) : Bool :=
  if (d.strandFrom (End.leg v 0)).isSome != (d.strandFrom (End.leg v l)).isSome then sgn d c
  else !(sgn d c)

theorem moveR4_eq : moveR4 up v c d =
    (insertAt (End.leg v 2) (stemMark up d.chords.length)
      (insertAt (End.leg v 1) (stemMark up c) (d.bindMarks (r4Marks up v c d)))).setChords
      (d.chords.set c (r4Sign v c d 1) ++ [r4Sign v c d 2]) :=
  rfl

theorem stemMark_ne_wen (k : ℕ) : stemMark up k ≠ Mark.wen := by
  cases up <;> intro h <;> cases h

theorem movedMark_ne_wen (k : ℕ) : movedMark up k ≠ Mark.wen := by
  cases up <;> intro h <;> cases h

theorem movedMark_ne_stemMark (j k : ℕ) : movedMark up j ≠ stemMark up k := by
  cases up <;> intro h <;> cases h

variable {up v c d}

theorem stops_moveR4 : (moveR4 up v c d).stops = d.stops := by
  have h : ∀ (e : Diagram Bool) (cs : List Bool), (e.setChords cs).stops = e.stops :=
    fun _ _ => rfl
  rw [moveR4_eq, h, stops_insertAt, stops_insertAt, stops_bindMarks]

theorem isOut_moveR4 (ε : End) : (moveR4 up v c d).isOut ε = d.isOut ε :=
  Bool.eq_iff_iff.2 (by rw [isOut_iff, isOut_iff, stops_moveR4])

theorem r4Marks_stem : r4Marks up v c d (stemMark up c) = [] :=
  if_pos rfl

theorem r4Marks_moved_perm :
    (r4Marks up v c d (movedMark up c)).Perm [movedMark up c, movedMark up d.chords.length] := by
  rw [r4Marks, if_neg (movedMark_ne_stemMark up c c), if_pos rfl]
  split_ifs
  · rfl
  · exact List.Perm.swap _ _ _

/-- The passages of the crossings next to the vertex after the move. -/
theorem r4_passages_perm :
    (stemMark up d.chords.length :: stemMark up c :: r4Marks up v c d (Mark.over c) ++
      r4Marks up v c d (Mark.under c)).Perm
      ([Mark.over c, Mark.under c] ++ [Mark.over d.chords.length, Mark.under d.chords.length]) := by
  have h := r4Marks_moved_perm (up := up) (v := v) (c := c) (d := d)
  have h0 := r4Marks_stem (up := up) (v := v) (c := c) (d := d)
  cases up
  · simp only [stemMark, movedMark, Bool.false_eq_true, if_false] at h h0 ⊢
    rw [h0, List.cons_append, List.cons_append, List.nil_append]
    exact (((h.cons _).cons _)).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
  · simp only [stemMark, movedMark, if_true] at h h0 ⊢
    rw [h0, List.append_nil]
    exact (((h.cons _).cons _)).trans ((List.Perm.swap _ _ _).trans
      (((List.Perm.swap _ _ _).cons _).trans ((List.Perm.swap _ _ _).trans
        (((List.Perm.swap _ _ _).cons _).cons _))))

/-- The fourth Reidemeister move keeps validity. -/
theorem valid_moveR4 (hd : d.Valid) (hv : v < d.vertices.length) (hc : c < d.chords.length) :
    (moveR4 up v c d).Valid := by
  set d₁ := d.bindMarks (r4Marks up v c d) with hd₁
  have hsk₁ : d₁.HasSkeleton := by
    unfold HasSkeleton
    rw [hd₁, strandEnds_bindMarks]
    exact hd.1
  have hv₁ : v < d₁.vertices.length := hv
  set e₁ := insertWord (End.leg v 1) [stemMark up c] d₁ with he₁
  set e₂ := insertWord (End.leg v 2) [stemMark up d.chords.length] e₁ with he₂
  have he : moveR4 up v c d =
      e₂.setChords (d.chords.set c (r4Sign v c d 1) ++ [r4Sign v c d 2]) := by
    rw [moveR4_eq, he₂, he₁, hd₁, insertWord_singleton, insertWord_singleton]
  have hp₁ := marks_insertWord_perm hsk₁.nodup_strandEnds (mem_strandEnds_leg hsk₁ hv₁ 1)
    [stemMark up c]
  rw [← he₁] at hp₁
  have hse₁ : e₁.HasSkeleton := (hasSkeleton_insertWord _ _ _).2 hsk₁
  have hp₂ := marks_insertWord_perm hse₁.nodup_strandEnds
    (by rw [he₁, strandEnds_insertWord]; exact mem_strandEnds_leg hsk₁ hv₁ 2)
    [stemMark up d.chords.length] (ε := End.leg v 2)
  rw [← he₂] at hp₂
  have hsk₂ : e₂.HasSkeleton := (hasSkeleton_insertWord _ _ _).2 hse₁
  rw [he]
  refine ⟨hsk₂, ?_⟩
  change (e₂.marks.filter fun x => x ≠ Mark.wen).Perm
    ((List.range (d.chords.set c (r4Sign v c d 1) ++ [r4Sign v c d 2]).length).flatMap
      fun k => [Mark.over k, Mark.under k])
  rw [List.length_append, List.length_set, List.length_singleton, List.range_succ,
    List.flatMap_append, List.flatMap_singleton]
  refine ((hp₂.trans (hp₁.append_left _)).filter _).trans ?_
  rw [hd₁, marks_bindMarks, List.singleton_append, List.singleton_append,
    List.filter_cons_of_pos (by simp [stemMark_ne_wen]),
    List.filter_cons_of_pos (by simp [stemMark_ne_wen])]
  have hg : ∀ (l : List Mark), (l.flatMap (r4Marks up v c d)).filter (fun x => x ≠ Mark.wen) =
      (l.filter fun x => x ≠ Mark.wen).flatMap (r4Marks up v c d) := by
    intro l
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
      by_cases hz : z = Mark.wen
      · subst hz
        simp [r4Marks, (stemMark_ne_wen up c).symm, (movedMark_ne_wen up c).symm]
      · rw [if_pos (decide_eq_true hz), List.flatMap_cons]
        congr 1
        refine List.filter_eq_self.2 fun y hy => decide_eq_true ?_
        unfold r4Marks at hy
        split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        · rcases hy with rfl | rfl <;> exact movedMark_ne_wen _ _
        · rcases hy with rfl | rfl <;> exact movedMark_ne_wen _ _
        · exact hy ▸ hz
  rw [hg]
  set n := d.chords.length with hn
  set pass : ℕ → List Mark := fun k => [Mark.over k, Mark.under k]
  have hrange : (List.range n).Perm (c :: (List.range n).erase c) :=
    List.perm_cons_erase (List.mem_range.2 hc)
  have hrest : (((List.range n).erase c).flatMap pass).flatMap (r4Marks up v c d) =
      ((List.range n).erase c).flatMap pass := by
    conv_rhs => rw [← List.flatMap_singleton' (List.flatMap _ _)]
    refine List.flatMap_congr fun y hy => ?_
    obtain ⟨k, hk, hy⟩ := List.mem_flatMap.1 hy
    have hkc : k ≠ c := fun e => List.nodup_range.not_mem_erase (e ▸ hk)
    simp only [pass, List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [r4Marks, if_neg ?_, if_neg ?_] <;> rcases hy with rfl | rfl <;> cases up <;>
      intro e <;> cases e <;> exact hkc rfl
  refine ((((hd.2.trans (hrange.flatMap_right pass)).flatMap_right _).cons _).cons _).trans ?_
  rw [List.flatMap_cons, List.flatMap_append, hrest]
  refine List.Perm.trans ?_
    (((hrange.flatMap_right pass).append_right (pass n)).symm)
  rw [List.flatMap_cons]
  refine List.Perm.trans ?_ ((List.Perm.of_eq (List.append_assoc _ _ _)).trans
    (((List.perm_append_comm (l₁ := pass n)
      (l₂ := ((List.range n).erase c).flatMap pass)).append_left (pass c)).trans
        (List.Perm.of_eq (List.append_assoc _ _ _).symm)))
  rw [← List.cons_append, ← List.cons_append]
  refine List.Perm.append_right _ ?_
  rw [List.flatMap_singleton]
  exact r4_passages_perm

end Combinatorics

/-! ### Slots -/

namespace R4Frame

variable {up : Bool} {v c : ℕ} {d : Diagram Bool}

/-- The boxes of the crossings other than `c` and of the vertices other than `v`. -/
abbrev Rest (d : Diagram Bool) (v c : ℕ) : Type :=
  {i : Fin d.chords.length ⊕ Fin d.vertices.length //
    (∀ k, i = Sum.inl k → k.1 ≠ c) ∧ ∀ u, i = Sum.inr u → u.1 ≠ v}

/-- The number of slots away from the move. -/
abbrev restCount (d : Diagram Bool) (v c : ℕ) : ℕ :=
  Fintype.card (BoxSlot (Rest d v c) (Fin d.caps))

theorem chords_length_moveR4 : (moveR4 up v c d).chords.length = d.chords.length + 1 := by
  change (d.chords.set c _ ++ [_]).length = _
  simp

/-- The crossing number `k` after the move. -/
def chord (up : Bool) (v c : ℕ) (k : ℕ) (hk : k ≤ d.chords.length) :
    Fin (moveR4 up v c d).chords.length :=
  ⟨k, by rw [chords_length_moveR4]; omega⟩

/-- The boxes before the move: the vertex and the crossing first. -/
noncomputable def boxesBefore (hv : v < d.vertices.length) (hc : c < d.chords.length) :
    Fin 2 ⊕ Rest d v c ≃ Fin d.chords.length ⊕ Fin d.vertices.length :=
  Equiv.ofBijective (Sum.elim ![Sum.inr ⟨v, hv⟩, Sum.inl ⟨c, hc⟩] Subtype.val) (by
    refine ⟨Function.Injective.sumElim (fun i j h => ?_) Subtype.val_injective (fun i w => ?_),
      fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at h ⊢
    · fin_cases i
      · exact fun h => w.2.2 _ h.symm rfl
      · exact fun h => w.2.1 _ h.symm rfl
    · rcases i with k | u
      · by_cases h : k.1 = c
        · exact ⟨Sum.inl 1, congrArg Sum.inl (Fin.ext h.symm)⟩
        · exact ⟨Sum.inr ⟨Sum.inl k, fun _ e => by cases e; exact h,
            fun _ e => absurd e Sum.inl_ne_inr⟩, rfl⟩
      · by_cases h : u.1 = v
        · exact ⟨Sum.inl 0, congrArg Sum.inr (Fin.ext h.symm)⟩
        · exact ⟨Sum.inr ⟨Sum.inr u, fun _ e => absurd e Sum.inr_ne_inl,
            fun _ e => by cases e; exact h⟩, rfl⟩)

/-- A box away from the move, after it. -/
def restAfter (up : Bool) (w : Rest d v c) :
    Fin (moveR4 up v c d).chords.length ⊕ Fin (moveR4 up v c d).vertices.length :=
  Sum.map (fun k => chord up v c k.1 k.2.le) (fun u => ⟨u.1, u.2⟩) w.1

/-- The boxes after the move: the crossings with the edges in the order of the moved piece, then
the vertex. -/
noncomputable def boxesAfter (up first : Bool) (hv : v < d.vertices.length)
    (hc : c < d.chords.length) :
    Fin 3 ⊕ Rest d v c ≃
      Fin (moveR4 up v c d).chords.length ⊕ Fin (moveR4 up v c d).vertices.length :=
  Equiv.ofBijective (Sum.elim
    ![Sum.inl (if first then chord up v c c hc.le else chord up v c d.chords.length le_rfl),
      Sum.inl (if first then chord up v c d.chords.length le_rfl else chord up v c c hc.le),
      Sum.inr ⟨v, hv⟩] (restAfter up)) (by
    have hne : ∀ (w : Rest d v c) (k : Fin (moveR4 up v c d).chords.length),
        restAfter up w = Sum.inl k → k.1 ≠ c ∧ k.1 ≠ d.chords.length := by
      rintro ⟨l | u, h1, h2⟩ k h
      · obtain rfl := Sum.inl.inj h
        exact ⟨h1 _ rfl, Nat.ne_of_lt l.2⟩
      · exact absurd h Sum.inr_ne_inl
    refine ⟨Function.Injective.sumElim (fun i j h => ?_) (fun w w' h => ?_) (fun i w => ?_),
      fun i => ?_⟩
    · have hcn := Nat.ne_of_lt hc
      fin_cases i <;> fin_cases j <;> cases first <;>
        simp [chord, hcn, hcn.symm] at h ⊢
    · unfold restAfter at h
      refine Subtype.ext (Sum.map_injective.2 ⟨?_, ?_⟩ h) <;>
        exact fun _ _ e => Fin.ext (congrArg Fin.val e :)
    · fin_cases i <;> intro h
      · cases first
        · exact (hne w _ h.symm).2 rfl
        · exact (hne w _ h.symm).1 rfl
      · cases first
        · exact (hne w _ h.symm).1 rfl
        · exact (hne w _ h.symm).2 rfl
      · rcases hw : w.1 with l | u
        · simp [restAfter, hw] at h
        · refine w.2.2 u hw ?_
          simpa [restAfter, hw, eq_comm] using congrArg (Sum.elim (fun _ => 0) Fin.val) h
    · rcases i with k | u
      · by_cases h₁ : k.1 = c
        · refine ⟨Sum.inl (if first then 0 else 1), ?_⟩
          cases first <;> exact congrArg Sum.inl (Fin.ext h₁.symm)
        by_cases h₂ : k.1 = d.chords.length
        · refine ⟨Sum.inl (if first then 1 else 0), ?_⟩
          cases first <;> exact congrArg Sum.inl (Fin.ext h₂.symm)
        have hk : k.1 < d.chords.length := by
          have h := k.2
          simp only [chords_length_moveR4] at h
          omega
        exact ⟨Sum.inr ⟨Sum.inl ⟨k.1, hk⟩, fun _ e => by cases e; exact h₁,
          fun _ e => absurd e Sum.inl_ne_inr⟩,
          rfl⟩
      · by_cases h : u.1 = v
        · exact ⟨Sum.inl 2, congrArg Sum.inr (Fin.ext h.symm)⟩
        · exact ⟨Sum.inr ⟨Sum.inr ⟨u.1, u.2⟩, fun _ e => absurd e Sum.inr_ne_inl,
            fun _ e => by cases e; exact h⟩, rfl⟩)

/-- The slots of a vertex and of the crossing on its stem, this crossing seen from the stem. -/
noncomputable def localBefore (up : Bool) : BoxSlot (Fin 2) Empty ≃ Fin (2 + 2) :=
  Equiv.ofBijective
    (Sum.elim (fun p => ![![(0 : Fin 4), 1], if up then ![3, 2] else ![2, 3]] p.1 p.2) Empty.elim)
    (by cases up <;> decide)

/-- The slots of the two crossings, seen from the edges, and of the vertex after the move. -/
noncomputable def localAfter (up : Bool) : BoxSlot (Fin 3) Empty ≃ Fin (2 + 2 + 2) :=
  Equiv.ofBijective
    (Sum.elim (fun p => ![if up then ![(1 : Fin 6), 0] else ![0, 1],
      if up then ![3, 2] else ![2, 3], ![4, 5]] p.1 p.2) Empty.elim)
    (by cases up <;> decide)

variable (up) (first : Bool) (hv : v < d.vertices.length) (hc : c < d.chords.length)

/-- The numbers of the slots before the move. -/
noncomputable def slotBefore :
    BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃
      Fin (2 + 2 + restCount d v c) :=
  slotSplit (boxesBefore hv hc) (localBefore up) (Fintype.equivFin _)

/-- The numbers of the slots after the move. -/
noncomputable def slotAfter :
    BoxSlot (Fin (moveR4 up v c d).chords.length ⊕ Fin (moveR4 up v c d).vertices.length)
      (Fin (moveR4 up v c d).caps) ≃ Fin (2 + 2 + 2 + restCount d v c) :=
  slotSplit (boxesAfter up first hv hc) (localAfter up)
    (Fintype.equivFin (BoxSlot (Rest d v c) (Fin d.caps)))

/-- The slots at the sites before the move. -/
noncomputable def sitesBefore (z : Site) : List (Fin (2 + 2 + restCount d v c)) :=
  (d.slotAt z).map (slotBefore up hv hc)

/-- The slots at the sites after the move. -/
noncomputable def sitesAfter (z : Site) : List (Fin (2 + 2 + 2 + restCount d v c)) :=
  ((moveR4 up v c d).slotAt z).map (slotAfter up first hv hc)

theorem sitesBefore_siteOf
    (y : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)) :
    sitesBefore up hv hc (d.siteOf y) = [slotBefore up hv hc y] := by
  simp [sitesBefore, slotAt_siteOf]

theorem sitesAfter_siteOf (y : BoxSlot
      (Fin (moveR4 up v c d).chords.length ⊕ Fin (moveR4 up v c d).vertices.length)
      (Fin (moveR4 up v c d).caps)) :
    sitesAfter up first hv hc ((moveR4 up v c d).siteOf y) =
      [slotAfter up first hv hc y] := by
  simp [sitesAfter, slotAt_siteOf]

theorem sitesBefore_local (i : Fin 2) (j : Fin 2) :
    sitesBefore up hv hc (d.siteOf (Sum.inl (boxesBefore hv hc (Sum.inl i), j))) =
      [Fin.castAdd _ (localBefore up (Sum.inl (i, j)))] := by
  rw [sitesBefore_siteOf, slotBefore, slotSplit_left]

theorem sitesAfter_local (i : Fin 3) (j : Fin 2) :
    sitesAfter up first hv hc
        ((moveR4 up v c d).siteOf (Sum.inl (boxesAfter up first hv hc (Sum.inl i), j))) =
      [Fin.castAdd _ (localAfter up (Sum.inl (i, j)))] := by
  exact (sitesAfter_siteOf ..).trans (congrArg (fun z => [z]) (slotSplit_left ..))

theorem sitesBefore_outer : sitesBefore up hv hc (Sum.inr (End.leg v 2)) = [Fin.castAdd _ 0] :=
  sitesBefore_local up hv hc 0 0

theorem sitesBefore_inner : sitesBefore up hv hc (Sum.inr (End.leg v 1)) = [Fin.castAdd _ 1] :=
  sitesBefore_local up hv hc 0 1

theorem sitesBefore_stem : sitesBefore up hv hc (Sum.inr (End.leg v 0)) = [] := by
  simp [sitesBefore, slotAt]

theorem sitesBefore_stemMark :
    sitesBefore up hv hc (Sum.inl (stemMark up c)) = [Fin.castAdd _ 2] := by
  cases up
  · exact sitesBefore_local false hv hc 1 0
  · exact sitesBefore_local true hv hc 1 1

theorem sitesBefore_movedMark :
    sitesBefore up hv hc (Sum.inl (movedMark up c)) = [Fin.castAdd _ 3] := by
  cases up
  · exact sitesBefore_local false hv hc 1 1
  · exact sitesBefore_local true hv hc 1 0

theorem sitesAfter_outer :
    sitesAfter up first hv hc (Sum.inr (End.leg v 2)) = [Fin.castAdd _ 4] :=
  sitesAfter_local up first hv hc 2 0

theorem sitesAfter_inner :
    sitesAfter up first hv hc (Sum.inr (End.leg v 1)) = [Fin.castAdd _ 5] :=
  sitesAfter_local up first hv hc 2 1

theorem sitesAfter_inner_crossing :
    sitesAfter up first hv hc (Sum.inl (stemMark up c)) =
        [Fin.castAdd _ (if first then 0 else 2)] ∧
      sitesAfter up first hv hc (Sum.inl (movedMark up c)) =
        [Fin.castAdd _ (if first then 1 else 3)] := by
  cases up <;> cases first
  · exact ⟨sitesAfter_local false false hv hc 1 0, sitesAfter_local false false hv hc 1 1⟩
  · exact ⟨sitesAfter_local false true hv hc 0 0, sitesAfter_local false true hv hc 0 1⟩
  · exact ⟨sitesAfter_local true false hv hc 1 1, sitesAfter_local true false hv hc 1 0⟩
  · exact ⟨sitesAfter_local true true hv hc 0 1, sitesAfter_local true true hv hc 0 0⟩

theorem sitesAfter_outer_crossing :
    sitesAfter up first hv hc (Sum.inl (stemMark up d.chords.length)) =
        [Fin.castAdd _ (if first then 2 else 0)] ∧
      sitesAfter up first hv hc (Sum.inl (movedMark up d.chords.length)) =
        [Fin.castAdd _ (if first then 3 else 1)] := by
  cases up <;> cases first
  · exact ⟨sitesAfter_local false false hv hc 0 0, sitesAfter_local false false hv hc 0 1⟩
  · exact ⟨sitesAfter_local false true hv hc 1 0, sitesAfter_local false true hv hc 1 1⟩
  · exact ⟨sitesAfter_local true false hv hc 0 1, sitesAfter_local true false hv hc 0 0⟩
  · exact ⟨sitesAfter_local true true hv hc 1 1, sitesAfter_local true true hv hc 1 0⟩

/-- Away from the move the slots stay. -/
theorem sites_away (hd : d.Valid) {z : Site} (hz : z ∈ d.sites)
    (h2 : z ≠ Sum.inr (End.leg v 2)) (h1 : z ≠ Sum.inr (End.leg v 1))
    (hs : z ≠ Sum.inl (stemMark up c)) (hm : z ≠ Sum.inl (movedMark up c)) :
    ∃ l : List (Fin (restCount d v c)),
      sitesBefore up hv hc z = l.map (Fin.natAdd (2 + 2)) ∧
        sitesAfter up first hv hc z = l.map (Fin.natAdd (2 + 2 + 2)) := by
  rcases hd.site_cases hz with ⟨y, rfl⟩ | ⟨i, rfl⟩ | ⟨u, rfl⟩
  · rcases y with ⟨i, j⟩ | k
    · obtain ⟨(w | w), rfl⟩ := (boxesBefore hv hc).surjective i
      · fin_cases w
        · fin_cases j
          · exact absurd rfl h2
          · exact absurd rfl h1
        · cases up <;> fin_cases j <;> first | exact absurd rfl hs | exact absurd rfl hm
      · refine ⟨[Fintype.equivFin (BoxSlot (Rest d v c) (Fin d.caps)) (Sum.inl (w, j))], ?_, ?_⟩
        · rw [sitesBefore_siteOf, slotBefore, slotSplit_right]
          rfl
        · have hsite : d.siteOf (Sum.inl (boxesBefore hv hc (Sum.inr w), j)) =
              (moveR4 up v c d).siteOf (Sum.inl (boxesAfter up first hv hc (Sum.inr w), j)) := by
            obtain ⟨k | u, hw⟩ := w <;> rfl
          rw [hsite]
          exact (sitesAfter_siteOf ..).trans (congrArg (fun z => [z]) (slotSplit_right ..))
    · refine ⟨[Fintype.equivFin (BoxSlot (Rest d v c) (Fin d.caps)) (Sum.inr k)], ?_, ?_⟩
      · rw [sitesBefore_siteOf, slotBefore, slotSplit_one]
        rfl
      · rw [show d.siteOf (Sum.inr k) = (moveR4 up v c d).siteOf (Sum.inr k) from rfl]
        exact (sitesAfter_siteOf ..).trans (congrArg (fun z => [z]) (slotSplit_one ..))
  · exact ⟨[], by simp [sitesBefore, slotAt], by simp [sitesAfter, slotAt]⟩
  · exact ⟨[], by simp [sitesBefore, slotAt], by simp [sitesAfter, slotAt]⟩

/-! ### Frames -/

/-- The three merged slots next to the vertex and the others. -/
def merge (r : ℕ) : Fin (2 + 2 + r) → List (Fin (3 + r)) :=
  sumRewire (![[0], [1], [], [2]] : Fin (2 + 2) → List (Fin 3)) fun i : Fin r => [i]

/-- The frame with three merged slots next to the vertex. -/
noncomputable def mergedFrame : Diagram Unit :=
  d.frameWith fun z => (sitesBefore up hv hc z).flatMap (merge (restCount d v c))

theorem isFrame_mergedFrame (hd : d.Valid) :
    (mergedFrame up hv hc).IsFrame (3 + restCount d v c) := by
  rw [mergedFrame, ← regroup_frameWith]
  exact (hd.isLabelling_slotAt.map (slotBefore up hv hc)).isFrame.regroup
    (isRewiring_sumRewire (by unfold IsRewiring; decide) (IsRewiring.refl _))

/-- A joining next to the vertex keeps the slots away from it. -/
theorem flatMap_sumRewire_natAdd {p p' r : ℕ} (g : Fin p' → List (Fin p)) (l : List (Fin r)) :
    (l.map (Fin.natAdd p')).flatMap (sumRewire g fun i => [i]) = l.map (Fin.natAdd p) := by
  rw [List.flatMap_map, List.map_eq_flatMap]
  exact List.flatMap_congr fun i _ => by simp [sumRewire]

theorem frameWith_after (hd : d.Valid) (hfirst : first = innerFirst up v c d) :
    (moveR4 up v c d).frameWith (sitesAfter up first hv hc) =
      (mergedFrame up hv hc).regroup
        (sumRewire (ArrowAlgebra.R4Local.after first (d.strandFrom (End.leg v 1)).isSome
          (d.strandFrom (End.leg v 2)).isSome) fun i : Fin (restCount d v c) => [i]) := by
  set a₁ := (d.strandFrom (End.leg v 1)).isSome
  set a₂ := (d.strandFrom (End.leg v 2)).isSome
  have hS₁ : d.StartsAt (End.leg v 1) a₁ := HasSkeleton.startsAt hd.1 _
  have hS₂ : d.StartsAt (End.leg v 2) a₂ := HasSkeleton.startsAt hd.1 _
  rw [mergedFrame, regroup_frameWith, moveR4_eq, frameWith_setChords,
    frameWith_insertAt ((hS₂.bindMarks _).insertAt _ _) (stemMark_ne_wen _ _),
    frameWith_insertAt (hS₁.bindMarks _) (stemMark_ne_wen _ _), frameWith_bindMarks]
  · refine frameWith_congr fun z hz => ?_
    have e21 : (Sum.inr (End.leg v 2) : Site) ≠ Sum.inr (End.leg v 1) := fun e => by
      simpa using (leg_inj.1 (Sum.inr_injective e)).2
    by_cases h2 : z = Sum.inr (End.leg v 2)
    · subst h2
      simp only [if_neg e21, if_true, sitesAfter_outer,
        (sitesAfter_outer_crossing up first hv hc).1,
        sitesBefore_outer]
      cases first <;> cases a₂ <;>
        simp [merge, ArrowAlgebra.R4Local.after, sumRewire, reverseLists]
    by_cases h1 : z = Sum.inr (End.leg v 1)
    · subst h1
      simp only [if_neg (Sum.inl_ne_inr : (Sum.inl (stemMark up c) : Site) ≠ Sum.inr (End.leg v 2)),
        if_neg h2, if_true, sitesAfter_inner, (sitesAfter_inner_crossing up first hv hc).1,
        sitesBefore_inner]
      cases first <;> cases a₁ <;>
        simp [merge, ArrowAlgebra.R4Local.after, sumRewire, reverseLists]
    by_cases hs : z = Sum.inl (stemMark up c)
    · subst hs
      simp [r4Marks, sitesBefore_stemMark, merge, sumRewire]
    by_cases hm : z = Sum.inl (movedMark up c)
    · subst hm
      simp only [r4Marks, if_neg (movedMark_ne_stemMark up c c), if_true, ← hfirst]
      cases first <;> simp only [Bool.false_eq_true, if_false, if_true, List.flatMap_cons,
        List.flatMap_nil, reduceCtorEq, (sitesAfter_inner_crossing up _ hv hc).2,
        (sitesAfter_outer_crossing up _ hv hc).2, sitesBefore_movedMark] <;>
        simp [merge, ArrowAlgebra.R4Local.after, sumRewire, reverseLists]
    obtain ⟨l, hl, hl'⟩ := sites_away up first hv hc hd hz h2 h1 hs hm
    rcases z with m | ε
    · have hgm : r4Marks up v c d m = [m] := by
        rw [r4Marks, if_neg fun e => hs (congrArg Sum.inl e),
          if_neg fun e => hm (congrArg Sum.inl e)]
      simp only [hgm, List.flatMap_cons, List.flatMap_nil, List.append_nil, reduceCtorEq,
        if_false, hl, hl', merge, flatMap_sumRewire_natAdd]
    · simp only [if_neg h2, if_neg h1, hl, hl', merge, flatMap_sumRewire_natAdd]
  · simp [r4Marks, (stemMark_ne_wen up c).symm, (movedMark_ne_wen up c).symm]
  · intro y hy
    unfold r4Marks
    split_ifs <;> simp [(movedMark_ne_wen up _).symm, Ne.symm hy]

/-- The frame before the move without the slot of the stem. -/
noncomputable def openFrame : Diagram Unit :=
  d.frameWith fun z => if z = Sum.inl (stemMark up c) then [] else sitesBefore up hv hc z

theorem frameWith_before (hd : d.Valid) (hnext : NextTo (stemMark up c) (End.leg v 0) d) :
    d.frameWith (sitesBefore up hv hc) =
      insertAt (End.leg v 0) (Mark.over (Fin.castAdd (restCount d v c) (2 : Fin (2 + 2))).1)
        (openFrame up hv hc) :=
  hd.frameWith_eq_insertAt hnext (stemMark_ne_wen up c) (sitesBefore_stem up hv hc)
    (sitesBefore_stemMark up hv hc)

/-- Two copies of the slot on the stem, `3` on the inner and `2` on the outer edge. -/
def copies (r : ℕ) (inner : Bool) : Fin (2 + 2 + r) → Fin (2 + 3 + r) :=
  Fin.addCases
    (fun i => Fin.castAdd r ((![0, 1, if inner then 3 else 2, 4] : Fin (2 + 2) → Fin (2 + 3)) i))
    fun i => Fin.natAdd (2 + 3) i

theorem slideFrame_before (hd : d.Valid) :
    slideFrame (openFrame up hv hc) v (copies (restCount d v c) true)
        (copies (restCount d v c) true (Fin.castAdd _ 2))
        (copies (restCount d v c) false (Fin.castAdd _ 2)) =
      (mergedFrame up hv hc).regroup
        (sumRewire (ArrowAlgebra.R4Local.before (d.strandFrom (End.leg v 1)).isSome
          (d.strandFrom (End.leg v 2)).isSome) fun i : Fin (restCount d v c) => [i]) := by
  set a₁ := (d.strandFrom (End.leg v 1)).isSome
  set a₂ := (d.strandFrom (End.leg v 2)).isSome
  have hS₁ : d.StartsAt (End.leg v 1) a₁ := HasSkeleton.startsAt hd.1 _
  have hS₂ : d.StartsAt (End.leg v 2) a₂ := HasSkeleton.startsAt hd.1 _
  set ψ₁ : Site → List (Fin (2 + 2 + restCount d v c)) :=
    fun z => if z = Sum.inl (stemMark up c) then [] else sitesBefore up hv hc z with hψ₁
  have e0 : (d.frameWith ψ₁).reword
      (fun w => w.flatMap (slotWord fun i => [Mark.over (copies _ true i).1]))
      (List.replicate (2 + 3 + restCount d v c) ()) =
      d.frameWith fun z => (ψ₁ z).flatMap fun i => [copies _ true i] :=
    regroup_frameWith (fun i => [copies _ true i]) ψ₁ d
  rw [slideFrame, openFrame, ← hψ₁, e0, insertAt_frameWith hS₁, insertAt_frameWith hS₂,
    mergedFrame, regroup_frameWith]
  refine frameWith_congr fun z hz => ?_
  have e21 : (Sum.inr (End.leg v 2) : Site) ≠ Sum.inr (End.leg v 1) := fun e => by
    simpa using (leg_inj.1 (Sum.inr_injective e)).2
  by_cases h2 : z = Sum.inr (End.leg v 2)
  · subst h2
    simp only [if_true, if_neg e21, ψ₁,
      if_neg (Sum.inr_ne_inl : (Sum.inr (End.leg v 2) : Site) ≠ Sum.inl (stemMark up c)),
      sitesBefore_outer]
    cases a₂ <;> simp [merge, ArrowAlgebra.R4Local.before, sumRewire, reverseLists, copies]
  by_cases h1 : z = Sum.inr (End.leg v 1)
  · subst h1
    simp only [if_true, if_neg h2, ψ₁,
      if_neg (Sum.inr_ne_inl : (Sum.inr (End.leg v 1) : Site) ≠ Sum.inl (stemMark up c)),
      sitesBefore_inner]
    cases a₁ <;> simp [merge, ArrowAlgebra.R4Local.before, sumRewire, reverseLists, copies]
  simp only [if_neg h2, if_neg h1, ψ₁]
  by_cases hs : z = Sum.inl (stemMark up c)
  · subst hs
    simp [sitesBefore_stemMark, merge, sumRewire]
  rw [if_neg hs]
  by_cases hm : z = Sum.inl (movedMark up c)
  · subst hm
    simp [sitesBefore_movedMark, merge, ArrowAlgebra.R4Local.before, sumRewire, reverseLists,
      copies]
  obtain ⟨l, hl, -⟩ := sites_away up false hv hc hd hz h2 h1 hs hm
  simp only [hl, merge, flatMap_sumRewire_natAdd]
  rw [List.flatMap_map, List.map_eq_flatMap]
  exact List.flatMap_congr fun i _ => by simp [copies]

end R4Frame

end WFoamB
