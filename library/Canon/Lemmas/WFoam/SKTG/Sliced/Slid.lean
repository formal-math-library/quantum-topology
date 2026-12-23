import Canon.Lemmas.WFoam.SKTG.Sliced.Erases

/-!
# The pieces after the fourth move

When a piece of an edge is moved across a vertex, a mark is taken away from one leg, marks are put
on the two others, and a mark on the piece is doubled.

## Main results

* `WFoamB.SKTG.Sliced.links_slid`: the pieces after the move.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram

variable {D : Diagram Bool} {x : Mark} {ε : End} {a b : Port}

/-- A mark is put into a piece with the end `ε`. -/
def put (ε : End) (x : Mark) (l : Port × Port) : List (Port × Port) :=
  if l.1 = .inr ε ∨ l.2 = .inr ε then [(l.1, .inl (x, false)), (.inl (x, true), l.2)] else [l]

theorem flatMap_put (ha : a ≠ .inr ε) (hb : b ≠ .inr ε) (w : List Mark) :
    (wordLinks a w b).flatMap (put ε x) = wordLinks a w b := by
  induction w generalizing a with
  | nil => simp [wordLinks, put, ha, hb]
  | cons y w ih => simp [wordLinks, put, ha, ih (a := .inl (y, true)) (by simp)]

theorem flatMap_put_left (hb : b ≠ .inr ε) (w : List Mark) :
    (wordLinks (.inr ε) w b).flatMap (put ε x) = wordLinks (.inr ε) (x :: w) b := by
  cases w with
  | nil => simp [wordLinks, put]
  | cons y w => simp [wordLinks, put, flatMap_put (a := .inl (y, true)) (by simp) hb]

theorem flatMap_put_right (ha : a ≠ .inr ε) (w : List Mark) :
    (wordLinks a w (.inr ε)).flatMap (put ε x) = wordLinks a (w ++ [x]) (.inr ε) := by
  induction w generalizing a with
  | nil => simp [wordLinks, put]
  | cons y w ih => simp [wordLinks, put, ha, ih (a := .inl (y, true)) (by simp)]

theorem links_insertAt (h : ∀ s ∈ D.strands, s.1 ≠ s.2.2) :
    links (insertAt ε x D) = (links D).flatMap (put ε x) := by
  rw [links_eq, links_eq, List.flatMap_append, List.flatMap_assoc, List.flatMap_assoc]
  congr 1
  · show (D.strands.map _).flatMap _ = _
    rw [List.flatMap_map]
    refine List.flatMap_congr fun s hs => ?_
    have h₁ := h s hs
    split_ifs with h₂ h₃
    · subst h₂
      exact (flatMap_put_left (fun e => h₁ (Sum.inr.inj e).symm) _).symm
    · subst h₃
      exact (flatMap_put_right (fun e => h₁ (Sum.inr.inj e)) _).symm
    · exact (flatMap_put (fun e => h₂ (Sum.inr.inj e)) (fun e => h₃ (Sum.inr.inj e)) _).symm
  · refine List.flatMap_congr fun w _ => ?_
    rcases w with - | ⟨y, w⟩
    · rfl
    · exact (flatMap_put (by simp) (by simp) w).symm

/-- Two marks `y` and `z` in place of the mark `x`. -/
def double (x y z w : Mark) : List Mark :=
  if w = x then [y, z] else [w]

/-- A piece that ends at `x`, when the marks `y` and `z` are put in place of `x`. -/
def doubleSides (x y z : Mark) : Port × Port → Port × Port :=
  Prod.map (fun p => if p = .inl (x, true) then .inl (z, true) else p)
    fun p => if p = .inl (x, false) then .inl (y, false) else p

/-- The piece between the two marks that are put in place of the mark `x`. -/
def doubleLink (x y z w : Mark) : List (Port × Port) :=
  if w = x then [(.inl (y, true), .inl (z, false))] else []

theorem wordLinks_double {y z : Mark} {a' b' : Port} (h : doubleSides x y z (a, b) = (a', b'))
    (w : List Mark) : (wordLinks a' (w.flatMap (double x y z)) b').Perm
      ((wordLinks a w b).map (doubleSides x y z) ++ w.flatMap (doubleLink x y z)) := by
  induction w generalizing a a' with
  | nil => simp [wordLinks, h]
  | cons u w ih =>
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
    by_cases hu : u = x
    · subst hu
      have h₁ := ih (a := .inl (u, true)) (a' := .inl (z, true))
        (Prod.ext (by simp [doubleSides]) hb)
      have h₂ : doubleSides u y z (a, .inl (u, false)) = (a', .inl (y, false)) :=
        Prod.ext ha (by simp [doubleSides])
      simp only [List.flatMap_cons, double, doubleLink, if_pos, wordLinks, List.map_cons, h₂,
        List.cons_append, List.nil_append]
      exact .cons _ ((h₁.cons _).trans List.perm_middle.symm)
    · have h₁ := ih (a := .inl (u, true)) (a' := .inl (u, true))
        (Prod.ext (by simp [doubleSides, hu]) hb)
      have h₂ : doubleSides x y z (a, .inl (u, false)) = (a', .inl (u, false)) :=
        Prod.ext ha (by simp [doubleSides, hu])
      simp only [List.flatMap_cons, double, doubleLink, if_neg hu, wordLinks, List.map_cons, h₂,
        List.cons_append, List.nil_append]
      exact .cons _ h₁

theorem links_double (y z : Mark) (D : Diagram Bool) : (links (D.bindMarks (double x y z))).Perm
    ((links D).map (doubleSides x y z) ++ D.marks.flatMap (doubleLink x y z)) := by
  have h₁ : (D.strands.flatMap fun s => s.2.1.flatMap (doubleLink x y z)) ++
      D.loops.flatMap (fun w => w.flatMap (doubleLink x y z)) =
        D.marks.flatMap (doubleLink x y z) := by
    simp [marks, words, ← List.flatMap_id, List.flatMap_assoc, List.flatMap_map]
  rw [links_eq, links_eq, List.map_append, List.map_flatMap, List.map_flatMap, ← h₁]
  have h₂ : ∀ {A A' B B' C C' : List (Port × Port)}, A.Perm (B ++ C) → A'.Perm (B' ++ C') →
      (A ++ A').Perm ((B ++ B') ++ (C ++ C')) := fun h h' => (h.append h').trans
        (List.perm_iff_count.2 fun p => by simp only [List.count_append]; omega)
  refine h₂ ?_ ?_
  · refine List.Perm.trans ?_ (List.flatMap_append_perm D.strands _ _).symm
    show ((D.strands.map _).flatMap _).Perm _
    rw [List.flatMap_map]
    exact List.Perm.flatMap_left _ fun s _ => wordLinks_double (by simp [doubleSides]) s.2.1
  · refine List.Perm.trans ?_ (List.flatMap_append_perm D.loops _ _).symm
    show ((D.loops.map _).flatMap _).Perm _
    rw [List.flatMap_map]
    refine List.Perm.flatMap_left _ fun w _ => ?_
    rcases w with - | ⟨u, w⟩
    · exact .refl _
    by_cases hu : u = x
    · subst hu
      have h₃ := wordLinks_double (x := u) (y := y) (z := z) (a := .inl (u, true))
        (b := .inl (u, false)) (by simp [doubleSides]; exact ⟨rfl, rfl⟩) w
      simp only [List.flatMap_cons, double, doubleLink, if_pos, List.cons_append, List.nil_append]
      exact (h₃.cons _).trans List.perm_middle.symm
    · have h₃ := wordLinks_double (x := x) (y := y) (z := z) (a := .inl (u, true))
        (b := .inl (u, false)) (by simp [doubleSides, hu]; exact ⟨rfl, rfl⟩) w
      simp only [List.flatMap_cons, double, doubleLink, if_neg hu, List.cons_append,
        List.nil_append]
      exact h₃

theorem mem_places_piece {a : Foot} {q r : Port} {L : List (Port × Port)} :
    r ∈ places (piece a q :: L) ↔ a.1 = r ∨ q = r ∨ r ∈ places L := by
  rw [places_cons, List.mem_cons, List.mem_cons, eq_comm, eq_comm (a := r)]
  unfold piece
  split_ifs
  exacts [.rfl, or_left_comm]

/-- A mark is erased from the piece between two places. -/
theorem links_erase_piece {a : Foot} {q : Port} {L : List (Port × Port)}
    (hn : (places (links D)).Nodup)
    (h : (links D).Perm (piece a (.inl (x, !a.2)) :: piece (.inl (x, a.2), a.2) q :: L))
    (ha : a.1 ≠ .inl (x, a.2)) (hq : q ≠ .inl (x, a.2)) (hL : .inl (x, a.2) ∉ places L) :
    (links (D.mapWords (List.filter (· ≠ x)))).Perm (piece a q :: L) := by
  refine (links_erase hn h ha).trans (.of_eq ?_)
  rw [List.map_cons, map_skip hL]
  congr 1
  obtain ⟨a, - | -⟩ := a <;> simp [piece, skip, hq]

/-- A mark is put into the piece at an end. -/
theorem links_insertAt_piece {a : Foot} {L : List (Port × Port)} (hD : ∀ s ∈ D.strands, s.1 ≠ s.2.2)
    (h : (links D).Perm (piece a (.inr ε) :: L)) (ha : a.1 ≠ .inr ε) (hL : .inr ε ∉ places L) :
    (links (insertAt ε x D)).Perm
      (piece a (.inl (x, !a.2)) :: piece (.inl (x, a.2), a.2) (.inr ε) :: L) := by
  rw [links_insertAt hD]
  refine (h.flatMap_right _).trans ?_
  have h₁ : L.flatMap (put ε x) = L := by
    refine (List.flatMap_congr (g := fun l => [l]) fun l hl => if_neg ?_).trans (by simp)
    exact fun e => hL (mem_places.2 ⟨l, hl, e.imp Eq.symm Eq.symm⟩)
  rw [List.flatMap_cons, h₁]
  obtain ⟨a, - | -⟩ := a
  · exact .trans (.of_eq (by simp [piece, put])) (.swap ..)
  · exact .of_eq (by simp [piece, put])

theorem flatMap_between {l : List Mark} (hl : l.Nodup) (hx : x ∈ l) (y z : Mark) :
    l.flatMap (doubleLink x y z) = [(.inl (y, true), .inl (z, false))] := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
  have h := List.perm_middle.nodup_iff.1 hl
  rw [List.nodup_cons, List.mem_append, not_or] at h
  have key : ∀ {w : List Mark}, x ∉ w → w.flatMap (doubleLink x y z) = [] := fun h =>
    List.flatMap_eq_nil_iff.2 fun u hu => if_neg fun e : u = x => h (e ▸ hu)
  rw [List.flatMap_append, List.flatMap_cons, key h.1.1, key h.1.2, doubleLink, if_pos rfl]
  rfl

/-- A second mark is put next to a mark. -/
theorem links_double_piece {a : Foot} {q : Port} {L : List (Port × Port)} {y z : Mark}
    (hn : D.marks.Nodup)
    (h : (links D).Perm (piece a (.inl (x, !a.2)) :: piece (.inl (x, a.2), a.2) q :: L))
    (ha : ∀ k, a.1 ≠ .inl (x, k)) (hq : ∀ k, q ≠ .inl (x, k)) (hL : ∀ k, .inl (x, k) ∉ places L) :
    (links (D.bindMarks (if a.2 then double x y z else double x z y))).Perm
      (piece a (.inl (y, !a.2)) :: piece (.inl (y, a.2), a.2) (.inl (z, !a.2)) ::
        piece (.inl (z, a.2), a.2) q :: L) := by
  have hx : x ∈ D.marks := (inl_mem_places_links (k := a.2)).1
    ((h.flatMap_right _).symm.subset
      (mem_places_piece.2 (.inr (.inr (mem_places_piece.2 (.inl rfl))))))
  have h₁ : ∀ y z, L.map (doubleSides x y z) = L := fun y z =>
    map_eq_self fun l hl => Prod.ext (if_neg fun e => hL true (mem_places.2 ⟨l, hl, .inl e.symm⟩))
      (if_neg fun e => hL false (mem_places.2 ⟨l, hl, .inr e.symm⟩))
  have h₂ : ∀ {A B C : Port × Port}, (A :: B :: L ++ [C]).Perm (A :: C :: B :: L) := fun {A B C} =>
    (List.perm_append_comm (l₁ := B :: L) (l₂ := [C])).cons A
  have h₃ : ∀ y z, (links (D.bindMarks (double x y z))).Perm ((piece a (.inl (x, !a.2)) ::
      piece (.inl (x, a.2), a.2) q :: L).map (doubleSides x y z) ++
        [(.inl (y, true), .inl (z, false))]) := fun y z =>
    flatMap_between hn hx y z ▸ (links_double y z D).trans ((h.map _).append_right _)
  simp only [List.map_cons, h₁] at h₃
  obtain ⟨a, - | -⟩ := a
  · refine (h₃ z y).trans (.trans (.of_eq ?_) h₂)
    simp [piece, doubleSides, ha, hq]
  · refine (h₃ y z).trans (.trans (.of_eq ?_) h₂)
    simp [piece, doubleSides, ha, hq]

theorem links_slid {up : Bool} {v : ℕ} {l : Leg} {c c₁ c₂ : ℕ} {p r a b : Foot} {p' : Port}
    {R : List (Port × Port)} (hn : (places (links D)).Nodup)
    (h : (links D).Perm (piece p (.inl (pieceMark up c, !p.2)) ::
      piece (.inl (pieceMark up c, p.2), p.2) p' :: piece r (.inl (legMark up c, !r.2)) ::
        piece (.inl (legMark up c, r.2), r.2) (.inr (.leg v l)) ::
          piece a (.inr (.leg v (l + 1))) :: piece b (.inr (.leg v (l + 2))) :: R)) :
    (links (slid up v l c c₁ c₂ (!p.2) D)).Perm (piece p (.inl (pieceMark up c₂, !p.2)) ::
      piece (.inl (pieceMark up c₂, p.2), p.2) (.inl (pieceMark up c₁, !p.2)) ::
        piece (.inl (pieceMark up c₁, p.2), p.2) p' :: piece r (.inr (.leg v l)) ::
          piece a (.inl (legMark up c₁, !a.2)) ::
            piece (.inl (legMark up c₁, a.2), a.2) (.inr (.leg v (l + 1))) ::
              piece b (.inl (legMark up c₂, !b.2)) ::
                piece (.inl (legMark up c₂, b.2), b.2) (.inr (.leg v (l + 2))) :: R) := by
  have h₁ : (p.1 :: p' :: r.1 :: a.1 :: b.1 :: .inl (pieceMark up c, !p.2) ::
      .inl (pieceMark up c, p.2) :: .inl (legMark up c, !r.2) :: .inl (legMark up c, r.2) ::
      .inr (.leg v l) :: .inr (.leg v (l + 1)) :: .inr (.leg v (l + 2)) ::
        places R : List Port).Nodup := by
    refine List.Perm.nodup_iff (List.perm_iff_count.2 fun s => ?_) |>.1
      ((h.flatMap_right _).nodup_iff.1 hn)
    show (places _).count s = _
    simp only [count_places_piece, List.count_cons, List.count_nil]
    omega
  simp only [List.nodup_cons, List.mem_cons, not_or] at h₁
  have hX : ∀ {q : Port}, q ≠ .inl (pieceMark up c, !p.2) → q ≠ .inl (pieceMark up c, p.2) →
      ∀ k, q ≠ .inl (pieceMark up c, k) := fun h h' k => by
    obtain hk | hk := Bool.eq_or_eq_not k p.2
    exacts [hk ▸ h', hk ▸ h]
  have h₂ := links_erase_piece hn (h.trans (List.Perm.append_right _
    (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _])))) (by simp [h₁]) (by simp) (by
      simp [mem_places_piece, h₁])
  have h₃ := links_double_piece (y := pieceMark up c₂) (z := pieceMark up c₁)
    (nodup_marks_of_places (nodup_places_filter hn _))
    (h₂.trans (List.perm_middle (l₁ := [_, _])).symm) (hX (by simp [h₁]) (by simp [h₁]))
    (hX (by simp [h₁]) (by simp [h₁])) (fun k => by
      obtain hk | hk := Bool.eq_or_eq_not k p.2 <;> simp [hk, mem_places_piece, h₁])
  have hD : ∀ s ∈ D.strands, s.1 ≠ s.2.2 := fun s hs => by
    have h₄ := (List.nodup_append.1 ((links_places_perm D).nodup_iff.1 hn)).1.of_map
    simpa using (List.nodup_flatMap.1 h₄).1 s hs
  have hl : End.leg v (l + 2) ≠ End.leg v (l + 1) := fun e =>
    (by decide : ∀ l : Leg, l + 2 ≠ l + 1) l (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))).2
  have h₄ := links_insertAt_piece (x := legMark up c₁)
    (by exact List.forall_mem_map.2 (List.forall_mem_map.2 hD))
    (h₃.trans (List.perm_middle (l₁ := [_, _, _, _]))) (by simp [h₁])
    (by simp [mem_places_piece, h₁, hl])
  have h₅ := links_insertAt_piece (x := legMark up c₂)
    (by
      refine List.forall_mem_map.2 (List.forall_mem_map.2 (List.forall_mem_map.2 fun s hs => ?_))
      split_ifs <;> exact hD s hs)
    (h₄.trans (List.perm_middle (l₁ := [_, _, _, _, _, _]))) (by simp [h₁])
    (by simp [mem_places_piece, h₁])
  have h₆ : D.bindMarks (slidMark up c c₁ c₂ !p.2) =
      (D.mapWords (List.filter (· ≠ legMark up c))).bindMarks (if p.2 then
        double (pieceMark up c) (pieceMark up c₂) (pieceMark up c₁) else
          double (pieceMark up c) (pieceMark up c₁) (pieceMark up c₂)) := by
    rw [bindMarks_eq_reword, bindMarks_eq_reword, mapWords_eq_reword, reword_reword]
    refine reword_congr (fun w hw => ?_) _
    clear hw
    induction w with
    | nil => rfl
    | cons z w ih =>
      rw [List.flatMap_cons, ih, List.filter_cons, slidMark, pair]
      by_cases hz : z = legMark up c
      · simp [hz]
      · cases p.2 <;> simp [hz, double]
  rw [slid, h₆]
  refine h₅.trans (List.perm_iff_count.2 fun s => ?_)
  simp only [List.count_cons, List.cons_append, List.nil_append]
  omega

theorem without_insertAt {ms : List ℕ} (hx : ∀ c ∈ ms, x.chord ≠ some c) :
    without ms (insertAt ε x D) = insertAt ε x (without ms D) := by
  have hx' : (∀ c ∈ ms, ¬ x.chord = some c) ↔ True := iff_true_intro hx
  unfold without insertAt reword
  simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
    List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · simp [hx']
  · simp [hx']
  · rfl

theorem without_slid {ms : List ℕ} {up q : Bool} {v : ℕ} {l : Leg} {c c₁ c₂ : ℕ} (hc : c ∉ ms)
    (h₁ : c₁ ∉ ms) (h₂ : c₂ ∉ ms) :
    without ms (slid up v l c c₁ c₂ q D) = slid up v l c c₁ c₂ q (without ms D) := by
  have key : ∀ {i : ℕ} {x : Mark}, i ∉ ms → x.chord = some i → ∀ c ∈ ms, x.chord ≠ some c :=
    fun hi hx c hc e => hi (Option.some.inj (hx.symm.trans e) ▸ hc)
  rw [slid, slid, without_insertAt (key h₂ (chord_legMark _ _)),
    without_insertAt (key h₁ (chord_legMark _ _))]
  congr 2
  rw [without, without, bindMarks_eq_reword, bindMarks_eq_reword, reword_reword, reword_reword]
  refine reword_congr (fun w hw => ?_) _
  clear hw
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons, slidMark, pair]
    have hl := key hc (chord_legMark up c)
    have hp := key hc (chord_pieceMark up c)
    have hl₁ := key h₁ (chord_pieceMark up c₁)
    have hl₂ := key h₂ (chord_pieceMark up c₂)
    split_ifs <;> simp_all [slidMark, pair]

end WFoamB.SKTG.Sliced
