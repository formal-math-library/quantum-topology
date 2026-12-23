import Canon.Lemmas.WFoam.RelSpan.Contract
import Canon.Lemmas.WFoam.WenParityOps

/-!
# Joining edges of a diagram and changes of its edges

Facts on `WFoamB.Diagram.fuse`, the joining of two edges of a diagram at an end, that do not
depend on the place of the edges in the diagram. Joining commutes with every change of the
edges that keeps their ends and is compatible with the concatenation of the two joined words
(`WFoamB.Diagram.edit_fuse_edit`); in particular with putting a mark first or last
on the edges at another end. A mark put last on the edge that stops at the end of the joining
or first on the edge that starts there gives diagrams that are equal as diagrams on a skeleton
(`WFoamB.Diagram.same_foldr_fuse_appendAt_prependAt`), and joining keeps this equality
(`WFoamB.Diagram.Same.fuse`). The cancellation of the wens of a word is compatible with
concatenation (`WFoamB.Mark.cancelWens_append_cancelWens`).
-/

namespace WFoamB

open Diagram

namespace Mark

/-- Cancelling the wens of a word whose wens are cancelled, with wens pending before both. -/
theorem cancelWensAux_cancelWensAux : ∀ (w : List Mark) (p q : Bool),
    cancelWensAux p (cancelWensAux q w) = cancelWensAux (xor p q) w
  | [], p, q => by
    cases q
    · rw [Bool.xor_false]
      rfl
    · rw [Bool.xor_true]
      change cancelWensAux p [Mark.wen] = _
      rw [cancelWensAux_cons_wen]
  | x :: t, p, q => by
    by_cases hx : x = Mark.wen
    · rw [hx, cancelWensAux_cons_wen, cancelWensAux_cons_wen, cancelWensAux_cancelWensAux t]
      cases p <;> cases q <;> rfl
    · rw [cancelWensAux_cons_of_ne hx, cancelWensAux_cons_of_ne hx]
      cases q
      · rw [if_neg (by simp), cancelWensAux_cons_of_ne hx, cancelWensAux_cancelWensAux t]
        cases p <;> rfl
      · rw [if_pos rfl, cancelWensAux_cons_wen, cancelWensAux_cons_of_ne hx,
          cancelWensAux_cancelWensAux t]
        cases p <;> rfl

/-- Cancelling the wens of a word twice is cancelling them once. -/
theorem cancelWens_cancelWens (w : List Mark) : cancelWens (cancelWens w) = cancelWens w :=
  cancelWensAux_cancelWensAux w false false

/-- The wens of the first part of a word can be cancelled first. -/
theorem cancelWensAux_append_left : ∀ (u : List Mark) (p : Bool) (v : List Mark),
    cancelWensAux false (cancelWensAux p u ++ v) = cancelWensAux p (u ++ v)
  | [], p, v => by
    cases p
    · rfl
    · change cancelWensAux false (Mark.wen :: v) = _
      rw [cancelWensAux_cons_wen]
      rfl
  | x :: t, p, v => by
    by_cases hx : x = Mark.wen
    · rw [hx, cancelWensAux_cons_wen, List.cons_append, cancelWensAux_cons_wen,
        cancelWensAux_append_left t]
    · rw [cancelWensAux_cons_of_ne hx, List.cons_append, cancelWensAux_cons_of_ne hx]
      cases p
      · rw [if_neg (by simp), if_neg (by simp), List.cons_append, cancelWensAux_cons_of_ne hx,
          if_neg (by simp), cancelWensAux_append_left t]
      · rw [if_pos rfl, if_pos rfl, List.cons_append, List.cons_append, cancelWensAux_cons_wen,
          cancelWensAux_cons_of_ne hx, cancelWensAux_append_left t]
        rfl

/-- The wens of the second part of a word can be cancelled first. -/
theorem cancelWensAux_append_right : ∀ (u : List Mark) (p : Bool) (v : List Mark),
    cancelWensAux p (u ++ cancelWens v) = cancelWensAux p (u ++ v)
  | [], p, v => by
    rw [List.nil_append, List.nil_append]
    unfold cancelWens
    rw [cancelWensAux_cancelWensAux, Bool.xor_false]
  | x :: t, p, v => by
    by_cases hx : x = Mark.wen
    · rw [hx, List.cons_append, List.cons_append, cancelWensAux_cons_wen, cancelWensAux_cons_wen,
        cancelWensAux_append_right t]
    · rw [List.cons_append, List.cons_append, cancelWensAux_cons_of_ne hx,
        cancelWensAux_cons_of_ne hx, cancelWensAux_append_right t]

/-- The wens of the two parts of a word can be cancelled first. -/
theorem cancelWens_append_cancelWens (u v : List Mark) :
    cancelWens (cancelWens u ++ cancelWens v) = cancelWens (u ++ v) := by
  unfold cancelWens
  rw [cancelWensAux_append_left u false, ← cancelWensAux_append_right u false v]
  rfl

end Mark


namespace Diagram

variable {σ : Type}

section Edit

variable {g g' g'' : Strand → Strand} {G G' G'' : List Mark → List Mark}

/-- Two successive changes of the edges are one change, as soon as they compose to it on the
edges and the closed components of the diagram. -/
theorem edit_edit_of {d : Diagram σ} (hs : ∀ s ∈ d.strands, g' (g s) = g'' s)
    (hl : ∀ w ∈ d.loops, G' (G w) = G'' w) :
    (d.edit g G).edit g' G' = d.edit g'' G'' := by
  have e1 : List.map (g' ∘ g) d.strands = List.map g'' d.strands :=
    List.map_congr_left fun s hs' => hs s hs'
  have e2 : List.map (G' ∘ G) d.loops = List.map G'' d.loops :=
    List.map_congr_left fun w hw => hl w hw
  unfold edit
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
  rw [e1, e2]

/-- A change of the edges that fixes the edges and the closed components of a diagram does not
change the diagram. -/
theorem edit_eq_self {d : Diagram σ} (hs : ∀ s ∈ d.strands, g s = s)
    (hl : ∀ w ∈ d.loops, G w = w) : d.edit g G = d := by
  have e1 : List.map g d.strands = d.strands :=
    (List.map_congr_left fun s hs' => hs s hs').trans (List.map_id _)
  have e2 : List.map G d.loops = d.loops :=
    (List.map_congr_left fun w hw => hl w hw).trans (List.map_id _)
  unfold edit
  rw [e1, e2]
  rfl

/-- Joining two edges at an end, between two changes of the edges that keep their ends: the
result is the joined diagram with its edges changed, as soon as this holds for the edges and
closed components that are not joined, for the joined edge and for the closed component that
the joining may create. -/
theorem edit_fuse_edit {ε : End} {d : Diagram σ}
    (h1 : ∀ s, (g s).1 = s.1) (h2 : ∀ s, (g s).2.2 = s.2.2)
    (hs : ∀ s ∈ d.strands, g' (g s) = g'' s) (hl : ∀ w ∈ d.loops, G' (G w) = G'' w)
    (hjoin : ∀ x y, d.strandInto ε = some x → d.strandFrom ε = some y → x ≠ y →
      g' ((g x).1, (g x).2.1 ++ (g y).2.1, (g y).2.2) = g'' (x.1, x.2.1 ++ y.2.1, y.2.2))
    (hloop : ∀ x, d.strandInto ε = some x → d.strandFrom ε = some x →
      G' (g x).2.1 = G'' x.2.1) :
    (fuse ε (d.edit g G)).edit g' G' = (fuse ε d).edit g'' G'' := by
  cases hx : d.strandInto ε with
  | none =>
    rw [fuse_of_strandInto_eq_none hx,
      fuse_of_strandInto_eq_none (by rw [strandInto_edit _ (fun s => ⟨h1 s, h2 s⟩), hx]; rfl)]
    exact edit_edit_of hs hl
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [fuse_of_strandFrom_eq_none hy,
        fuse_of_strandFrom_eq_none (by rw [strandFrom_edit _ (fun s => ⟨h1 s, h2 s⟩), hy]; rfl)]
      exact edit_edit_of hs hl
    | some y =>
      have hx' : (d.edit g G).strandInto ε = some (g x) := by
        rw [strandInto_edit _ (fun s => ⟨h1 s, h2 s⟩), hx]
        rfl
      have hy' : (d.edit g G).strandFrom ε = some (g y) := by
        rw [strandFrom_edit _ (fun s => ⟨h1 s, h2 s⟩), hy]
        rfl
      have e2 : List.map (G' ∘ G) d.loops = List.map G'' d.loops :=
        List.map_congr_left fun w hw => hl w hw
      have ex : (d.strands.erase x).map g = (d.strands.map g).erase (g x) :=
        map_erase_of_find? g (fun s : Strand => decide (s.2.2 = ε)) d.strands x (by
          have e : (fun b => decide ((g b).2.2 = ε)) = fun s : Strand => decide (s.2.2 = ε) :=
            funext fun s => by rw [h2 s]
          rw [e]
          exact hx)
      by_cases hxy : x = y
      · subst hxy
        rw [fuse_of_eq hx hy, fuse_of_eq hx' hy']
        unfold edit
        simp only [setStrands, setLoops, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
          chords_mk, List.map_cons]
        have e1 : List.map (g' ∘ g) (d.strands.erase x) = List.map g'' (d.strands.erase x) :=
          List.map_congr_left fun s hs' => hs s (List.mem_of_mem_erase hs')
        rw [← ex, List.map_map, List.map_map, hloop x hx hy, e1, e2]
      · have hne : g x ≠ g y := by
          intro e
          have e1 : x.1 = y.1 := by rw [← h1 x, ← h1 y, e]
          have e2 : x.2.2 = y.2.2 := by rw [← h2 x, ← h2 y, e]
          have hy1 : y.1 = ε := by simpa using List.find?_some hy
          have hx2 : x.2.2 = ε := by simpa using List.find?_some hx
          exact hxy (find?_eq_of_cross (fun s : Strand => decide (s.2.2 = ε))
            (fun s : Strand => decide (s.1 = ε)) d.strands x y hx hy
            (decide_eq_true (e1.trans hy1)) (decide_eq_true (e2 ▸ hx2)))
        have ey : ((d.strands.erase x).erase y).map g = ((d.strands.erase x).map g).erase (g y) :=
          map_erase_of_find? g (fun s : Strand => decide (s.1 = ε)) (d.strands.erase x) y (by
            have e : (fun b => decide ((g b).1 = ε)) = fun s : Strand => decide (s.1 = ε) :=
              funext fun s => by rw [h1 s]
            rw [e]
            exact find?_erase_of_ne _ d.strands y x hy hxy)
        rw [fuse_of_ne hx hy hxy, fuse_of_ne hx' hy' hne]
        unfold edit
        simp only [setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
          List.map_cons]
        have e1 : List.map (g' ∘ g) ((d.strands.erase x).erase y) =
            List.map g'' ((d.strands.erase x).erase y) :=
          List.map_congr_left fun s hs' =>
            hs s (List.mem_of_mem_erase (List.mem_of_mem_erase hs'))
        rw [← ex, ← ey, List.map_map, List.map_map, hjoin x y hx hy hxy, e1, e2]

/-- Changing the edges of a diagram by a map of edges changes them and keeps the closed
components. -/
theorem setStrands_map (g : Strand → Strand) (d : Diagram σ) :
    d.setStrands (d.strands.map g) = d.edit g id := by
  unfold edit
  rw [List.map_id]
  rfl

/-- Joining two edges at an end commutes with a change of the edges that keeps their ends, as
soon as the joined edge is changed as its two parts are and a closed component that the joining
creates is not changed. -/
theorem fuse_setStrands_map {g : Strand → Strand} {ε : End} {d : Diagram σ}
    (h1 : ∀ s, (g s).1 = s.1) (h2 : ∀ s, (g s).2.2 = s.2.2)
    (hjoin : ∀ x y, d.strandInto ε = some x → d.strandFrom ε = some y → x ≠ y →
      g (x.1, x.2.1 ++ y.2.1, y.2.2) = ((g x).1, (g x).2.1 ++ (g y).2.1, (g y).2.2))
    (hloop : ∀ x, d.strandInto ε = some x → d.strandFrom ε = some x → (g x).2.1 = x.2.1) :
    fuse ε (d.setStrands (d.strands.map g)) =
      (fuse ε d).setStrands ((fuse ε d).strands.map g) := by
  have h := edit_fuse_edit (g := g) (g' := id) (g'' := g) (G := id) (G' := id)
    (G'' := id) (ε := ε) (d := d) h1 h2 (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x y hx hy hxy => (hjoin x y hx hy hxy).symm) (fun x hx hy => hloop x hx hy)
  rw [setStrands_map, setStrands_map, ← h]
  exact (edit_eq_self (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-- The diagram with the mark `x` put last on every edge that stops at the end `ε`. -/
def appendAt (ε : End) (x : Mark) (d : Diagram σ) : Diagram σ :=
  d.setStrands (d.strands.map fun s => if s.2.2 = ε then (s.1, s.2.1 ++ [x], s.2.2) else s)

/-- The diagram with the mark `x` put first on every edge that starts at the end `ε`. -/
def prependAt (ε : End) (x : Mark) (d : Diagram σ) : Diagram σ :=
  d.setStrands (d.strands.map fun s => if s.1 = ε then (s.1, x :: s.2.1, s.2.2) else s)

/-- Putting a mark next to an end at which no edge starts puts it last on the edges that stop
there. -/
theorem insertAt_eq_appendAt {ε : End} {d : Diagram σ} (h : ε ∉ d.starts) (x : Mark) :
    insertAt ε x d = appendAt ε x d := by
  unfold insertAt appendAt
  congr 1
  refine List.map_congr_left fun s hs => ?_
  rw [if_neg fun e => h (List.mem_map.2 ⟨s, hs, e⟩)]

/-- Putting a mark next to an end at which no edge stops puts it first on the edges that start
there. -/
theorem insertAt_eq_prependAt {ε : End} {d : Diagram σ} (h : ε ∉ d.stops) (x : Mark) :
    insertAt ε x d = prependAt ε x d := by
  unfold insertAt prependAt
  congr 1
  refine List.map_congr_left fun s hs => ?_
  by_cases h1 : s.1 = ε
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, if_neg fun e => h (List.mem_map.2 ⟨s, hs, e⟩)]

/-- Putting a mark last on the edges that stop at an end keeps the starts of the edges. -/
theorem starts_appendAt (ε : End) (x : Mark) (d : Diagram σ) :
    (appendAt ε x d).starts = d.starts := by
  unfold appendAt starts
  simp only [setStrands, strands_mk, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- Putting a mark last on the edges that stop at an end keeps the stops of the edges. -/
theorem stops_appendAt (ε : End) (x : Mark) (d : Diagram σ) :
    (appendAt ε x d).stops = d.stops := by
  unfold appendAt stops
  simp only [setStrands, strands_mk, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- Joining two edges at an end commutes with putting a mark last on the edges that stop at
another end. -/
theorem fuse_appendAt {ε ε₁ : End} (h : ε₁ ≠ ε) (x : Mark) (d : Diagram σ) :
    fuse ε₁ (appendAt ε x d) = appendAt ε x (fuse ε₁ d) := by
  refine fuse_setStrands_map (fun s => ?_) (fun s => ?_) (fun a b ha hb _ => ?_)
    (fun a ha _ => ?_)
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · have ha2 : a.2.2 = ε₁ := by simpa using List.find?_some ha
    rw [if_neg (ha2.trans_ne h)]
    by_cases hb2 : b.2.2 = ε
    · rw [if_pos hb2, if_pos hb2, List.append_assoc]
    · rw [if_neg hb2, if_neg hb2]
  · have ha2 : a.2.2 = ε₁ := by simpa using List.find?_some ha
    rw [if_neg (ha2.trans_ne h)]

/-- Joining two edges at an end commutes with putting a mark first on the edges that start at
another end. -/
theorem fuse_prependAt {ε ε₁ : End} (h : ε₁ ≠ ε) (x : Mark) (d : Diagram σ) :
    fuse ε₁ (prependAt ε x d) = prependAt ε x (fuse ε₁ d) := by
  refine fuse_setStrands_map (fun s => ?_) (fun s => ?_) (fun a b _ hb _ => ?_)
    (fun a _ ha => ?_)
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · have hb1 : b.1 = ε₁ := by simpa using List.find?_some hb
    rw [if_neg (hb1.trans_ne h)]
    by_cases ha1 : a.1 = ε
    · rw [if_pos ha1, if_pos ha1]
      rfl
    · rw [if_neg ha1, if_neg ha1]
  · have ha1 : a.1 = ε₁ := by simpa using List.find?_some ha
    rw [if_neg (ha1.trans_ne h)]

/-- Joining edges at several ends commutes with putting a mark last on the edges that stop at
another end. -/
theorem foldr_fuse_appendAt {εs : List End} {ε : End} (h : ε ∉ εs) (x : Mark)
    (d : Diagram σ) : εs.foldr fuse (appendAt ε x d) = appendAt ε x (εs.foldr fuse d) := by
  induction εs with
  | nil => rfl
  | cons ε₁ εs ih =>
    rw [List.foldr_cons, List.foldr_cons, ih fun h' => h (List.mem_cons_of_mem _ h'),
      fuse_appendAt fun e => h (by rw [← e]; exact List.mem_cons_self)]

/-- Joining edges at several ends commutes with putting a mark first on the edges that start
at another end. -/
theorem foldr_fuse_prependAt {εs : List End} {ε : End} (h : ε ∉ εs) (x : Mark)
    (d : Diagram σ) : εs.foldr fuse (prependAt ε x d) = prependAt ε x (εs.foldr fuse d) := by
  induction εs with
  | nil => rfl
  | cons ε₁ εs ih =>
    rw [List.foldr_cons, List.foldr_cons, ih fun h' => h (List.mem_cons_of_mem _ h'),
      fuse_prependAt fun e => h (by rw [← e]; exact List.mem_cons_self)]

end Edit

/-! ### Diagrams that are equal as diagrams on a skeleton -/

/-- Being equal as diagrams on a skeleton is symmetric. -/
theorem Same.symm {d d' : Diagram σ} (h : Same d d') : Same d' d :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- Being equal as diagrams on a skeleton is transitive. -/
theorem Same.trans {d d' d'' : Diagram σ} (h : Same d d') (h' : Same d' d'') : Same d d'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

/-- Equal diagrams are equal as diagrams on a skeleton. -/
theorem Same.of_eq {d d' : Diagram σ} (h : d = d') : Same d d' := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩

/-- Two lists of words with the same words but the first, whose first words are equal as cyclic
words, have the same cyclic words. -/
theorem perm_cycles_cons {u u' : List Mark} (h : u ~r u') (L : List (List Mark)) :
    ((u :: L).map fun w => (w : Cycle Mark)).Perm ((u' :: L).map fun w => (w : Cycle Mark)) := by
  have e : (u : Cycle Mark) = (u' : Cycle Mark) := Cycle.coe_eq_coe.2 h
  simp only [List.map_id', List.bind_eq_flatMap, List.flatMap_cons, List.pure_def,
    List.cons_append, List.nil_append, e]
  exact List.Perm.refl _

/-- Joining two edges at an end, in two diagrams that are equal as diagrams on a skeleton and
whose edges start at different ends and stop at different ends, gives diagrams that are equal
as diagrams on a skeleton. -/
theorem Same.fuse {d d' : Diagram σ} (h : Same d d') (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    (ε : End) : Same (fuse ε d) (fuse ε d') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hI : d'.strandInto ε = d.strandInto ε :=
    (find?_eq_of_perm h5.symm fun a ha b hb pa pb =>
      List.inj_on_of_nodup_map ht ha hb
        ((of_decide_eq_true pa : a.2.2 = ε).trans (of_decide_eq_true pb : b.2.2 = ε).symm)).symm
  have hF : d'.strandFrom ε = d.strandFrom ε :=
    (find?_eq_of_perm h5.symm fun a ha b hb pa pb =>
      List.inj_on_of_nodup_map hs ha hb
        ((of_decide_eq_true pa : a.1 = ε).trans (of_decide_eq_true pb : b.1 = ε).symm)).symm
  cases hx : d.strandInto ε with
  | none =>
    rw [fuse_of_strandInto_eq_none hx, fuse_of_strandInto_eq_none (hI.trans hx)]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [fuse_of_strandFrom_eq_none hy, fuse_of_strandFrom_eq_none (hF.trans hy)]
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    | some y =>
      by_cases hxy : x = y
      · subst hxy
        rw [fuse_of_eq hx hy, fuse_of_eq (hI.trans hx) (hF.trans hy)]
        exact ⟨h1, h2, h3, h4, h5.erase x, h6.cons _⟩
      · rw [fuse_of_ne hx hy hxy, fuse_of_ne (hI.trans hx) (hF.trans hy) hxy]
        exact ⟨h1, h2, h3, h4, ((h5.erase x).erase y).cons _, h6⟩

/-- Joining edges at several ends, in two diagrams that are equal as diagrams on a skeleton and
whose edges start at different ends and stop at different ends, gives diagrams that are equal
as diagrams on a skeleton. -/
theorem Same.foldr_fuse {d d' : Diagram σ} (h : Same d d') (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) (εs : List End) :
    Same (εs.foldr Diagram.fuse d) (εs.foldr Diagram.fuse d') := by
  induction εs with
  | nil => exact h
  | cons ε εs ih =>
    exact ih.fuse (nodup_foldr_fuse εs hs ht).1 (nodup_foldr_fuse εs hs ht).2 ε

/-- A mark put last on the edge that stops at an end or first on the edge that starts there:
once the two edges are joined at this end, the two diagrams are equal as diagrams on a
skeleton. -/
theorem same_fuse_appendAt_prependAt {ε : End} {d : Diagram σ} (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) (h1 : ε ∈ d.stops) (h2 : ε ∈ d.starts) (m : Mark) :
    Same (fuse ε (appendAt ε m d)) (fuse ε (prependAt ε m d)) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (strandInto_isSome_iff.2 h1)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (strandFrom_isSome_iff.2 h2)
  have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
  have hxe : x.2.2 = ε := by simpa using List.find?_some hx
  have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
  have hye : y.1 = ε := by simpa using List.find?_some hy
  have hnd : d.strands.Nodup := List.Nodup.of_map _ hs
  have uA : ∀ s ∈ d.strands, s.2.2 = ε → s = x := fun s hs' e =>
    List.inj_on_of_nodup_map ht hs' hxm (e.trans hxe.symm)
  have uP : ∀ s ∈ d.strands, s.1 = ε → s = y := fun s hs' e =>
    List.inj_on_of_nodup_map hs hs' hym (e.trans hye.symm)
  obtain ⟨gA, hgA⟩ : ∃ gA : Strand → Strand,
      gA = fun s => if s.2.2 = ε then (s.1, s.2.1 ++ [m], s.2.2) else s := ⟨_, rfl⟩
  obtain ⟨gP, hgP⟩ : ∃ gP : Strand → Strand,
      gP = fun s => if s.1 = ε then (s.1, m :: s.2.1, s.2.2) else s := ⟨_, rfl⟩
  have hA1 : ∀ s, (gA s).1 = s.1 := fun s => by rw [hgA]; dsimp only; split_ifs <;> rfl
  have hA2 : ∀ s, (gA s).2.2 = s.2.2 := fun s => by rw [hgA]; dsimp only; split_ifs <;> rfl
  have hP1 : ∀ s, (gP s).1 = s.1 := fun s => by rw [hgP]; dsimp only; split_ifs <;> rfl
  have hP2 : ∀ s, (gP s).2.2 = s.2.2 := fun s => by rw [hgP]; dsimp only; split_ifs <;> rfl
  have eA : appendAt ε m d = d.edit gA id := by
    rw [hgA]
    exact setStrands_map _ d
  have eP : prependAt ε m d = d.edit gP id := by
    rw [hgP]
    exact setStrands_map _ d
  have hxA : (appendAt ε m d).strandInto ε = some (gA x) := by
    rw [eA, strandInto_edit _ (fun s => ⟨hA1 s, hA2 s⟩), hx]
    rfl
  have hyA : (appendAt ε m d).strandFrom ε = some (gA y) := by
    rw [eA, strandFrom_edit _ (fun s => ⟨hA1 s, hA2 s⟩), hy]
    rfl
  have hxP : (prependAt ε m d).strandInto ε = some (gP x) := by
    rw [eP, strandInto_edit _ (fun s => ⟨hP1 s, hP2 s⟩), hx]
    rfl
  have hyP : (prependAt ε m d).strandFrom ε = some (gP y) := by
    rw [eP, strandFrom_edit _ (fun s => ⟨hP1 s, hP2 s⟩), hy]
    rfl
  have fA : ∀ s ∈ d.strands, s ≠ x → gA s = s := fun s hs' hne => by
    rw [hgA]
    exact if_neg fun e => hne (uA s hs' e)
  have fP : ∀ s ∈ d.strands, s ≠ y → gP s = s := fun s hs' hne => by
    rw [hgP]
    exact if_neg fun e => hne (uP s hs' e)
  have sA : (appendAt ε m d).strands = d.strands.map gA := by rw [eA]; rfl
  have sP : (prependAt ε m d).strands = d.strands.map gP := by rw [eP]; rfl
  have cA : (d.strands.map gA).erase (gA x) = d.strands.erase x := by
    rw [← map_erase_of_find? gA (fun s : Strand => decide (s.2.2 = ε)) d.strands x (by
      have e : (fun b => decide ((gA b).2.2 = ε)) = fun s : Strand => decide (s.2.2 = ε) :=
        funext fun s => by rw [hA2 s]
      rw [e]
      exact hx)]
    exact (List.map_congr_left fun s hs' =>
      fA s (List.mem_of_mem_erase hs') ((List.Nodup.mem_erase_iff hnd).1 hs').1).trans
      (List.map_id _)
  have cP : (d.strands.map gP).erase (gP x) = (d.strands.erase x).map gP :=
    (map_erase_of_find? gP (fun s : Strand => decide (s.2.2 = ε)) d.strands x (by
      have e : (fun b => decide ((gP b).2.2 = ε)) = fun s : Strand => decide (s.2.2 = ε) :=
        funext fun s => by rw [hP2 s]
      rw [e]
      exact hx)).symm
  by_cases hxy : x = y
  · subst hxy
    have cP' : (d.strands.erase x).map gP = d.strands.erase x :=
      (List.map_congr_left fun s hs' =>
        fP s (List.mem_of_mem_erase hs') ((List.Nodup.mem_erase_iff hnd).1 hs').1).trans
        (List.map_id _)
    have gx : (gA x).2.1 = x.2.1 ++ [m] := by rw [hgA]; dsimp only; rw [if_pos hxe]
    have gx' : (gP x).2.1 = m :: x.2.1 := by rw [hgP]; dsimp only; rw [if_pos hye]
    rw [fuse_of_eq hxA hyA, fuse_of_eq hxP hyP, sA, sP, cA, cP, cP', gx, gx']
    exact ⟨rfl, rfl, rfl, rfl, List.Perm.refl _,
      perm_cycles_cons (List.isRotated_append (l := [m]) (l' := x.2.1)) d.loops⟩
  · have hx1 : x.1 ≠ ε := fun e => hxy (uP x hxm e)
    have hy2 : y.2.2 ≠ ε := fun e => hxy (uA y hym e).symm
    have gy : gA y = y := fA y hym (Ne.symm hxy)
    have gx : gP x = x := fP x hxm hxy
    have gx' : gA x = (x.1, x.2.1 ++ [m], x.2.2) := by rw [hgA]; dsimp only; rw [if_pos hxe]
    have gy' : gP y = (y.1, m :: y.2.1, y.2.2) := by rw [hgP]; dsimp only; rw [if_pos hye]
    have hneA : gA x ≠ gA y := by
      rw [gy]
      intro e
      exact hy2 ((congrArg (fun s : Strand => s.2.2) e).symm.trans ((hA2 x).trans hxe))
    have hneP : gP x ≠ gP y := by
      rw [gx]
      intro e
      exact hx1 ((congrArg (fun s : Strand => s.1) e).trans ((hP1 y).trans hye))
    have cP' : ((d.strands.erase x).map gP).erase (gP y) = (d.strands.erase x).erase y := by
      rw [← map_erase_of_find? gP (fun s : Strand => decide (s.1 = ε)) (d.strands.erase x) y (by
        have e : (fun b => decide ((gP b).1 = ε)) = fun s : Strand => decide (s.1 = ε) :=
          funext fun s => by rw [hP1 s]
        rw [e]
        exact find?_erase_of_ne _ d.strands y x hy hxy)]
      exact (List.map_congr_left fun s hs' =>
        fP s (List.mem_of_mem_erase (List.mem_of_mem_erase hs'))
          ((List.Nodup.mem_erase_iff (hnd.erase x)).1 hs').1).trans (List.map_id _)
    rw [fuse_of_ne hxA hyA hneA, fuse_of_ne hxP hyP hneP, sA, sP, cA, cP, cP', gy, gx]
    refine Same.of_eq ?_
    rw [gx', gy']
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl

/-- A mark put last on the edge that stops at one of several ends or first on the edge that
starts there: once the edges are joined at these ends, the two diagrams are equal as diagrams
on a skeleton. -/
theorem same_foldr_fuse_appendAt_prependAt {εs : List End} (hn : εs.Nodup) {ε : End}
    (hε : ε ∈ εs) (m : Mark) {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    (hm : ∀ e ∈ εs, e ∈ d.starts ∧ e ∈ d.stops) :
    Same (εs.foldr fuse (appendAt ε m d)) (εs.foldr fuse (prependAt ε m d)) := by
  induction εs with
  | nil => exact absurd hε List.not_mem_nil
  | cons ε₁ εs ih =>
    have hn' := List.nodup_cons.1 hn
    rw [List.foldr_cons, List.foldr_cons]
    by_cases h : ε ∈ εs
    · have hA := nodup_foldr_fuse εs (d := appendAt ε m d) (by rw [starts_appendAt]; exact hs)
        (by rw [stops_appendAt]; exact ht)
      exact (ih hn'.2 h fun e he => hm e (List.mem_cons_of_mem _ he)).fuse hA.1 hA.2 ε₁
    · have he : ε = ε₁ := by
        rcases List.mem_cons.1 hε with e | e
        · exact e
        · exact absurd e h
      subst he
      rw [foldr_fuse_appendAt h, foldr_fuse_prependAt h]
      have hnd := nodup_foldr_fuse εs hs ht
      have hmem := mem_foldr_fuse hn'.2 hs ht (fun e he => hm e (List.mem_cons_of_mem _ he)) ε
      exact same_fuse_appendAt_prependAt hnd.1 hnd.2
        (hmem.2.2 ⟨(hm ε List.mem_cons_self).2, h⟩)
        (hmem.1.2 ⟨(hm ε List.mem_cons_self).1, h⟩) m

end Diagram

end WFoamB
