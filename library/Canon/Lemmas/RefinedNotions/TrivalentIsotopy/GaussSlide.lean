import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GaussMoves
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.MoveRewritten
import Canon.Lemmas.WFoam.SKTG.Plane.Slide

/-!
# A strand of a picture that moves across a vertex and its Gauss diagram

A strand that passes over, or under, the edge below a vertex passes over, or under, the two edges
above it instead. This is the fourth move of Reidemeister for the Gauss diagram of the picture.

## Main results

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `away_gauss`: the directions of the edges at the vertices of a picture.
* `exists_follows_of_slid`: the values on the two sides of the move.
* `isRewritten_slide`: the fourth move of Reidemeister.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {t : List (TangleEnd Label)} {w w' : Picture [] t}
  {B C : List (SimpleTangle Label Vertex)} {p q : List (TangleEnd Label)}

/-- An edge starts at a leg of a vertex of a picture exactly when the vertex says so. -/
theorem away_gauss (hw : IsNumbered w) {k : Vertex} (hk : k ∈ couponsOf w.1) (l : Leg) :
    away (gauss w) (End.leg k.number l) = k.away l := by
  rw [Bool.eq_iff_iff]
  exact strandFrom_isSome_iff.trans ((hw.leg_mem_iff (b := false) hk).trans (by simp))

/-- The number of a crossing of a picture after a strand has moved across a vertex. The strand
crosses one edge below the vertex, at the crossing `n`, or two edges above it, at the crossings `n`
and `n + 1`, which are called `N` and `n` before. -/
def slideName (n N c : ℕ) : ℕ :=
  if c < n then c else if c = n then n + 1 else if c = N then n else c + 1

theorem slideName_of_lt {n N c : ℕ} (h : c < n) : slideName n N c = c :=
  if_pos h

theorem slideName_self (n N : ℕ) : slideName n N n = n + 1 := by
  simp [slideName]

theorem slideName_last {n N : ℕ} (h : n < N) : slideName n N N = n := by
  simp [slideName, h.ne', h.not_gt]

theorem slideName_add {n N i : ℕ} (h : n + 1 + i < N) :
    slideName n N (n + 1 + i) = n + 2 + i := by
  unfold slideName
  split_ifs <;> omega

theorem map_range_slideName {n N : ℕ} (h : n < N) :
    ((List.range (N + 1)).map (slideName n N)).Perm (List.range (N + 1)) := by
  refine List.Subperm.perm_of_length_le (List.Nodup.subperm
    (List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range) fun b hb => ?_) (by simp)
  · rw [List.mem_range] at ha hb
    unfold slideName at hab
    split_ifs at hab <;> omega
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_range] at ha ⊢
    unfold slideName
    split_ifs <;> omega

theorem getElem?_slideName {β : Type*} {X Z : List β} {r s₁ s₂ : β} {n N c : ℕ} (hn : X.length = n)
    (hN : N = n + 1 + Z.length) (hc : c ≤ N) : (X ++ [s₂, s₁] ++ Z)[slideName n N c]? =
      ((X ++ [r] ++ Z).set n s₁ ++ [s₂])[c]? := by
  subst hn hN
  have h1 : (X ++ [r] ++ Z).set X.length s₁ ++ [s₂] = X ++ (s₁ :: (Z ++ [s₂])) := by simp
  have h2 : ∀ (Y : List β) i, (X ++ Y)[X.length + i]? = Y[i]? := fun Y i => by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [h1, List.append_assoc]
  unfold slideName
  split_ifs with h3 h4 h5
  · rw [List.getElem?_append_left h3, List.getElem?_append_left h3]
  · subst h4
    exact (h2 _ 1).trans (h2 (s₁ :: (Z ++ [s₂])) 0).symm
  · rw [h5, Nat.add_assoc, h2, Nat.add_comm 1]
    exact (h2 _ 0).trans (by simp)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show X.length + 1 ≤ c by omega)
    rw [show X.length + 1 + i + 1 = X.length + (i + 2) by omega, h2,
      show X.length + 1 + i = X.length + (i + 1) by omega, h2]
    exact (List.getElem?_append_left (l₁ := Z) (l₂ := [s₂]) (i := i) (by omega)).symm

theorem ends_relabel_slide (up : Bool) (v : ℕ) (l : Leg) (c : ℕ) (f : ℕ → ℕ) (cs : List Bool)
    (d : Diagram Bool) : ((slide up v l c d).relabel f cs).ends = d.ends ∧
      ((slide up v l c d).relabel f cs).vertices = d.vertices ∧
      ((slide up v l c d).relabel f cs).caps = d.caps ∧
      ((slide up v l c d).relabel f cs).chords = cs ∧
      ∀ b, sides b ((slide up v l c d).relabel f cs) = sides b d := by
  refine ⟨rfl, rfl, rfl, rfl, fun b => ?_⟩
  rw [slide_eq_slid]
  have h1 : ∀ (d : Diagram Bool) (cs : List Bool), sides b (d.relabel f cs) = sides b d :=
    fun d cs => by simp [sides, Diagram.relabel, reword, Function.comp_def]
  have h2 : ∀ (d : Diagram Bool) (cs : List Bool), sides b (d.setChords cs) = sides b d :=
    fun d cs => rfl
  have h3 : ∀ (d : Diagram Bool) (W : Mark → List Mark), sides b (d.bindMarks W) = sides b d :=
    fun d cs => by simp [sides, bindMarks, setStrands, setLoops, Function.comp_def]
  rw [h1, h2, slid, sides_insertAt, sides_insertAt, h3]

/-- The marks on a closed component after words are put in place of the marks. -/
theorem exists_of_mem_loops {d : Diagram Bool} {W : Mark → List Mark} {g : End → List Mark}
    {cs cs' : List Bool} {f : ℕ → ℕ} {j : ℕ}
    (hj : j < ((d.dress W g cs).relabel f cs').loops.length) {x : Mark}
    (hx : x ∈ ((d.dress W g cs).relabel f cs').loops[j]) :
    ∃ hj : j < d.loops.length, ∃ y ∈ d.loops[j], ∃ z ∈ W y, z.map f = x := by
  have h1 : ((d.dress W g cs).relabel f cs').loops =
    (d.loops.map fun w => w.flatMap W).map (List.map (Mark.map f)) := rfl
  simp only [h1, List.length_map, List.getElem_map, List.mem_map, List.mem_flatMap] at hj hx
  obtain ⟨z, ⟨y, hy, hz⟩, rfl⟩ := hx
  exact ⟨hj, y, hy, z, hz, rfl⟩

/-- Values that fit a word fit every part of it. -/
theorem FitsWord.exists_local {α : Type*} {ι : α → α} {F : Mark → Bool → α} {E : End → α}
    {M : List (SimpleTangle Label Vertex)} {u v : List α} (hM : M ≠ [])
    (h : FitsWord ι F E 0 (B ++ M.map (Layer.whisker p q) ++ C) u v) :
    ∃ u v, FitsWord ι F E (crossed B).length M u v := by
  obtain ⟨m, h, -⟩ := fitsWord_append.1 h
  obtain ⟨m', -, h⟩ := fitsWord_append.1 h
  obtain ⟨-, -, u, v, -, -, h, -⟩ := (fitsWord_whisker hM).1 h
  exact ⟨u, v, Nat.zero_add (crossed B).length ▸ h⟩

/-- Values that follow a diagram in which a strand crosses two edges of a vertex give values that
follow the diagram in which it crosses the third edge. -/
theorem exists_follows_of_slid {α : Type*} {ι : α → α} (hι : Function.Involutive ι)
    {up : Bool} {v c N : ℕ} {e : Diagram Bool} (hA : Around up v c N e) (l : Leg) (q : Bool)
    (cs cs' : List Bool) {F : Mark → Bool → α} {E : End → α}
    (h : Follows ι F E E (e.dress (fun z => if z = pieceMark up c then pair up q c N else [z])
      (fun ε => if ε = End.leg v (l + 1) then [legMark up c] else
        if ε = End.leg v (l + 2) then [legMark up N] else []) cs')) :
    ∃ (F' : Mark → Bool → α) (E' : End → α),
      Follows ι F' E' E' (e.dress (fun z => [z])
        (fun ε => if ε = End.leg v l then [legMark up c] else []) cs) ∧
      (∀ x, x ≠ pieceMark up c → x ≠ legMark up c → F' x = F x) ∧
      (∀ ε, (∀ j, ε ≠ End.leg v j) → E' ε = E ε) ∧
      (F' (pieceMark up c) (!q) = F (pieceMark up c) (!q) ∧
        F' (pieceMark up c) q = F (pieceMark up N) q ∧
        F (pieceMark up N) (!q) = ι (F (pieceMark up c) q)) ∧
      (F' (legMark up c) (away e (End.leg v l)) = E (End.leg v l)) ∧
      (E' (End.leg v (l + 1)) = F (legMark up c) (away e (End.leg v (l + 1))) ∧
        F (legMark up c) (!away e (End.leg v (l + 1))) = ι (E (End.leg v (l + 1)))) ∧
      (E' (End.leg v (l + 2)) = F (legMark up N) (away e (End.leg v (l + 2))) ∧
        F (legMark up N) (!away e (End.leg v (l + 2))) = ι (E (End.leg v (l + 2)))) := by
  have he : e.HasSkeleton := hA.ends_perm
  have hne : ∀ {i j : Leg}, i ≠ j → End.leg v i ≠ End.leg v j := fun h e => h ((leg_ne v _ _).1 e)
  have h01 : l ≠ l + 1 := by fin_cases l <;> decide
  have h02 : l ≠ l + 2 := by fin_cases l <;> decide
  have h12 : l + 2 ≠ l + 1 := by fin_cases l <;> decide
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (follows_slid hι he hA.pieceMark_mem (hA.leg_mem (l + 1))
    (hA.leg_mem (l + 2)) (hne h12) cs').1 h
  have hm : legMark up c ∉ e.marks := fun h => (hA.mark_lt h).2 rfl
  have hpl : pieceMark up c ≠ legMark up c := (legMark_ne_pieceMark up c c).symm
  refine ⟨_, _, h4.crossed hι he hm (hA.leg_mem l) (E (End.leg v l)) cs, fun x h5 h6 => ?_,
    fun ε hε => ?_, ⟨?_, ?_, h3⟩, ?_, ⟨?_, h1⟩, ?_, h2⟩
  · funext i
    simp [Function.update_of_ne h6, merged, h5]
  · simp [beyond, hε]
  · simp [Function.update_of_ne hpl, merged]
  · simp [Function.update_of_ne hpl, merged]
  · simp [beyond, hne h01, hne h02]
  · simp [Function.update_of_ne (hne h01.symm), beyond]
  · simp [Function.update_of_ne (hne h02.symm), beyond, hne h12]

/-- The crossing of a strand with the edge below a vertex is next to the vertex. -/
theorem nextTo_node (hw : IsNumbered w) {z : TangleEnd Label} {o : Bool} {k : Vertex}
    (e : w.1 = B ++ (Layer.pass z o [] k.bot ++ [([], Piece.node k, [z])]).map
      (Layer.whisker p q) ++ C) {n : ℕ} (hn : (crossed B).length = n) :
    n < (gauss w).chords.length ∧ k.number < (gauss w).vertices.length ∧
      NextTo (legMark o n) (End.leg k.number 0) (gauss w) := by
  have hnc : n < (crossed w.1).length := by
    rw [e, crossed_append, crossed_append, crossed_whisker, List.length_append, List.length_append,
      hn]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.one_pos) (Nat.le_add_right _ _)
  have hkw : k ∈ couponsOf w.1 := by
    rw [e, couponsOf_append, couponsOf_append, couponsOf_whisker]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hvl : k.number < (gauss w).vertices.length := by
    have h3 := hw.vertices.mem_iff.1 (List.mem_map_of_mem hkw)
    simpa [length_vertices_gauss] using h3
  refine ⟨by rwa [length_chords_gauss], hvl,
    nextTo_of_follows (isOpen_of_valid hw.valid hw.wen_notMem)
      (legMark_eq o n ▸ hw.pieceMark_mem_iff.2 hnc)
      (hw.valid.1.mem_iff.2 (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨k.number, List.mem_range.2 hvl, by simp⟩))))
      fun α ι F E hι hF => ?_⟩
  have h3 : FitsWord ι F E 0 w.1 [] (topRow E t.length) := (hw.follows_gauss_iff hι).1 hF
  rw [e] at h3
  obtain ⟨u, v, h4⟩ := h3.exists_local (by simp)
  rw [fitsWord_slide', hn] at h4
  have h5 : ((gauss w).strandFrom (End.leg k.number 0)).isSome = k.away 0 := away_gauss hw hkw 0
  rw [h5, h4.2.2, hι]

/-- **A strand is moved across a vertex**, from the edge below it to the edges above. -/
theorem isRewritten_slide (ht : t.length = 1 ∨ t.length = 2) (hw : IsNumbered w)
    (hw' : IsNumbered w') (hlen : (gauss w').loops.length = (gauss w).loops.length)
    {z : TangleEnd Label} {o : Bool} {k : Vertex}
    (e : w.1 = B ++ (Layer.pass z o [] k.bot ++ [([], Piece.node k, [z])]).map
      (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ (([z], Piece.node k, []) :: Layer.pass z o [] k.top).map
      (Layer.whisker p q) ++ C) {n : ℕ} (hn : (crossed B).length = n) :
    IsRewritten (slide o k.number 0 n (gauss w)) (gauss w') := by
  have hkl : (Layer.pass z o [] k.bot ++ [([], Piece.node k, [z])] :
    List (SimpleTangle Label Vertex)) ≠ [] := by simp [Vertex.bot, Layer.pass]
  have h1 : crossed w.1 = crossed B ++ [(z, (.edge, !k.away 0), o)] ++ crossed C := by
    rw [e, crossed_append, crossed_append, crossed_whisker]
    rfl
  have h2 : crossed w'.1 =
      crossed B ++ [(z, (.edge, k.away 2), o), (z, (.edge, k.away 1), o)] ++ crossed C := by
    rw [e', crossed_append, crossed_append, crossed_whisker]
    rfl
  have hv1 : couponsOf w.1 = couponsOf B ++ [k] ++ couponsOf C := by
    rw [e, couponsOf_append, couponsOf_append, couponsOf_whisker]
    rfl
  have hv2 : couponsOf w'.1 = couponsOf B ++ [k] ++ couponsOf C := by
    rw [e', couponsOf_append, couponsOf_append, couponsOf_whisker]
    rfl
  have hp := (hw.isDiagram ht).isPlain
  have hN : (gauss w).chords.length = n + 1 + (crossed C).length := by
    rw [length_chords_gauss, h1, List.length_append, List.length_append, hn]
    rfl
  have hnN : n < (gauss w).chords.length := by omega
  have hkw : k ∈ couponsOf w.1 := by simp [hv1]
  have haw := away_gauss hw hkw
  obtain ⟨-, hvl, hx⟩ := nextTo_node hw e hn
  obtain ⟨hA, hd, hd'⟩ := hp.eq_dress_slide hvl (by omega) hx
  have hsv := (hp.slide hvl (by omega) hx).valid
  have hsg : sgn (gauss w) n = ((z.2 == !k.away 0) == o) := by
    unfold sgn
    rw [chords_gauss, h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.append_assoc,
      List.getElem?_append_right hn.le, hn, Nat.sub_self]
    rfl
  have hq : ((sgn (gauss w) n == away (gauss w) (End.leg k.number 0)) == o) = !z.2 := by
    have h4 : ∀ a b o : Bool, ((((a == !b) == o) == b) == o) = !a := by decide
    rw [hsg, haw, h4]
  have hcr : ∀ c < (gauss w).chords.length, c ≠ n →
      (crossed w'.1)[slideName n (gauss w).chords.length c]? = (crossed w.1)[c]? := by
    intro c hc hcn
    rw [h2, getElem?_slideName hn hN hc.le, ← h1, List.getElem?_append_left, List.getElem?_set_ne
      hcn.symm]
    rwa [List.length_set, ← length_chords_gauss]
  have hcw : (crossed w.1)[n]? = some (z, (.edge, !k.away 0), o) := by simp [h1, ← hn]
  have hcw₁ : (crossed w'.1)[n + 1]? = some (z, (.edge, k.away 1), o) := by simp [h2, ← hn]
  have hcw₂ : (crossed w'.1)[n]? = some (z, (.edge, k.away 2), o) := by simp [h2, ← hn]
  have hcs : (slide o k.number 0 n (gauss w)).chords.length = (gauss w).chords.length + 1 := by
    rw [hd', chords_dress, List.length_append, List.length_set]
    rfl
  have hN' : (gauss w').chords.length = (gauss w).chords.length + 1 := by
    rw [hN, length_chords_gauss, h2, List.length_append, List.length_append, hn]
    simp
    omega
  have hm : ((slide o k.number 0 n (gauss w)).relabel (slideName n (gauss w).chords.length)
      (gauss w').chords).marks.Perm (gauss w').marks := by
    have h3 : ∀ d : Diagram Bool, (d.relabel (slideName n (gauss w).chords.length)
      (gauss w').chords).marks = d.marks.map (Mark.map (slideName n (gauss w).chords.length)) :=
        fun d => marks_mapMarks _ d
    rw [h3]
    refine ((hp.slide hvl (by omega) hx).marks_perm.map _).trans
      ((map_allMarks ?_).trans hw'.marks_perm.symm)
    rw [hcs, hN']
    exact map_range_slideName (by omega)
  rw [hq] at hd'
  have hrel : Relisted ((slide o k.number 0 n (gauss w)).relabel
      (slideName n (gauss w).chords.length) (gauss w').chords) (gauss w') := by
    have h3 := ends_relabel_slide o k.number 0 n (slideName n (gauss w).chords.length)
      (gauss w').chords (gauss w)
    rw [hd'] at h3 hm ⊢
    generalize dropLegMark o n (gauss w) = d at *
    have hl : (gauss w).loops = d.loops := by
      conv_lhs => rw [hd]
      change d.loops.map (fun w => w.flatMap fun z => [z]) = d.loops
      simp
    refine relisted_of_fits hw hw' (by rw [hv1, hv2]) hlen h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 hm
      h3.2.2.2.2 ?_ (fun j hj x hx => ?_) fun α ι F E hι hF => ?_
    · rw [hl]
      simp [Diagram.relabel, reword, dress]
    · obtain ⟨hj', y, hy, y', hy', rfl⟩ := exists_of_mem_loops hj hx
      have h4 : colour w.1 y = .loop j := hw.colour_of_mem (hl ▸ hj') (by simpa only [hl] using hy)
      obtain ⟨⟨c, hc, hyc⟩, hyl⟩ := hA.mark_lt (mem_marks.2 (Or.inr ⟨_, List.getElem_mem hj', hy⟩))
      obtain ⟨o', rfl⟩ : ∃ o', y = pieceMark o' c := hyc.elim (⟨true, ·⟩) (⟨false, ·⟩)
      rw [← h4]
      by_cases hcn : c = n
      · obtain rfl : o' = o := Bool.ne_not.1 fun h => hyl (by rw [h, hcn, legMark_eq])
        rw [hcn, if_pos rfl] at hy'
        have h5 : y' = pieceMark o' n ∨ y' = pieceMark o' (gauss w).chords.length := by
          unfold pair at hy'
          split_ifs at hy' <;> simpa [or_comm] using hy'
        rw [hcn, (colour_of_getElem? hcw).1]
        rcases h5 with rfl | rfl
        · rw [map_pieceMark, slideName_self, (colour_of_getElem? hcw₁).1]
        · rw [map_pieceMark, slideName_last (by omega), (colour_of_getElem? hcw₂).1]
      · rw [if_neg fun h => hcn (pieceMark_eq_iff.1 h).2, List.mem_singleton] at hy'
        rw [hy', map_pieceMark]
        have h5 := hcr c hc hcn
        cases o'
        · change colour w'.1 (Mark.under _) = colour w.1 (Mark.under c)
          simp only [colour, h5]
        · change colour w'.1 (Mark.over _) = colour w.1 (Mark.over c)
          simp only [colour, h5]
    · have hloc := exists_follows_of_slid hι hA 0 (!z.2) (gauss w).chords _ (follows_mapMarks.1 hF)
      rw [← hd] at hloc
      obtain ⟨F', E', h5, h6, h7, ⟨h8, h9, h10⟩, h11, ⟨h12, h13⟩, h14, h15⟩ := hloc
      have ha : ∀ l, away d (End.leg k.number l) = k.away l := fun l => by
        rw [← haw l]
        conv_rhs => rw [hd, away_dress]
      simp only [map_pieceMark, map_legMark, slideName_self, slideName_last hnN, ha, Bool.not_not,
        zero_add] at h8 h9 h10 h11 h12 h13 h14 h15
      have h16 : FitsWord ι F' E' 0 w.1 [] (topRow E' t.length) := (hw.follows_gauss_iff hι).1 h5
      have h17 : topRow E' t.length = topRow E t.length :=
        List.map_congr_left fun i _ => h7 _ fun j => Sum.inl_ne_inr
      rw [h17, e] at h16
      rw [e']
      refine FitsWord.change hkl (fun i hi o' => ?_) (fun i hi o' => ?_) (fun k' hk' i => ?_)
        (fun u v h => ?_) h16
      · rw [hn] at hi
        have h18 : ∀ o', pieceMark o' i ≠ pieceMark o n := fun o' h => by
          have := (pieceMark_eq_iff.1 h).2
          omega
        rw [h6 _ (h18 _) fun h => ?_, map_pieceMark, slideName_of_lt hi]
        rw [legMark_eq, pieceMark_eq_iff] at h
        omega
      · change F (pieceMark o' ((crossed B).length + 2 + i)) =
          F' (pieceMark o' ((crossed B).length + 1 + i))
        rw [hn, h6 _ (fun h => ?_) fun h => ?_, map_pieceMark, slideName_add (by omega)]
        · have := (pieceMark_eq_iff.1 h).2
          omega
        · rw [legMark_eq, pieceMark_eq_iff] at h
          omega
      · refine (h7 _ fun j h => ?_).symm
        have h18 : k'.number = k.number := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1
        have h19 := hw.nodup_numbers
        rw [hv1, List.append_assoc] at h19
        exact (List.nodup_cons.1 ((List.perm_middle.map _).nodup_iff.1 h19)).1
          (h18 ▸ List.mem_map_of_mem hk')
      · rw [hn, fitsWord_slide'] at h
        rw [hn, fitsWord_slide]
        obtain ⟨rfl, rfl, -⟩ := h
        rw [h8, h9, h11, h12, h14, h10, hι]
        exact ⟨rfl, rfl, h15, h13, rfl⟩
  refine (isRewritten_relabel hsv (valid_of_relisted (ChordRel.relisted_symm hrel) hw'.valid)
    fun c hc => ?_).tail (Or.inl hrel)
  rw [hcs] at hc
  rw [chords_gauss w', h2, List.map_append, List.map_append]
  refine (getElem?_slideName (r := (z.2 == !k.away 0) == o) (by simpa using hn) (by simpa using hN)
    (by omega)).trans ?_
  have h4 : ∀ a b c o : Bool, ((a == c) == o) =
    if b != c then (a == !b) == o else !((a == !b) == o) := by decide
  rw [hd', chords_dress, hsg, haw, haw, haw, ← h4, ← h4, chords_gauss w, h1, List.map_append,
    List.map_append]
  rfl

end RefinedNotions.TrivalentIsotopy
