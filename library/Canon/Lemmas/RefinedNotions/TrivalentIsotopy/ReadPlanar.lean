import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Values
import Canon.Lemmas.WFoam.SKTG.Plane.Rules

/-!
# The Gauss diagram of a numbered picture is planar

A flow on the Gauss diagram of a picture is a flow on the strands that meet the horizontal lines
between its simple tangles. The region on the left of a line gets the height zero, and every strand
lowers the height by its flow. These heights fit at the crossings, extrema and vertices, so every
flow lifts to heights on the two sides of the pieces.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.heights`: the heights between the strands of a row.

## Main results

* `RefinedNotions.TrivalentIsotopy.exists_heights`: the heights for a flow fit a picture.
* `RefinedNotions.TrivalentIsotopy.IsNumbered.isDiagram`: the Gauss diagram of a numbered picture with
  one or two ends is a plane diagram.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

/-- The heights on the left and on the right of the strands of a row with the flow `u` upwards, from
the height `h` on. -/
def heights : ℚ → List ℚ → List (ℚ × ℚ)
  | _, [] => []
  | h, x :: u => (h, h - x) :: heights (h - x) u

variable {F : Mark → Bool → ℚ} {E : End → ℚ} {h : ℚ} {u v : List ℚ} {c : ℕ}

theorem heights_append : heights h (u ++ v) = heights h u ++ heights (h - u.sum) v := by
  induction u generalizing h with
  | nil => simp [heights]
  | cons x u ih => simp [heights, ih, sub_sub]

theorem length_heights : (heights h u).length = u.length := by
  induction u generalizing h with
  | nil => rfl
  | cons x u ih => simp [heights, ih]

/-- The sign of a crossing of a word of simple tangles. -/
def crossingSign (x : TangleEnd Label × TangleEnd Label × Bool) : Bool :=
  (x.1.2 == x.2.1.2) == x.2.2

/-- The heights for a flow fit a simple tangle. -/
theorem exists_heights_layer {l : SimpleTangle Label Vertex} (hl : FitsLayer Neg.neg F E c l u v)
    (hc : (crossed [l]).length = 1 → flowRule.crossing true (F (Mark.over c)) (F (Mark.under c)))
    (hv : ∀ k ∈ couponsOf [l], flowRule.vertex (E (End.leg k.number 0)) (E (End.leg k.number 1))
      (E (End.leg k.number 2))) :
    ∃ (F' : Mark → Bool → ℚ × ℚ) (E' : End → ℚ × ℚ),
      FitsLayer Prod.swap F' E' c l (heights h u) (heights h v) ∧
      (∀ x ∈ crossed [l],
        sideRule.crossing (crossingSign x) (F' (Mark.over c)) (F' (Mark.under c)) ∧
          ∀ i, (F' (Mark.over c) i).1 - (F' (Mark.over c) i).2 = F (Mark.over c) i ∧
            (F' (Mark.under c) i).1 - (F' (Mark.under c) i).2 = F (Mark.under c) i) ∧
      ∀ k ∈ couponsOf [l], sideRule.vertex (E' (End.leg k.number 0)) (E' (End.leg k.number 1))
        (E' (End.leg k.number 2)) ∧ ∀ j, (E' (End.leg k.number j)).1 - (E' (End.leg k.number j)).2 =
          E (End.leg k.number j) := by
  obtain ⟨x, y, p, q, hx, hy, hpq, rfl, rfl⟩ := hl
  obtain ⟨A, k | a | a | ⟨a, b, o⟩, B⟩ := l
  · obtain ⟨rfl, rfl⟩ := hpq
    have h0 : E (End.leg k.number 0) + E (End.leg k.number 1) + E (End.leg k.number 2) = 0 :=
      hv k (.head _)
    have hne : End.leg k.number 1 ≠ End.leg k.number 0 ∧ End.leg k.number 2 ≠ End.leg k.number 0 ∧
        End.leg k.number 2 ≠ End.leg k.number 1 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [leg_inj]
    refine ⟨fun _ _ => 0, fun e => if e = End.leg k.number 0 then
      (h - x.sum, h - x.sum - E (End.leg k.number 0)) else if e = End.leg k.number 1 then
        (h - x.sum - E (End.leg k.number 0), h - x.sum + E (End.leg k.number 2)) else
        (h - x.sum + E (End.leg k.number 2), h - x.sum), ⟨heights h x,
      heights (h - x.sum - E (End.leg k.number 0)) y, _, _, by rwa [length_heights],
      by rwa [length_heights], ⟨rfl, rfl⟩, ?_, ?_⟩, fun s hs => (by cases hs), fun k' hk' => ?_⟩
    · simp [heights_append, heights, sub_sub]
    · have h1 : h - x.sum + E (End.leg k.number 2) + E (End.leg k.number 1) =
        h - x.sum - E (End.leg k.number 0) := by linarith
      simp [heights_append, heights, hne, h1]
    · obtain rfl := List.mem_singleton.1 hk'
      refine ⟨?_, fun j => ?_⟩
      · simp [sideRule, hne]
      · fin_cases j
        · simp
        · simp [hne]
          linarith
        · simp [hne]
  · obtain ⟨f, rfl, rfl⟩ := hpq
    refine ⟨fun _ _ => 0, fun _ => 0, ⟨heights h x, heights (h - x.sum) y, _, _,
      by rwa [length_heights], by rwa [length_heights], ⟨(h - x.sum, h - x.sum - f), rfl, rfl⟩,
      ?_, ?_⟩, fun s hs => (by cases hs), fun k hk => (by cases hk)⟩
    · simp [heights_append, heights]
    · simp [heights_append]
  · obtain ⟨f, rfl, rfl⟩ := hpq
    refine ⟨fun _ _ => 0, fun _ => 0, ⟨heights h x, heights (h - x.sum) y, _, _,
      by rwa [length_heights], by rwa [length_heights], ⟨(h - x.sum, h - x.sum - f), rfl, rfl⟩,
      ?_, ?_⟩, fun s hs => (by cases hs), fun k hk => (by cases hk)⟩
    · simp [heights_append]
    · simp [heights_append, heights]
  · obtain ⟨rfl, rfl⟩ := hpq
    obtain ⟨a, i⟩ := a
    obtain ⟨b, j⟩ := b
    have h0 : F (pieceMark o c) (!i) + F (pieceMark o c) i + F (legMark o c) (!j) +
        F (legMark o c) j = 0 := by
      have h0 : F (Mark.over c) false + F (Mark.over c) true + F (Mark.under c) false +
        F (Mark.under c) true = 0 := hc rfl
      cases o <;> cases i <;> cases j <;>
        simp only [pieceMark, legMark, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true,
          if_false] <;> linarith
    have hou := ArrowFlow.over_ne_under c c
    have hne : legMark o c ≠ pieceMark o c := by
      cases o <;> simp [legMark, pieceMark, hou, hou.symm]
    refine ⟨fun m e => if m = pieceMark o c then if e = i then
      (h - x.sum - F (pieceMark o c) (!i) - F (legMark o c) (!j),
        h - x.sum + F (legMark o c) j) else
        (h - x.sum, h - x.sum - F (pieceMark o c) (!i)) else if e = j then
        (h - x.sum + F (legMark o c) j, h - x.sum) else
        (h - x.sum - F (pieceMark o c) (!i),
          h - x.sum - F (pieceMark o c) (!i) - F (legMark o c) (!j)), fun _ => 0,
      ⟨heights h x, heights (h - x.sum - F (pieceMark o c) (!i) - F (legMark o c) (!j)) y, _, _,
      by rwa [length_heights], by rwa [length_heights], ⟨rfl, rfl⟩, ?_, ?_⟩,
      fun s hs => ?_, fun k hk => (by cases hk)⟩
    · simp [heights_append, heights, hne, sub_sub]
    · have h1 : h - x.sum + F (legMark o c) j + F (pieceMark o c) i =
        h - x.sum - F (pieceMark o c) (!i) - F (legMark o c) (!j) := by linarith
      simp [heights_append, heights, hne, h1]
    · obtain rfl : s = ((a, i), (b, j), o) := List.mem_singleton.1 hs
      refine ⟨?_, ?_⟩
      · cases o <;> cases i <;> cases j <;>
          simp [crossingSign, sideRule, legMark, pieceMark, hou, hou.symm]
      · cases o <;> cases i <;> cases j <;>
          simp [legMark, pieceMark, hou, hou.symm] at h0 ⊢ <;> linarith

/-- **The heights for a flow fit a word**, and they obey the rules of heights at its crossings and
vertices. -/
theorem exists_heights {w : List (SimpleTangle Label Vertex)} {rs : List (List ℚ)}
    (hrs : FitsRows Neg.neg F E c w u rs) (hn : ((couponsOf w).map Vertex.number).Nodup)
    (hc : ∀ n < (crossed w).length,
      flowRule.crossing true (F (Mark.over (c + n))) (F (Mark.under (c + n))))
    (hv : ∀ k ∈ couponsOf w, flowRule.vertex (E (End.leg k.number 0)) (E (End.leg k.number 1))
      (E (End.leg k.number 2))) :
    ∃ (F' : Mark → Bool → ℚ × ℚ) (E' : End → ℚ × ℚ),
      FitsRows Prod.swap F' E' c w (heights h u) (rs.map (heights h)) ∧
      (∀ n x, (crossed w)[n]? = some x →
        sideRule.crossing (crossingSign x) (F' (Mark.over (c + n))) (F' (Mark.under (c + n))) ∧ ∀ i,
          (F' (Mark.over (c + n)) i).1 - (F' (Mark.over (c + n)) i).2 = F (Mark.over (c + n)) i ∧
          (F' (Mark.under (c + n)) i).1 - (F' (Mark.under (c + n)) i).2 =
            F (Mark.under (c + n)) i) ∧
      ∀ k ∈ couponsOf w, sideRule.vertex (E' (End.leg k.number 0)) (E' (End.leg k.number 1))
        (E' (End.leg k.number 2)) ∧ ∀ j, (E' (End.leg k.number j)).1 - (E' (End.leg k.number j)).2 =
          E (End.leg k.number j) := by
  induction w generalizing c u rs with
  | nil =>
    obtain rfl : rs = [] := hrs
    exact ⟨fun _ _ => 0, fun _ => 0, rfl, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | cons l w ih =>
    obtain ⟨v, rs, rfl, hl, hr⟩ := hrs
    have hle : (crossed [l]).length ≤ 1 := List.length_filterMap_le _ _
    rw [couponsOf_cons, List.map_append, List.nodup_append] at hn
    have hsign : ∀ n x, (crossed (l :: w))[n]? = some x →
        (crossed [l]).length = 1 ∧ n = 0 ∧ x ∈ crossed [l] ∨
        ∃ m, n = (crossed [l]).length + m ∧ (crossed w)[m]? = some x := by
      intro n x hx
      rw [crossed_cons, List.getElem?_append] at hx
      split_ifs at hx with h1
      · exact Or.inl ⟨by omega, by omega, List.mem_of_getElem? hx⟩
      · exact Or.inr ⟨_, by omega, hx⟩
    rw [crossed_cons, List.length_append] at hc
    rw [couponsOf_cons] at hv ⊢
    obtain ⟨F₁, E₁, hr₁, hF₁, hE₁⟩ := ih hr hn.2.1
      (fun n hn => by simpa only [add_assoc] using hc ((crossed [l]).length + n) (by omega))
      fun k hk => hv k (List.mem_append_right _ hk)
    obtain ⟨F₀, E₀, hl₀, hF₀, hE₀⟩ := exists_heights_layer hl (h := h)
      (fun h1 => hc 0 (by omega)) fun k hk => hv k (List.mem_append_left _ hk)
    classical
    have hF : ∀ n x, Mark.chord x = some (c + (crossed [l]).length + n) →
        ¬((crossed [l]).length = 1 ∧ Mark.chord x = some c) := by
      rintro n x hx ⟨h1, h2⟩
      have := Option.some.inj (hx.symm.trans h2)
      omega
    have hE : ∀ k ∈ couponsOf w, ∀ j, ¬∃ k' ∈ couponsOf [l], ∃ j',
        End.leg k.number j = End.leg k'.number j' := by
      rintro k hk j ⟨k', hk', j', e⟩
      exact hn.2.2 _ (List.mem_map_of_mem hk') _ (List.mem_map_of_mem hk) (leg_inj.1 e).1.symm
    refine ⟨fun x => if (crossed [l]).length = 1 ∧ Mark.chord x = some c then F₀ x else F₁ x,
      fun e => if ∃ k ∈ couponsOf [l], ∃ j, e = End.leg k.number j then E₀ e else E₁ e, ⟨_, _, rfl,
        (fitsLayer_congr (fun h1 o => if_pos ⟨h1, chord_pieceMark o c⟩)
          fun k hk j => if_pos ⟨k, hk, j, rfl⟩).2 hl₀,
        (fitsRows_congr (fun n _ o => if_neg (hF n _ (chord_pieceMark o _)))
          fun k hk j => if_neg (hE k hk j)).2 hr₁⟩, fun n s hs => ?_, fun k hk => ?_⟩
    · obtain ⟨h1, rfl, hs'⟩ | ⟨m, rfl, hs'⟩ := hsign n s hs
      · simpa [h1, Mark.chord] using hF₀ s hs'
      · rw [← add_assoc]
        simp only [if_neg (hF m (Mark.over _) rfl), if_neg (hF m (Mark.under _) rfl)]
        exact hF₁ m s hs'
    · rcases List.mem_append.1 hk with hk | hk
      · have h3 : ∀ j, ∃ k' ∈ couponsOf [l], ∃ j', End.leg k.number j = End.leg k'.number j' :=
          fun j => ⟨k, hk, j, rfl⟩
        simp only [if_pos (h3 _)]
        exact hE₀ k hk
      · simp only [if_neg (hE k hk _)]
        exact hE₁ k hk

/-- The signs of the crossings that are read off a word. -/
theorem chords_read {s : List (TangleEnd Label)} {w : List (SimpleTangle Label Vertex)} :
    (read s w).1.chords = (crossed w).map crossingSign := by
  have key : ∀ (w : List (SimpleTangle Label Vertex)) (R : Reading),
      (w.foldl (readLayer s.length) R).1.chords = R.1.chords ++ (crossed w).map crossingSign := by
    intro w
    induction w with
    | nil => exact fun R => (List.append_nil _).symm
    | cons l w ih =>
      intro R
      rw [List.foldl_cons, ih, crossed_cons]
      obtain ⟨A, k | a | a | ⟨a, b, o⟩, B⟩ := l
      · rfl
      · exact congrArg (· ++ (crossed w).map crossingSign) (chords_contract _ _ _)
      · rfl
      · exact List.append_assoc _ _ _
  exact key w _

theorem chords_gauss {s t : List (TangleEnd Label)} (w : Picture s t) :
    (gauss w).chords = (crossed w.1).map crossingSign :=
  chords_read

theorem length_chords_gauss {s t : List (TangleEnd Label)} (w : Picture s t) :
    (gauss w).chords.length = (crossed w.1).length := by
  rw [chords_gauss, List.length_map]

theorem heights_getElem? {i : ℕ} {x : ℚ} (hx : u[i]? = some x) :
    ∃ a : ℚ × ℚ, (heights h u)[i]? = some a ∧ a.1 - a.2 = x := by
  induction u generalizing h i with
  | nil => simp at hx
  | cons y u ih =>
    cases i with
    | zero => exact ⟨_, rfl, by simpa using hx⟩
    | succ i => exact ih (by simpa using hx)

/-- **The Gauss diagram of a numbered picture with one or two ends is a plane diagram.** -/
theorem IsNumbered.isDiagram {t : List (TangleEnd Label)} {w : Picture [] t} (hw : IsNumbered w)
    (ht : t.length = 1 ∨ t.length = 2) : IsDiagram (gauss w) := by
  have hs := hasSides_read w.2
  have hends : (gauss w).ends = t.length := hs.ends
  have hd : (gauss w).ends = 1 ∨ (gauss w).ends = 2 := by rwa [hends]
  refine ⟨hw.valid, hs.caps, hw.wen_notMem, hd,
    (planar_iff_exists_isLift hw.valid hs.caps hw.wen_notMem hd).2 fun F E hFE => ?_⟩
  obtain ⟨rs, hrs, hlast⟩ : ∃ rs, FitsRows Neg.neg F E 0 w.1 [] rs ∧
      rs.getLastD [] = topRow E t.length := (hw.follows_gauss_iff neg_involutive).1 hFE.follows
  have hnum : ∀ v < (gauss w).vertices.length, ∃ k ∈ couponsOf w.1, Vertex.number k = v :=
    fun v hv => List.mem_map.1 (hw.vertices.symm.subset (List.mem_range.2
      (length_vertices_gauss w ▸ hv)))
  obtain ⟨F', E', hrs', hF', hE'⟩ := exists_heights (h := 0) hrs hw.nodup_numbers
    (fun n hn => by
      rw [Nat.zero_add]
      exact hFE.crossing n (by rwa [length_chords_gauss])) fun k hk => hFE.vertex _ (by
      rw [length_vertices_gauss]
      exact List.mem_range.1 (hw.vertices.subset (List.mem_map_of_mem hk)))
  let G : End → ℚ × ℚ := fun e => match e with
    | Sum.inl i => ((heights 0 (topRow E t.length))[i]?).getD 0
    | e => E' e
  have hG : ∀ i < t.length, (heights 0 (topRow E t.length))[i]? = some (G (End.tangle i)) ∧
      (G (End.tangle i)).1 - (G (End.tangle i)).2 = E (End.tangle i) := by
    intro i hi
    obtain ⟨a, ha, ha'⟩ := heights_getElem? (h := 0) (u := topRow E t.length) (i := i)
      (x := E (End.tangle i)) (by simp [topRow, hi])
    have : G (End.tangle i) = a := by
      show ((heights 0 (topRow E t.length))[i]?).getD 0 = a
      rw [ha]
      rfl
    exact ⟨by rw [ha, this], by rw [this, ha']⟩
  have hsgn : ∀ c < (gauss w).chords.length,
      ∃ x, (crossed w.1)[c]? = some x ∧ crossingSign x = sgn (gauss w) c := by
    intro c hc
    rw [length_chords_gauss] at hc
    exact ⟨_, List.getElem?_eq_getElem hc, by simp [sgn, chords_gauss, hc]⟩
  have hrows : FitsRows Prod.swap F' G 0 w.1 [] (rs.map (heights 0)) := by
    rw [heights] at hrs'
    exact (fitsRows_congr (E := E') (E' := G) (fun _ _ _ => rfl) fun _ _ _ => rfl).2 hrs'
  refine ⟨F', G, ⟨⟨(hw.follows_gauss_iff Prod.swap_swap).2 ⟨_, hrows, ?_⟩, fun c hc => ?_,
    fun v hv => ?_⟩, fun c hc => ?_, fun v hv => ?_, fun i hi => (hG i (hends ▸ hi)).2,
    fun h2 => ?_⟩⟩
  · have h1 : (rs.map (heights 0)).getLastD [] = heights 0 (topRow E t.length) := by
      rw [← hlast]
      rcases rs.eq_nil_or_concat with rfl | ⟨rs, r, rfl⟩
      · rfl
      · simp
    refine h1.trans (List.ext_getElem? fun i => ?_)
    by_cases hi : i < t.length
    · rw [(hG i hi).1]
      simp [topRow, hi]
    · rw [List.getElem?_eq_none (by simpa [length_heights, topRow] using hi),
        List.getElem?_eq_none (by simpa [topRow] using hi)]
  · obtain ⟨x, hx, e⟩ := hsgn c hc
    simpa [e] using (hF' c x hx).1
  · obtain ⟨k, hk, rfl⟩ := hnum v hv
    exact (hE' k hk).1
  · obtain ⟨x, hx, -⟩ := hsgn c hc
    simpa using (hF' c x hx).2
  · obtain ⟨k, hk, rfl⟩ := hnum v hv
    exact (hE' k hk).2
  · have h3 : t.length = 2 := hends.symm.trans h2
    have h0 : E (End.tangle 0) + E (End.tangle 1) = 0 := by
      have := hFE.sum_ends hw.valid hs.caps hw.wen_notMem
      rw [h2] at this
      simpa [List.range_succ] using this
    have h1 := (hG 0 (by omega)).1
    have h4 := (hG 1 (by omega)).1
    have h5 : topRow E t.length = [E (End.tangle 0), E (End.tangle 1)] := by
      simp [topRow, h3, List.range_succ]
    rw [h5] at h1 h4
    rw [← Option.some.inj h1, ← Option.some.inj h4]
    simp [← eq_neg_of_add_eq_zero_right h0]

end RefinedNotions.TrivalentIsotopy
