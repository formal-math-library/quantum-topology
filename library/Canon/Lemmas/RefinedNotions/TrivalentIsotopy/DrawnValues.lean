import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DrawnWord
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadPlanar

/-!
# Values that follow a planar Gauss diagram fit the word that draws it

The strands of a word that draws a planar Gauss diagram lead to places of the diagram. Values at the
places that follow the diagram are values on these strands, and they fit the word.

## Main results

* `RefinedNotions.TrivalentIsotopy.Draws.exists_fitsRows`: values that follow a Gauss diagram fit the
  word that draws it.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {d : Diagram Bool} {w : List (SimpleTangle Label Vertex)} {l : List (ℕ ⊕ ℕ)}
  {row : List (Port × Bool)} {α : Type*} {ι : α → α}

/-- Values that fit a word and the simple tangle above it fit the word with this simple tangle. -/
theorem FitsRows.concat {F : Mark → Bool → α} {E : End → α} {c : ℕ} {u v : List α}
    {rs : List (List α)} {m : SimpleTangle Label Vertex} (h : FitsRows ι F E c w u rs)
    (hm : FitsLayer ι F E (c + (crossed w).length) m (rs.getLastD u) v) :
    FitsRows ι F E c (w ++ [m]) u (rs ++ [v]) := by
  induction w generalizing c u rs with
  | nil =>
    obtain rfl : rs = [] := h
    exact ⟨v, [], rfl, hm, rfl⟩
  | cons k w ih =>
    obtain ⟨x, rs, rfl, hk, h⟩ := h
    refine ⟨x, rs ++ [v], rfl, hk, ih h ?_⟩
    rwa [crossed_cons, List.length_append, ← add_assoc, List.getLastD_cons] at hm

/-- There is one row above every simple tangle of a word. -/
theorem FitsRows.length_eq {F : Mark → Bool → α} {E : End → α} {c : ℕ} {u : List α}
    {rs : List (List α)} (h : FitsRows ι F E c w u rs) : rs.length = w.length := by
  induction w generalizing c u rs with
  | nil =>
    obtain rfl : rs = [] := h
    rfl
  | cons k w ih =>
    obtain ⟨x, rs, rfl, hk, h⟩ := h
    simp [ih h]

/-- A component is closed by the last simple tangle of a word or before. -/
theorem closesIn_concat {u v : List α} {rs : List (List α)} (h : rs.length = w.length)
    {m : SimpleTangle Label Vertex} {k : Label} {x : α}
    (hx : ClosesIn (w ++ [m]) (u :: (rs ++ [v])) k x) :
    ClosesIn w (u :: rs) k x ∨ Closes m (rs.getLastD u) k x := by
  obtain ⟨i, l, r, hl, hr, hx⟩ := hx
  rcases Nat.lt_or_ge i w.length with hi | hi
  · rw [List.getElem?_append_left hi] at hl
    rw [← List.cons_append, List.getElem?_append_left (by simp; omega)] at hr
    exact .inl ⟨i, l, r, hl, hr, hx⟩
  · obtain rfl : i = w.length := by
      have := (List.getElem?_eq_some_iff.1 hl).1
      simp at this
      omega
    obtain rfl : m = l := by simpa using hl
    rw [← List.cons_append, List.getElem?_append_left (by simp [h]), ← h] at hr
    obtain rfl : rs.getLastD u = r := by
      rcases rs.eq_nil_or_concat with rfl | ⟨rs, a, rfl⟩
      · simpa using hr
      · simpa using hr
    exact .inr hx

/-- The signs of the crossings of a word that draws a Gauss diagram. -/
theorem Draws.signs_eq (h : Draws d w l row) :
    (crossed w).map crossingSign = (l.filterMap Sum.getLeft?).map (sgn d) := by
  induction h with
  | circles =>
    rw [TrivalentIsotopy.circles]
    induction bareLoops d with
    | nil => rfl
    | cons k L ih => exact ih
  | cup p hp h ih => simpa [crossed, Piece.cup] using ih
  | cap p hab h ih => simpa [crossed, Piece.cap] using ih
  | @crossing w s A B c hc o i j a b hs h ih =>
    have h1 : ((!i) == !j) = (i == j) := by cases i <;> cases j <;> rfl
    simpa [crossed, Piece.cross, crossingSign, placeEnd, ← hs, h1] using ih
  | vertex v hv h ih => simpa [crossed, Piece.node, List.filterMap_cons] using ih

theorem Draws.length_crossed (h : Draws d w l row) :
    (crossed w).length = (l.filterMap Sum.getLeft?).length := by
  simpa using congrArg List.length h.signs_eq

/-- Values that follow a Gauss diagram fit the word that draws it, with any value `o` on the circles
without crossings. Where the word closes another component, the value is that of a place of the same
colour. -/
theorem Draws.exists_fitsRows (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    (hι : Function.Involutive ι) {G : Port → α} (hG : ∀ p ∈ ports d, G (across d p) = ι (G p))
    (o : α) {F : Mark → Bool → α} (h : Draws d w l row)
    (hF : ∀ n c, (l.filterMap Sum.getLeft?)[n]? = some c → ∀ i,
      F (Mark.over n) i = G (Sum.inl (Mark.over c, i)) ∧
        F (Mark.under n) i = G (Sum.inl (Mark.under c, i))) :
    ∃ rs, FitsRows ι F (fun e => G (Sum.inr e)) 0 w [] rs ∧
      rs.getLastD [] = row.map (fun p => G p.1) ∧ ∀ k x, ClosesIn w ([] :: rs) k x →
        (∃ p ∈ ports d, (placeEnd d p).1 = k ∧ x = G p) ∨ x = o ∨ x = ι o := by
  have hlen : ∀ A : List (Port × Bool), (A.map fun p => G p.1).length = (rowEnds d A).length :=
    fun A => by simp
  induction h with
  | circles =>
    rw [TrivalentIsotopy.circles]
    induction bareLoops d with
    | nil =>
      refine ⟨[], rfl, rfl, fun k x hx => ?_⟩
      obtain ⟨i, l, r, hl, -⟩ := hx
      simp at hl
    | cons k L ih =>
      obtain ⟨rs, h2, h3, h4⟩ := ih
      refine ⟨[o, ι o] :: [] :: rs, ⟨_, _, rfl, ⟨[], [], [], _, rfl, rfl, ⟨o, rfl, rfl⟩, rfl, rfl⟩,
        _, _, rfl, ⟨[], [], _, [], rfl, rfl, ⟨o, rfl, rfl⟩, rfl, rfl⟩, h2⟩, ?_, ?_⟩
      · rwa [List.getLastD_cons, List.getLastD_cons]
      · rintro m x ⟨_ | _ | i, l, r, hl, hr, hx⟩
        · obtain rfl := Option.some.inj hl
          obtain ⟨p, a, q, e, -⟩ := hx
          cases e
        · obtain rfl := Option.some.inj hl
          obtain rfl := Option.some.inj hr
          obtain ⟨p, a, q, e, rfl, h5⟩ := hx
          cases e
          exact .inr (h5.imp (fun h => (Option.some.inj h).symm) fun h => (Option.some.inj h).symm)
        · exact h4 m x ⟨i, l, r, hl, hr, hx⟩
  | @cup w s A B p hp h ih =>
    obtain ⟨rs, h1, h2, h3⟩ := ih hF
    refine ⟨rs ++ [_], h1.concat ⟨_, _, _, _, hlen A, hlen B, ⟨G p, rfl, rfl⟩, ?_, rfl⟩, ?_,
      fun k x hx => (closesIn_concat h1.length_eq hx).elim (h3 k x) ?_⟩
    · rw [h2]
      simp
    · simp [hG p hp]
    · rintro ⟨_, _, _, e, -⟩
      cases e
  | @cap w s A B p a b hab h ih =>
    obtain ⟨rs, h1, h2, h3⟩ := ih hF
    have hp := h.mem_ports hd hcap hwen (p, b) (by simp)
    refine ⟨rs ++ [_], h1.concat ⟨_, _, _, _, hlen A, hlen B, ⟨ι (G p), rfl, rfl⟩, ?_, rfl⟩, ?_,
      fun k x hx => (closesIn_concat h1.length_eq hx).elim (h3 k x) ?_⟩
    · rw [h2]
      simp [hι _, hG p hp]
    · simp
    · rintro ⟨_, _, _, e, rfl, hx'⟩
      cases e
      rw [h2] at hx'
      left
      rcases hx' with hx | hx
      · exact ⟨across d p, across_mem_ports hd hwen hp, by rw [placeEnd_across hd hwen hp]; rfl,
          by simpa [eq_comm] using hx⟩
      · exact ⟨p, hp, rfl, by simpa [eq_comm] using hx⟩
  | @crossing w s A B c hc b' i j a b hs h ih =>
    obtain ⟨rs, h1, h2, h5⟩ := ih fun n c hn => hF n c (by
      rw [List.filterMap_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1, hn])
    have h3 := hF (s.filterMap Sum.getLeft?).length c (by simp)
    rw [← h.length_crossed] at h3
    have h4 : ∀ i, F (pieceMark b' (crossed w).length) i = G (Sum.inl (pieceMark b' c, i)) ∧
        F (legMark b' (crossed w).length) i = G (Sum.inl (legMark b' c, i)) := fun i => by
      cases b'
      · exact (h3 i).symm
      · exact h3 i
    refine ⟨rs ++ [_], h1.concat ⟨_, _, _, _, hlen A, hlen B, ⟨rfl, rfl⟩, ?_, rfl⟩, ?_,
      fun k x hx => (closesIn_concat h1.length_eq hx).elim (h5 k x) ?_⟩
    · rw [h2]
      simp [h4, placeEnd]
    · simp [h4, placeEnd, hG _ (mark_mem_ports hcap hc b' _).1,
        hG _ (mark_mem_ports hcap hc b' _).2]
    · rintro ⟨_, _, _, e, -⟩
      cases e
  | @vertex w s A B v hv a h ih =>
    obtain ⟨rs, h1, h2, h3⟩ := ih fun n c hn => hF n c (by
      rw [List.filterMap_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1, hn])
    refine ⟨rs ++ [_], h1.concat ⟨_, _, _, _, hlen A, hlen B, ⟨rfl, rfl⟩, ?_, rfl⟩, ?_,
      fun k x hx => (closesIn_concat h1.length_eq hx).elim (h3 k x) ?_⟩
    · rw [h2]
      simp [coupon]
    · simp [coupon, hG _ (leg_mem_ports hcap hv _)]
    · rintro ⟨_, _, _, e, -⟩
      cases e

end RefinedNotions.TrivalentIsotopy
