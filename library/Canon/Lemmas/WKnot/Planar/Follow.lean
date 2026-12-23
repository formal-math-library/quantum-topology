/-
Following a strand of a planar diagram.
-/
import Canon.Lemmas.WKnot.Planar.Joined

/-!
# Following a strand

A strand of a planar diagram is followed upwards from the bottom: up to planar isotopy and virtual
moves it first runs to the top, or turns back to the bottom, or meets a real crossing.

## Main results

* `WKnot.PlanarSlice.begins`: the three cases.
-/

namespace WKnot.PlanarSlice

variable {a b c d n m i k p : ℕ} {g h : PlanarSlice} {w w' v v' : List PlanarSlice}

/-- A strand passes a list of slices from the right to the left. -/
theorem joined_pass_left (hw : Fits c w d) :
    Joined (c + 1) (d + 1) (w ++ virt (List.range d).reverse)
      (virt (List.range c).reverse ++ sh 1 w) := by
  have hc : ∀ p ∈ (List.range c).reverse, p + 2 ≤ c + 1 := by simp; omega
  have hd : ∀ p ∈ List.range d, p + 2 ≤ d + 1 := by simp; omega
  have h1 := (joined_cancel hc).append_right
    ((hw.right 1).append (fits_virt (v := (List.range d).reverse) (by simp; omega)))
  have h2 := (joined_pass hw).context (fits_virt hc) (fits_virt (v := (List.range d).reverse)
    (by simp; omega))
  have h3 := (joined_cancel hd).append_left (w := virt (List.range c).reverse ++ sh 1 w)
    (a := c + 1) ((fits_virt hc).append (by simpa [Nat.add_comm 1] using hw.left 1))
  simp only [List.reverse_reverse, List.append_assoc, List.nil_append, List.append_nil] at h1 h2 h3
  exact h1.symm.trans (h2.trans h3)

/-- Slices on a single strand are moved to the left end together with the strand. -/
theorem exists_joined_lead (hw : Fits 1 w b) (k : ℕ) :
    ∃ v, Joined (k + 1) (k + b) (virt (List.range k) ++ sh k w) (w ++ v) := by
  induction k with
  | zero => exact ⟨[], by simpa using Joined.refl hw⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    have h0 : Fits (b + 1) (virt (List.range b).reverse) (b + 1) := fits_virt (by simp; omega)
    have h1 := ((joined_pass_left hw).symm.left k).append_left
      (w := virt (List.range k)) (a := k + 2) (fits_virt (by simp; omega))
    have h2 := (hv.right 1).append_right (h0.left k)
    refine ⟨v ++ sh k (virt (List.range b).reverse), ?_⟩
    simp [sh_sh, List.range_succ] at h1 h2 ⊢
    exact (h1.trans (h2.cast)).cast

/-- The right strand at a crossing may come from a minimum. -/
theorem joined_cross_left (p : ℕ) (x : Option Bool) :
    Joined (p + 2) (p + 2) [cross p x] [min (p + 1), cross p x, max (p + 2)] := by
  have h1 := (Joined.of_move (a := p + 2) (b := p + 2) (.inl (.straighten_left (p + 1)))
    (by simp) (by simp)).append_right (v := [cross p x]) (c := p + 2) (by simp)
  have h2 := (Joined.of_move (a := p + 4) (b := p + 2) (.inl (.exchange (cross p x) (max 0) 0))
    (by simp [setPos, pos, out]) (by simp [setPos, pos, inp])).append_left (w := [min (p + 1)])
      (a := p + 2) (by simp)
  exact h1.symm.trans h2.symm

/-- A crossing is turned. -/
theorem joined_cross_right (p : ℕ) (x : Option Bool) :
    Joined (p + 2) (p + 2) [cross p x] [min (p + 2), cross (p + 1) (x.map not), max p] := by
  have h1 := (Joined.of_move (a := p + 2) (b := p + 2) (.inl (.straighten_right (p + 1)))
    (by simp) (by simp)).append_left (w := [cross p x]) (a := p + 2) (by simp)
  have h2 := (Joined.of_move (a := p + 2) (b := p + 4) (.inl (.exchange (cross p x) (min 0) 0))
    (by simp [setPos, pos, out]) (by simp [setPos, pos, inp])).append_right (v := [max (p + 1)])
      (c := p + 2) (by simp)
  have h3 := (Joined.of_move (a := p + 4) (b := p + 2) (.inl (.turn_max p x))
    (by simp) (by simp)).append_left (w := [min (p + 2)]) (a := p + 2) (by simp)
  exact h1.symm.trans (h2.trans h3)

/-- The number of minima. -/
def minima (w : List PlanarSlice) : ℕ := w.countP fun g => g.inp = 0

theorem minima_cons (g : PlanarSlice) (w : List PlanarSlice) :
    minima (g :: w) = minima w + minima [g] := by
  simp [minima, List.countP_cons]

/-- Up to planar isotopy and virtual moves, the first of `a + 1` strands below `v` runs to the top
without crossings, or it turns back to the bottom and at most `n` minima remain, or it begins with
a real crossing. -/
def Begins (a n : ℕ) (v : List PlanarSlice) : Prop :=
  (∃ w, Joined (a + 1) 1 v (sh 1 w)) ∨
  (∃ k w, minima w ≤ n ∧ Joined (a + 1) 1 v (virt (List.range k) ++ max k :: w)) ∨
  ∃ b w, Joined (a + 1) 1 v (min 1 :: cross 0 (some b) :: w)

theorem Begins.of_joined (h : Begins a n v) (h' : Joined (a + 1) 1 v' v) : Begins a n v' := by
  obtain ⟨w, h⟩ | ⟨k, w, hn, h⟩ | ⟨b, w, h⟩ := h
  · exact .inl ⟨w, h'.trans h⟩
  · exact .inr (.inl ⟨k, w, hn, h'.trans h⟩)
  · exact .inr (.inr ⟨b, w, h'.trans h⟩)

theorem Begins.mono (h : Begins a n v) (hn : n ≤ m) : Begins a m v :=
  h.imp_right (.imp_left fun ⟨k, w, hw, h⟩ => ⟨k, w, hw.trans hn, h⟩)

/-- A strand meets a real crossing from the left. -/
theorem begins_cross_left {b : Bool} (hp : p + 2 ≤ a + 1) (hw : Fits (a + 1) w 1) :
    Begins a n (virt (List.range p) ++ cross p (some b) :: w) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨v, hv⟩ := exists_joined_lead (w := [min 1, cross 0 (some b)]) (b := 3) (by simp) p
  have h1 := (((joined_cross_left p (some b)).right r).cast (c := a + 1)
    (d := a + 1)).context (v := virt (List.range p)) (a := a + 1) (fits_virt (by simp; omega)) hw
  have h2 := ((hv.right (r + 1)).cast (c := a + 1) (d := a + 3)).append_right
    (v := max (p + 2) :: w) (c := 1) (fits_max.2 ⟨by omega, by simpa using hw⟩)
  refine .inr (.inr ⟨b, v ++ max (p + 2) :: w, ?_⟩)
  simp at h1 h2 ⊢
  exact h1.trans h2

/-- A strand meets a real crossing from the right. -/
theorem begins_cross_right {b : Bool} (hp : p + 2 ≤ a + 1) (hw : Fits (a + 1) w 1) :
    Begins a n (virt (List.range (p + 1)) ++ cross p (some b) :: w) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨v, hv⟩ := exists_joined_lead (w := [min 1, cross 0 (some !b)]) (b := 3) (by simp) (p + 1)
  have h1 := (((joined_cross_right p (some b)).right r).cast (c := a + 1)
    (d := a + 1)).context (v := virt (List.range (p + 1))) (a := a + 1)
      (fits_virt (by simp; omega)) hw
  have h2 := ((hv.right r).cast (c := a + 1) (d := a + 3)).append_right
    (v := max p :: w) (c := 1) (fits_max.2 ⟨by omega, by simpa using hw⟩)
  refine .inr (.inr ⟨!b, v ++ max p :: w, ?_⟩)
  simp at h1 h2 ⊢
  exact h1.trans h2

/-- The first strand crosses the strand on its right. -/
theorem begins_left {x : Option Bool} (hp : p + 2 ≤ a + 1) (hw : Fits (a + 1) w 1)
    (h : x = none → Begins a n (virt (List.range (p + 1)) ++ w)) :
    Begins a n (virt (List.range p) ++ cross p x :: w) := by
  cases x with
  | none => simpa [List.range_succ] using h rfl
  | some b => exact begins_cross_left hp hw

/-- The first strand crosses the strand on its left. -/
theorem begins_right {x : Option Bool} (hp : p + 2 ≤ a + 1) (hw : Fits (a + 1) w 1)
    (h : x = none → Begins a n (virt (List.range p) ++ w)) :
    Begins a n (virt (List.range (p + 1)) ++ cross p x :: w) := by
  cases x with
  | none =>
    refine (h rfl).of_joined ?_
    have h1 := (joined_cancel (a := a + 1) (v := [p]) (by simpa using hp)).context
      (v := virt (List.range p)) (a := a + 1) (fits_virt (by simp; omega)) hw
    simpa [List.range_succ] using h1
  | some b => exact begins_cross_right hp hw

/-- The first strand turns back to the bottom at its neighbour on the right. -/
theorem begins_turn (hk : k + 2 ≤ a + 1) (hw : Fits (a - 1) w 1) (hn : minima w ≤ n) :
    Begins a n (virt (List.range k) ++ max k :: w) :=
  .inr (.inl ⟨k, w, hn, .refl ((fits_virt (by simp; omega)).append ⟨hk, hw⟩)⟩)

/-- The first strand turns back to the bottom at its neighbour on the left. -/
theorem begins_turn_left (hk : k + 2 ≤ a + 1) (hw : Fits (a - 1) w 1) (hn : minima w ≤ n) :
    Begins a n (virt (List.range (k + 1)) ++ max k :: w) := by
  refine (begins_turn hk hw hn).of_joined ?_
  have h := (Joined.of_move (a := a + 1) (b := a - 1) (.inr (.curl_max k)) (by simp; omega)
    (by simp; omega)).context (v := virt (List.range k)) (a := a + 1)
      (fits_virt (by simp; omega)) hw
  simpa [List.range_succ] using h

/-- A slice on the left of the strand at which the first strand turns back. -/
theorem joined_turn_right (g : PlanarSlice) (r s : ℕ) :
    Joined (g.pos + g.inp + r + s + 2) (g.pos + g.out + r + s)
      (g.shift 1 :: (virt (List.range (g.pos + g.out + r)) ++ [max (g.pos + g.out + r)]))
      (virt (List.range (g.pos + g.inp + r)) ++ [max (g.pos + g.inp + r), g]) := by
  have h1 := ((joined_pass_singleton g r).right (s + 1)).symm.append_right
    (v := [max (g.pos + g.out + r)]) (c := g.pos + g.out + r + s) (by simp; omega)
  have e : IsotopyMove [g, max (g.pos + g.out + r)] [max (g.pos + g.inp + r), g] :=
    .exchange g (max 0) r
  have h2 := (Joined.of_move (a := g.pos + g.inp + r + s + 2) (b := g.pos + g.out + r + s) (.inl e)
    (by cases g <;> simp [pos, inp, out] <;> omega)
    (by cases g <;> simp [pos, inp, out] <;> omega)).append_left
      (w := virt (List.range (g.pos + g.inp + r))) (a := g.pos + g.inp + r + s + 2)
      (fits_virt (by simp; omega))
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2
  exact h1.cast.trans h2

/-- A slice on the right of the strand at which the first strand turns back. -/
theorem joined_turn_left (hg : Fits c [g] d) (k : ℕ) :
    Joined (k + 2 + c) (k + d) (g.shift (k + 2) :: (virt (List.range k) ++ [max k]))
      (virt (List.range k) ++ [max k, g.shift k]) := by
  have h := joined_comm (a := k + 2) (b := k) (w := virt (List.range k) ++ [max k])
    ((fits_virt (by simp; omega)).append (by simp)) hg
  simpa using h.symm

/-- A slice passes virtual crossings on its left. -/
theorem joined_virt_comm (hk : k < g.pos) (hg : Fits a [g] b) :
    Joined a b (g :: virt (List.range k)) (virt (List.range k) ++ [g]) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨h1, h2⟩ := hg
  have h2 : a - g.inp + g.out = b := h2
  have h := joined_comm (a := k + 1) (w := virt (List.range k)) (v := [g.setPos r])
    (c := a - k - 1) (d := b - k - 1) (fits_virt (by simp; omega))
    (fits_singleton (by cases g <;> simp_all [setPos, pos, inp, out] <;> omega)
      (by cases g <;> simp_all [setPos, pos, inp, out] <;> omega))
  have e : (g.setPos r).shift (k + 1) = g := by
    cases g <;> simp_all [setPos, pos]
  simp only [sh_cons, sh_nil, e] at h
  have h3 := g.out.zero_le
  exact h.symm.cast (by omega) (by omega)

/-- The first strand turns back at a minimum. -/
theorem joined_turn_min (p s : ℕ) (hk : k = p ∨ k = p + 1) :
    Joined (p + s + 1) (p + s + 1) (min (p + 1) :: (virt (List.range k) ++ [max k]))
      (virt (List.range p)) := by
  have h1 := joined_virt_comm (g := min (p + 1)) (a := p + s + 1) (b := p + s + 3)
    (Nat.lt_succ_self p) (by simp)
  have h0 : Fits (p + s + 1) (virt (List.range p)) (p + s + 1) := fits_virt (by simp; omega)
  have h2 := (Joined.of_move (a := p + s + 1) (b := p + s + 1) (.inl (.straighten_right p))
    (by simp; omega) (by simp)).append_left h0
  obtain rfl | rfl := hk
  · have h3 := h1.append_right (v := [max k]) (c := k + s + 1) (by simp; omega)
    simp at h2 h3
    exact h3.trans h2
  · have h3 := h1.append_right (v := [cross p none, max (p + 1)]) (c := p + s + 1) (by simp; omega)
    have h4 := (Joined.of_move (a := p + s + 3) (b := p + s + 1) (.inl (.turn_max p none))
      (by simp; omega) (by simp; omega)).append_left
        (h0.append (v := [min (p + 1)]) (c := p + s + 3) (by simp))
    have h5 := (Joined.of_move (a := p + s + 1) (b := p + s + 3) (.inr (.curl_min (p + 1)))
      (by simp) (by simp)).context (v' := [max p]) (d := p + s + 1) h0 (by simp; omega)
    simp [List.range_succ] at h2 h3 h4 h5 ⊢
    exact h3.trans (h4.trans (h5.trans h2))

/-- The first strand turns back at a crossing from above. -/
theorem joined_turn_cross_left (p s : ℕ) (x : Option Bool) :
    Joined (p + s + 3) (p + s + 1) (cross (p + 1) x :: (virt (List.range p) ++ [max p]))
      (virt (List.range p) ++ [cross p (x.map not), max (p + 1)]) := by
  have h0 : Fits (p + s + 3) (virt (List.range p)) (p + s + 3) := fits_virt (by simp; omega)
  have h1 := (joined_virt_comm (g := cross (p + 1) x) (a := p + s + 3) (b := p + s + 3)
    (Nat.lt_succ_self p) (by simp)).append_right (v := [max p]) (c := p + s + 1) (by simp; omega)
  have h2 := (Joined.of_move (a := p + s + 3) (b := p + s + 1) (.inl (.turn_max p (x.map not)))
    (by simp; omega) (by simp; omega)).append_left h0
  rw [show (x.map not).map not = x by cases x <;> simp] at h2
  simp at h1
  exact h1.trans h2.symm

theorem joined_turn_cross_right (p s : ℕ) (x : Option Bool) :
    Joined (p + s + 3) (p + s + 1) (cross (p + 1) x :: (virt (List.range (p + 1)) ++ [max (p + 1)]))
      (virt (List.range (p + 2)) ++ [cross (p + 1) (x.map not), max p]) := by
  have h0 : Fits (p + s + 3) (virt (List.range p)) (p + s + 3) := fits_virt (by simp; omega)
  have h1 := (joined_virt_comm (g := cross (p + 1) x) (a := p + s + 3) (b := p + s + 3)
    (Nat.lt_succ_self p) (by simp)).append_right (v := [cross p none, max (p + 1)]) (c := p + s + 1)
      (by simp; omega)
  have h2 := (Joined.of_move (a := p + s + 3) (b := p + s + 1) (.inr (.curl_max (p + 1)))
    (by simp) (by simp)).append_left (h0.append (v := [cross (p + 1) x, cross p none])
      (c := p + s + 3) (by simp; omega))
  have h3 := (((joined_pass_local (cross p x)).right s).cast (c := p + s + 3) (d := p + s + 3)
    (by simp [pos, inp]; omega) (by simp [pos, out]; omega)).context (v' := [max (p + 1)])
    (d := p + s + 1) h0 (by simp)
  have h4 := (Joined.of_move (a := p + s + 3) (b := p + s + 1) (.inl (.turn_max p x))
    (by simp; omega) (by simp; omega)).append_left
      (h0.append (v := [cross p none, cross (p + 1) none])
      (c := p + s + 3) (by simp; omega))
  simp [List.range_succ, pos, inp, out, Nat.add_comm 1] at h1 h2 h3 h4 ⊢
  exact h1.trans (h2.symm.trans (h3.symm.trans h4))

/-- A part of the diagram that does not meet the first strand is added below. -/
theorem Begins.cons {m : ℕ} (hg : Fits a [g] b) (h : Begins b m v) (hn : m + minima [g] ≤ n)
    (hmin : g.inp = 0 → ∀ p w, p ≤ a → minima w ≤ m → Fits (a + 1) w 1 →
      Begins a n (virt (List.range p) ++ w)) : Begins a n (g.shift 1 :: v) := by
  have hg' : Fits (a + 1) [g.shift 1] (b + 1) := by simpa [Nat.add_comm 1] using hg.left 1
  obtain ⟨w, h⟩ | ⟨k, w, hm, h⟩ | ⟨x, w, h⟩ := h
  · exact .inl ⟨g :: w, h.append_left hg'⟩
  · have h1 := h.append_left hg'
    obtain ⟨c, h2, hk, hw⟩ := h.fits.of_append
    obtain rfl := eq_of_fits_virt h2
    replace hk : k + 2 ≤ b + 1 := hk
    replace hw : Fits (b - 1) w 1 := hw
    have hgw : ∀ q, minima (g.setPos q :: w) ≤ n := fun q => by
      refine le_trans ?_ ((Nat.add_le_add_right hm _).trans hn)
      rw [minima, List.countP_cons, minima]
      cases g <;> simp [setPos, inp, minima]
    have hg1 := hg.1
    have hg2 : a - g.inp + g.out = b := hg.2
    obtain hk' | hk' | hk' : k < g.pos ∨ (g.pos ≤ k ∧ k < g.pos + g.out) ∨ g.pos + g.out ≤ k := by
      omega
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk'
      have h2 := (((joined_turn_left (g := g.setPos r) (c := a - k - 1) (d := b - k - 1)
        (fits_singleton (by simp; omega) (by simp; omega)) k).cast (c := a + 1)
          (d := b - 1)).append_right hw)
      have e : g.shift 1 = g.setPos (k + 2 + r) := by
        rw [shift, hr]; congr 1; omega
      simp only [shift, pos_setPos, setPos_setPos] at h2
      refine (begins_turn (k := k) (w := g.setPos (k + r) :: w) (by omega) ⟨?_, ?_⟩
        (hgw _)).of_joined (h1.trans ?_)
      · simp; omega
      · simpa [show a - 1 - g.inp + g.out = b - 1 by omega] using hw
      · rw [e]; simpa using h2
    · cases g with
      | max p => simp [pos, out] at hk'; omega
      | min p =>
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ a from hg1)
        obtain rfl : p + s + 2 = b := hg2
        refine (hmin rfl p w (by omega) hm hw).of_joined (h1.trans ?_)
        have h2 := (joined_turn_min p s (k := k) (by simp [pos, out] at hk'; omega)).append_right hw
        simpa [Nat.add_comm 1] using h2
      | cross p x =>
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show p + 2 ≤ a from hg1)
        obtain rfl : b = p + 2 + s := by rw [← hg2]; simp [inp, out]; omega
        replace hw : Fits (p + s + 1) w 1 := by
          rwa [show p + 2 + s - 1 = p + s + 1 by omega] at hw
        have hn' : minima w ≤ n := hm.trans ((Nat.le_add_right _ _).trans hn)
        obtain rfl | rfl : k = p ∨ k = p + 1 := by simp [pos, out] at hk'; omega
        · have h2 := ((joined_turn_cross_left k s x).append_right hw).cast (c := k + 2 + s + 1)
            (d := 1)
          refine (begins_left (p := k) (x := x.map not) (w := max (k + 1) :: w) (by omega) ?_
            fun _ => begins_turn (by omega) ?_ hn').of_joined (h1.trans ?_)
          · exact fits_max.2 ⟨by omega, by rwa [show k + 2 + s + 1 - 2 = k + s + 1 by omega]⟩
          · simpa [show k + 2 + s - 1 = k + s + 1 by omega] using hw
          · simpa [Nat.add_comm 1] using h2
        · have h2 := ((joined_turn_cross_right p s x).append_right hw).cast (c := p + 2 + s + 1)
            (d := 1)
          refine (begins_right (p := p + 1) (x := x.map not) (w := max p :: w) (by omega) ?_
            fun _ => begins_turn_left (by omega) ?_ hn').of_joined (h1.trans ?_)
          · exact fits_max.2 ⟨by omega, by rwa [show p + 2 + s + 1 - 2 = p + s + 1 by omega]⟩
          · simpa [show p + 2 + s - 1 = p + s + 1 by omega] using hw
          · simpa [Nat.add_comm 1] using h2
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk'
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hk
      rw [show b - 1 = g.pos + g.out + r + s by omega] at hw
      have h2 := ((joined_turn_right g r s).append_right hw).cast (c := a + 1) (d := 1)
      refine (begins_turn (k := g.pos + g.inp + r) (w := g :: w) (by omega) ?_ ?_).of_joined
        (h1.trans ?_)
      · refine ⟨by omega, ?_⟩
        rwa [show a - 1 - g.inp + g.out = g.pos + g.out + r + s by omega]
      · simpa using hgw g.pos
      · simpa using h2
  · have h2 := ((joined_comm (a := 1) (b := 3) (w := [min 1, cross 0 (some x)]) (by simp) hg).cast
      (c := a + 1) (d := b + 3)).append_right (v := w) (c := 1)
        (by simpa [inp, out] using h.fits.2.2)
    exact .inr (.inr ⟨x, g.shift 3 :: w, (h.append_left hg').trans h2.symm⟩)

/-- **Following a strand.**  A strand at the bottom of a diagram, led to the left end, runs to the
top without crossings, or turns back to the bottom, or begins with a real crossing. -/
theorem begins (hn : minima w ≤ n) (hw : Fits (a + 1) w 1) (hk : k ≤ a) :
    Begins a n (virt (List.range k) ++ w) := by
  induction n using Nat.strong_induction_on generalizing w a k with
  | _ n ihn =>
  induction w generalizing a k with
  | nil =>
    obtain rfl : a = 0 := Nat.succ_injective hw
    obtain rfl : k = 0 := by omega
    exact .inl ⟨[], .refl rfl⟩
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [minima_cons] at hn
    obtain ⟨m, hm, hmin, ih⟩ : ∃ m, m + minima [g] ≤ n ∧ (g.inp = 0 → m < n) ∧ ∀ a k,
        Fits (a + 1) w 1 → k ≤ a → Begins a m (virt (List.range k) ++ w) := by
      cases g with
      | min p =>
        rw [show minima [min p] = 1 from rfl] at hn ⊢
        exact ⟨n - 1, by omega, fun _ => by omega, fun a k => ihn (n - 1) (by omega) (by omega)⟩
      | max p => exact ⟨n, le_rfl, nofun, fun a k => ih hn⟩
      | cross p x => exact ⟨n, le_rfl, nofun, fun a k => ih hn⟩
    have hmin' : g.inp = 0 → ∀ p w, p ≤ a → minima w ≤ m → Fits (a + 1) w 1 →
        Begins a n (virt (List.range p) ++ w) := fun h p w hp hm hw =>
      (ihn m (hmin h) hm hw hp).mono (hmin h).le
    obtain hk' | hk' | hk' : k < g.pos ∨ (g.pos ≤ k ∧ k < g.pos + g.inp) ∨ g.pos + g.inp ≤ k := by
      omega
    · have h1 := (joined_virt_comm hk' (fits_singleton hg rfl)).symm.append_right hw
      have e : (g.setPos (g.pos - 1)).shift 1 = g := by
        rw [shift, setPos_setPos, pos_setPos, show 1 + (g.pos - 1) = g.pos by omega, setPos_pos]
      have h2 : a + 1 - g.inp + g.out = a - g.inp + g.out + 1 := by omega
      rw [h2] at hw
      have h3 := (ih _ k hw (by omega)).cons (a := a) (g := g.setPos (g.pos - 1)) (n := n)
        (fits_singleton (by simp; omega) (by simp)) (by cases g <;> exact hm) (by simpa using hmin')
      rw [e] at h3
      exact h3.of_joined (by simpa using h1)
    · have hn' : minima w ≤ n := (Nat.le_add_right _ _).trans hn
      have hm' : m ≤ n := (Nat.le_add_right _ _).trans hm
      cases g with
      | min p => simp [pos, inp] at hk'; omega
      | max p =>
        replace hw : Fits (a - 1) w 1 := hw
        obtain rfl | rfl : k = p ∨ k = p + 1 := by simp [pos, inp] at hk'; omega
        exacts [begins_turn hg hw hn', begins_turn_left hg hw hn']
      | cross p x =>
        replace hg : p + 2 ≤ a + 1 := hg
        replace hw : Fits (a + 1) w 1 := by
          rwa [show a + 1 - (cross p x).inp + (cross p x).out = a + 1 by
            simp [inp, out]; omega] at hw
        obtain rfl | rfl : k = p ∨ k = p + 1 := by simp [pos, inp] at hk'; omega
        · exact begins_left hg hw fun _ => (ih a (k + 1) hw (by omega)).mono hm'
        · exact begins_right hg hw fun _ => (ih a p hw (by omega)).mono hm'
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk'
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 := ((joined_pass_singleton g r).right s).cast (c := g.pos + g.inp + r + s + 1)
        (d := g.pos + g.out + r + s + 1)
      have hw' : Fits (g.pos + g.out + r + s + 1) w 1 := by
        rwa [show g.pos + g.inp + r + s + 1 - g.inp + g.out = g.pos + g.out + r + s + 1 by omega]
          at hw
      have h2 := h1.append_right hw'
      refine ((ih (g.pos + g.out + r + s) (g.pos + g.out + r) hw' (by omega)).cons
        (fits_singleton (by omega) (by omega)) hm hmin').of_joined ?_
      simpa using h2

end WKnot.PlanarSlice
