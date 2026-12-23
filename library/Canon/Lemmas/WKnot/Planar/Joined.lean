/-
Lists of slices up to planar isotopy and virtual moves.
-/
import Canon.Lemmas.WKnot.Planar.Basic

/-!
# Slices up to virtual moves

Lists of slices that fit between the same numbers of strands are joined by planar isotopies and
virtual moves.  Such moves may be made inside a longer list and beside further strands, and a strand
with virtual crossings passes any list of slices.

## Main definitions

* `WKnot.PlanarSlice.Joined`: lists joined by planar isotopies and virtual moves.
* `WKnot.PlanarSlice.sh`: slices moved to the right.

## Main results

* `WKnot.PlanarSlice.joined_comm`: two lists side by side exchange their heights.
* `WKnot.PlanarSlice.joined_pass`: a strand passes a list of slices.
-/

namespace WKnot.PlanarSlice

variable {a b c d p : ℕ} {g h : PlanarSlice} {w w' v v' l l' : List PlanarSlice}

/-! ### Lists that fit -/

@[simp] theorem setPos_pos (g : PlanarSlice) : g.setPos g.pos = g := by cases g <;> rfl

@[simp] theorem pos_setPos (g : PlanarSlice) (p : ℕ) : (g.setPos p).pos = p := by cases g <;> rfl

@[simp] theorem inp_setPos (g : PlanarSlice) (p : ℕ) : (g.setPos p).inp = g.inp := by
  cases g <;> rfl

@[simp] theorem out_setPos (g : PlanarSlice) (p : ℕ) : (g.setPos p).out = g.out := by
  cases g <;> rfl

@[simp] theorem setPos_setPos (g : PlanarSlice) (p q : ℕ) : (g.setPos p).setPos q = g.setPos q := by
  cases g <;> rfl

@[simp] theorem fits_nil : Fits a [] b ↔ a = b := .rfl

@[simp] theorem fits_min : Fits a (min p :: w) b ↔ p ≤ a ∧ Fits (a + 2) w b := .rfl

@[simp] theorem fits_max : Fits a (max p :: w) b ↔ p + 2 ≤ a ∧ Fits (a - 2) w b := .rfl

@[simp] theorem fits_cross {x : Option Bool} :
    Fits a (cross p x :: w) b ↔ p + 2 ≤ a ∧ Fits a w b := by
  refine and_congr_right fun h => ?_
  rw [show a - (cross p x).inp + (cross p x).out = a from Nat.sub_add_cancel (by omega)]

/-- Lists that fit one above the other can be joined. -/
theorem Fits.append (h : Fits a w b) (h' : Fits b v c) : Fits a (w ++ v) c := by
  induction w generalizing a with
  | nil => cases h; exact h'
  | cons g w ih => exact ⟨h.1, ih h.2⟩

/-- The two parts of a list that fits fit one above the other. -/
theorem Fits.of_append (h : Fits a (w ++ v) c) : ∃ b, Fits a w b ∧ Fits b v c := by
  induction w generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons g w ih =>
    obtain ⟨b, h1, h2⟩ := ih h.2
    exact ⟨b, ⟨h.1, h1⟩, h2⟩

/-- The number of strands at the bottom determines the number of strands at the top. -/
theorem Fits.eq (h : Fits a w b) (h' : Fits a w c) : b = c := by
  induction w generalizing a with
  | nil => exact h.symm.trans h'
  | cons g w ih => exact ih h.2 h'.2

/-- The slice with `p` more strands on its left. -/
def shift (p : ℕ) (g : PlanarSlice) : PlanarSlice := g.setPos (p + g.pos)

/-- The slices of a list with `p` more strands on their left. -/
def sh (p : ℕ) (w : List PlanarSlice) : List PlanarSlice := w.map (shift p)

@[simp] theorem sh_nil (p : ℕ) : sh p [] = [] := rfl

@[simp] theorem sh_cons (p : ℕ) (g : PlanarSlice) (w : List PlanarSlice) :
    sh p (g :: w) = g.shift p :: sh p w := rfl

@[simp] theorem sh_append (p : ℕ) (w v : List PlanarSlice) : sh p (w ++ v) = sh p w ++ sh p v :=
  List.map_append

@[simp] theorem shift_min (p q : ℕ) : (min q).shift p = min (p + q) := rfl

@[simp] theorem shift_max (p q : ℕ) : (max q).shift p = max (p + q) := rfl

@[simp] theorem shift_cross (p q : ℕ) (x : Option Bool) :
    (cross q x).shift p = cross (p + q) x := rfl

@[simp] theorem pos_shift (p : ℕ) (g : PlanarSlice) : (g.shift p).pos = p + g.pos := pos_setPos ..

@[simp] theorem inp_shift (p : ℕ) (g : PlanarSlice) : (g.shift p).inp = g.inp := inp_setPos ..

@[simp] theorem out_shift (p : ℕ) (g : PlanarSlice) : (g.shift p).out = g.out := out_setPos ..

theorem shift_shift (p q : ℕ) (g : PlanarSlice) : (g.shift q).shift p = g.shift (p + q) := by
  simp [shift, Nat.add_assoc]

theorem sh_sh (p q : ℕ) (w : List PlanarSlice) : sh p (sh q w) = sh (p + q) w := by
  simp [sh, Function.comp_def, shift_shift]

@[simp] theorem sh_zero (w : List PlanarSlice) : sh 0 w = w := by
  have h : shift 0 = id := by
    funext g
    cases g <;> simp
  simp [sh, h]

/-- A list fits beside further strands on its left. -/
theorem Fits.left (h : Fits a w b) (p : ℕ) : Fits (p + a) (sh p w) (p + b) := by
  induction w generalizing a with
  | nil => exact congrArg (p + ·) h
  | cons g w ih =>
    have h1 := h.1
    refine ⟨by simpa [Nat.add_assoc] using h1, ?_⟩
    rw [inp_shift, out_shift, show p + a - g.inp + g.out = p + (a - g.inp + g.out) by omega]
    exact ih h.2

/-- Further strands on the left are left out. -/
theorem Fits.of_left {p : ℕ} (h : Fits (p + a) (sh p w) (p + b)) : Fits a w b := by
  induction w generalizing a with
  | nil => exact Nat.add_left_cancel h
  | cons g w ih =>
    obtain ⟨h1, h2⟩ := h
    rw [pos_shift, inp_shift] at h1
    rw [inp_shift, out_shift, show p + a - g.inp + g.out = p + (a - g.inp + g.out) by omega] at h2
    exact ⟨by omega, ih h2⟩

/-- A list fits beside further strands on its right. -/
theorem Fits.right (h : Fits a w b) (r : ℕ) : Fits (a + r) w (b + r) := by
  induction w generalizing a with
  | nil => exact congrArg (· + r) h
  | cons g w ih =>
    have h1 := h.1
    refine ⟨by omega, ?_⟩
    rw [show a + r - g.inp + g.out = a - g.inp + g.out + r by omega]
    exact ih h.2

/-! ### Moves -/

/-- One planar isotopy or virtual move inside a list that fits between `a` and `b` strands. -/
def JoinStep (a b : ℕ) (w w' : List PlanarSlice) : Prop :=
  Fits a w b ∧ Fits a w' b ∧ ∃ u v l l', (IsotopyMove l l' ∨ VirtualMove l l') ∧
    w = u ++ l ++ v ∧ w' = u ++ l' ++ v

/-- The lists `w` and `w'` fit between `a` and `b` strands and are joined by planar isotopies and
virtual moves. -/
def Joined (a b : ℕ) (w w' : List PlanarSlice) : Prop :=
  Fits a w b ∧ Relation.EqvGen (JoinStep a b) w w'

theorem Joined.refl (h : Fits a w b) : Joined a b w w := ⟨h, .refl w⟩

/-- Both lists fit. -/
theorem Joined.fits (h : Joined a b w w') : Fits a w' b := by
  obtain ⟨h, h'⟩ := h
  have : Fits a w b ↔ Fits a w' b := by
    clear h
    induction h' with
    | rel _ _ h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact this.1 h

theorem Joined.symm (h : Joined a b w w') : Joined a b w' w := ⟨h.fits, h.2.symm⟩

theorem Joined.trans (h : Joined a b w w') (h' : Joined a b w' v) : Joined a b w v :=
  ⟨h.1, h.2.trans _ _ _ h'.2⟩

instance : Trans (Joined a b) (Joined a b) (Joined a b) := ⟨Joined.trans⟩

/-- The two sides of a move are joined. -/
theorem Joined.of_move (h : IsotopyMove l l' ∨ VirtualMove l l') (hl : Fits a l b)
    (hl' : Fits a l' b) : Joined a b l l' :=
  ⟨hl, .rel _ _ ⟨hl, hl', [], [], l, l', h, by simp, by simp⟩⟩

/-- Joined lists are joined inside a longer list. -/
theorem Joined.context (h : Joined b c w w') (hu : Fits a v b) (hv : Fits c v' d) :
    Joined a d (v ++ w ++ v') (v ++ w' ++ v') := by
  refine ⟨(hu.append h.1).append hv, ?_⟩
  obtain ⟨-, h⟩ := h
  induction h with
  | rel w w' h =>
    obtain ⟨h1, h2, x, y, l, l', hl, rfl, rfl⟩ := h
    exact .rel _ _ ⟨(hu.append h1).append hv, (hu.append h2).append hv, v ++ x, y ++ v', l, l', hl,
      by simp, by simp⟩
  | refl w => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Joined lists one above the other are joined. -/
theorem Joined.append (h : Joined a b w w') (h' : Joined b c v v') :
    Joined a c (w ++ v) (w' ++ v') := by
  have h1 := h.context (v := []) (a := a) rfl h'.1
  have h2 := h'.context (v' := []) (d := c) h.fits rfl
  simp only [List.nil_append, List.append_nil] at h1 h2
  exact h1.trans h2

theorem Joined.append_left (h : Joined b c v v') (hw : Fits a w b) :
    Joined a c (w ++ v) (w ++ v') :=
  (Joined.refl hw).append h

theorem Joined.append_right (h : Joined a b w w') (hv : Fits b v c) :
    Joined a c (w ++ v) (w' ++ v) :=
  h.append (.refl hv)

/-- A move stays a move beside further strands. -/
theorem move_sh (p : ℕ) (h : IsotopyMove l l' ∨ VirtualMove l l') :
    IsotopyMove (sh p l) (sh p l') ∨ VirtualMove (sh p l) (sh p l') := by
  rcases h with h | h
  · refine .inl ?_
    cases h with
    | exchange g h d =>
      have h1 := IsotopyMove.exchange (g.shift p) (h.shift p) d
      have h2 : ∀ q, (h.shift p).setPos (p + q) = (h.setPos q).shift p := by
        intro q; cases h <;> rfl
      simpa [h2, Nat.add_assoc] using h1
    | straighten_left q => exact .straighten_left (p + q)
    | straighten_right q => exact .straighten_right (p + q)
    | turn_max q x => exact .turn_max (p + q) x
    | turn_min q x => exact .turn_min (p + q) x
  · refine .inr ?_
    cases h with
    | curl_max q => exact .curl_max (p + q)
    | curl_min q => exact .curl_min (p + q)
    | cancel q => exact .cancel (p + q)
    | pass q x => exact .pass (p + q) x

/-- Joined lists are joined beside further strands on their left. -/
theorem Joined.left (h : Joined a b w w') (p : ℕ) :
    Joined (p + a) (p + b) (sh p w) (sh p w') := by
  refine ⟨h.1.left p, ?_⟩
  obtain ⟨-, h⟩ := h
  induction h with
  | rel w w' h =>
    obtain ⟨h1, h2, x, y, l, l', hl, rfl, rfl⟩ := h
    exact .rel _ _ ⟨h1.left p, h2.left p, sh p x, sh p y, _, _, move_sh p hl, by simp, by simp⟩
  | refl w => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Joined lists are joined beside further strands on their right. -/
theorem Joined.right (h : Joined a b w w') (r : ℕ) : Joined (a + r) (b + r) w w' :=
  ⟨h.1.right r, h.2.mono fun _ _ h => ⟨h.1.right r, h.2.1.right r, h.2.2⟩⟩

/-- The numbers of strands may be written differently. -/
theorem Joined.cast (h : Joined a b w w') (ha : a = c := by omega) (hb : b = d := by omega) :
    Joined c d w w' := by
  subst ha hb
  exact h

/-- A single slice fits. -/
theorem fits_singleton (h : g.pos + g.inp ≤ a) (e : a - g.inp + g.out = b) : Fits a [g] b := ⟨h, e⟩

/-- Two slices side by side exchange their heights. -/
theorem joined_exchange (hg : g.pos + g.inp ≤ a) (hh : h.pos + h.inp ≤ c) :
    Joined (a + c) (a - g.inp + g.out + (c - h.inp + h.out))
      [g, h.shift (a - g.inp + g.out)] [h.shift a, g] := by
  have h1 := IsotopyMove.exchange g h (a - g.pos - g.inp + h.pos)
  have e1 : h.setPos (g.pos + g.out + (a - g.pos - g.inp + h.pos)) =
      h.shift (a - g.inp + g.out) := by
    rw [shift]; congr 1; omega
  have e2 : h.setPos (g.pos + g.inp + (a - g.pos - g.inp + h.pos)) = h.shift a := by
    rw [shift]; congr 1; omega
  rw [e1, e2] at h1
  refine .of_move (.inl h1) ⟨by omega, fits_singleton ?_ ?_⟩ ⟨?_, fits_singleton ?_ ?_⟩ <;>
    simp only [pos_shift, inp_shift, out_shift] <;> omega

/-- **Exchange of heights.**  A list of slices on the left and a list on the right. -/
theorem joined_comm (hw : Fits a w b) (hv : Fits c v d) :
    Joined (a + c) (b + d) (w ++ sh b v) (sh a v ++ w) := by
  have single : ∀ {a c d : ℕ} {g : PlanarSlice} {v : List PlanarSlice}, g.pos + g.inp ≤ a →
      Fits c v d → Joined (a + c) (a - g.inp + g.out + d) (g :: sh (a - g.inp + g.out) v)
        (sh a v ++ [g]) := by
    intro a c d g v hg hv
    induction v generalizing c with
    | nil =>
      cases hv
      exact .refl (fits_singleton (by omega) (by omega))
    | cons h v ih =>
      have hh := hv.1
      have h1 := (joined_exchange hg hh).append_right (hv.2.left (a - g.inp + g.out))
      have h2 := (ih hv.2).append_left (w := [h.shift a]) (a := a + c)
        (fits_singleton (by simp; omega) (by simp; omega))
      exact h1.trans (by simpa using h2)
  induction w generalizing a with
  | nil =>
    cases hw
    rw [List.nil_append, List.append_nil]
    exact .refl (hv.left _)
  | cons g w ih =>
    have hg := hw.1
    have h1 := (ih hw.2).append_left (w := [g]) (a := a + c)
      (fits_singleton (by omega) (by omega))
    have h2 := (single hg hv).append_right (hw.2.right d)
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2

/-! ### A strand passes -/

/-- The virtual crossings of the neighbouring strands at the given positions. -/
def virt (v : List ℕ) : List PlanarSlice := v.map fun p => cross p none

@[simp] theorem virt_nil : virt [] = [] := rfl

@[simp] theorem virt_cons (p : ℕ) (v : List ℕ) : virt (p :: v) = cross p none :: virt v := rfl

@[simp] theorem virt_append (v v' : List ℕ) : virt (v ++ v') = virt v ++ virt v' := List.map_append

/-- Virtual crossings fit. -/
theorem fits_virt {v : List ℕ} (h : ∀ p ∈ v, p + 2 ≤ a) : Fits a (virt v) a := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    rw [List.forall_mem_cons] at h
    exact fits_cross.2 ⟨h.1, ih h.2⟩

/-- Virtual crossings keep the number of strands. -/
theorem eq_of_fits_virt {v : List ℕ} (h : Fits a (virt v) b) : a = b := by
  induction v generalizing a with
  | nil => exact h
  | cons p v ih =>
    have h1 : p + 2 ≤ a := h.1
    have h2 : a - 2 + 2 = b := ih h.2
    omega

/-- Virtual crossings followed by the same ones in the opposite order are removed. -/
theorem joined_cancel {v : List ℕ} (h : ∀ p ∈ v, p + 2 ≤ a) :
    Joined a a (virt v ++ virt v.reverse) [] := by
  induction v with
  | nil => exact .refl rfl
  | cons p v ih =>
    have hv := fits_virt h
    rw [List.forall_mem_cons] at h
    have hp : Fits a [cross p none] a := fits_virt (v := [p]) (by simpa using h.1)
    have h1 := (ih h.2).context hp hp
    have h2 := Joined.of_move (.inr (.cancel p)) (hp.append hp) rfl
    simp only [List.reverse_cons, virt_append, virt_cons, virt_nil] at h1 h2 ⊢
    simpa using h1.trans h2

/-- A strand with virtual crossings passes a minimum, a maximum or a crossing of its neighbours. -/
theorem joined_pass_local (g : PlanarSlice) :
    Joined (g.pos + g.inp + 1) (g.pos + g.out + 1)
      (virt ((List.range g.inp).map (g.pos + ·)) ++ [g])
      (g.shift 1 :: virt ((List.range g.out).map (g.pos + ·))) := by
  cases g with
  | min p =>
    have h1 := (Joined.of_move (a := p + 1) (b := p + 3) (.inl (.turn_min p none))
      (by simp) (by simp)).append_right (v := [cross (p + 1) none]) (c := p + 3) (by simp)
    have h2 := (joined_cancel (a := p + 3) (v := [p + 1]) (by simp)).append_left
      (w := [min p]) (a := p + 1) (by simp)
    simpa [Nat.add_comm 1 p, pos, inp, out, List.range_succ] using h2.symm.trans h1
  | max p =>
    have h1 := (Joined.of_move (a := p + 3) (b := p + 1) (.inl (.turn_max p none))
      (by simp) (by simp)).append_left (w := [cross p none]) (a := p + 3) (by simp)
    have h2 := (joined_cancel (a := p + 3) (v := [p]) (by simp)).append_right
      (v := [max (p + 1)]) (c := p + 1) (by simp)
    simpa [Nat.add_comm 1 p, pos, inp, out, List.range_succ] using h1.symm.trans h2
  | cross p x =>
    have hX : Fits (p + 3) (virt [p, p + 1]) (p + 3) := fits_virt (by simp)
    have hY : Fits (p + 3) (virt [p + 1, p]) (p + 3) := fits_virt (by simp)
    have hx : ∀ q ≤ p + 1, Fits (p + 3) [cross q x] (p + 3) := fun q hq => by simp; omega
    have h1 := (joined_cancel (a := p + 3) (v := [p + 1, p]) (by simp)).append_left
      (hX.append (hx p (by omega)))
    have h2 := (Joined.of_move (.inr (.pass p x)) ((hx p (by omega)).append hY)
      (hY.append (hx _ le_rfl))).context hX hX
    have h3 := (joined_cancel (a := p + 3) (v := [p, p + 1]) (by simp)).append_right
      ((hx _ le_rfl).append hX)
    simpa [Nat.add_comm 1 p, pos, inp, out, List.range_succ] using (h1.symm.trans h2).trans h3

/-- A strand passes from the left to the right of a minimum, a maximum or a crossing. -/
theorem joined_pass_singleton (g : PlanarSlice) (r : ℕ) :
    Joined (g.pos + g.inp + r + 1) (g.pos + g.out + r + 1)
      (virt (List.range (g.pos + g.inp + r)) ++ [g])
      (g.shift 1 :: virt (List.range (g.pos + g.out + r))) := by
  induction r with
  | zero =>
    have h1 := (joined_pass_local g).append_left (w := virt (List.range g.pos))
      (a := g.pos + g.inp + 1) (fits_virt (by simp; omega))
    have h2 := (joined_comm (a := g.pos + 1) (w := virt (List.range g.pos))
      (fits_virt (by simp; omega)) (fits_singleton (g := g.setPos 0) (a := g.inp) (b := g.out)
        (by cases g <;> simp) (by cases g <;> simp))).append_right
          (v := virt ((List.range g.out).map (g.pos + ·))) (c := g.pos + 1 + g.out)
          (fits_virt (by simp; omega))
    have e : (g.setPos 0).shift (g.pos + 1) = g.shift 1 := by
      cases g <;> simp [setPos, pos, Nat.add_comm]
    rw [Nat.add_right_comm, Nat.add_right_comm _ 1] at h2
    simp only [sh_cons, sh_nil, e, List.append_assoc] at h1 h2
    simpa [List.range_add] using h1.trans h2
  | succ r ih =>
    have e : IsotopyMove [g, cross (g.pos + g.out + r) none] [cross (g.pos + g.inp + r) none, g] :=
      .exchange g (cross 0 none) r
    have h1 := (Joined.of_move (a := g.pos + g.inp + r + 1 + 1) (b := g.pos + g.out + r + 1 + 1)
      (.inl e) (by cases g <;> simp [pos, inp, out] <;> omega)
      (by cases g <;> simp [pos, inp, out] <;> omega)).append_left
          (w := virt (List.range (g.pos + g.inp + r))) (a := g.pos + g.inp + r + 1 + 1)
          (fits_virt (by simp; omega))
    have h2 := (ih.right 1).append_right (v := [cross (g.pos + g.out + r) none])
      (c := g.pos + g.out + r + 1 + 1) (by simp)
    have h3 := h1.symm.trans (by simpa using h2)
    simpa [← Nat.add_assoc, List.range_succ] using h3

/-- **A strand passes a list of slices** from the left to the right. -/
theorem joined_pass (hw : Fits c w d) :
    Joined (c + 1) (d + 1) (virt (List.range c) ++ w) (sh 1 w ++ virt (List.range d)) := by
  induction w generalizing c with
  | nil =>
    obtain rfl : c = d := hw
    simpa using Joined.refl (fits_virt (a := c + 1) (v := List.range c) (by simp; omega))
  | cons g w ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hw.1
    have h1 := hw.2
    rw [show g.pos + g.inp + r - g.inp + g.out = g.pos + g.out + r by omega] at h1
    have h2 := (ih h1).append_left (w := [g.shift 1]) (a := g.pos + g.inp + r + 1)
      (fits_singleton (by simp; omega) (by simp; omega))
    have h3 := (joined_pass_singleton g r).append_right (h1.right 1)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2 h3
    exact h3.trans h2

end WKnot.PlanarSlice
