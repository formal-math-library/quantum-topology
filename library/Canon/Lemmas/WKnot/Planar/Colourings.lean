/-
The number of colourings of a planar diagram does not change under the moves.
-/
import Canon.Lemmas.WKnot.Planar.Rows
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Colourings of planar diagrams

The number of colourings of the strands by two colours does not change under any move.

## Main results

* `WKnot.PlanarSlice.colourings_congr`: moves keep the number of colourings.
* `WKnot.PlanarSlice.Joined.colourings_eq`: joined lists have the same number of colourings.
-/

namespace WKnot.PlanarSlice

variable {a b c p : ℕ} {g h : PlanarSlice} {w w' u v l l' : List PlanarSlice} {A B R : List Bool}
  {x y z : Bool} {o : Option Bool}

theorem colourings_min (hA : A.length = p) : colourings (min p :: w) (A ++ B) =
    colourings w (A ++ false :: false :: B) + colourings w (A ++ true :: true :: B) := by
  subst hA
  simp [colourings]

theorem colourings_max (hA : A.length = p) : colourings (max p :: w) (A ++ x :: y :: B) =
    if x = y then colourings w (A ++ B) else 0 := by
  subst hA
  simp [colourings]

theorem colourings_cross (hA : A.length = p) :
    colourings (cross p o :: w) (A ++ x :: y :: B) = colourings w (A ++ y :: x :: B) := by
  subst hA
  simp [colourings]

theorem colourings_min_succ (hA : A.length = p) : colourings (min (p + 1) :: w) (A ++ x :: B) =
    colourings w (A ++ x :: false :: false :: B) + colourings w (A ++ x :: true :: true :: B) := by
  simpa using colourings_min (w := w) (A := A ++ [x]) (B := B) (p := p + 1) (by simpa using hA)

theorem colourings_max_succ (hA : A.length = p) :
    colourings (max (p + 1) :: w) (A ++ x :: y :: z :: B) =
      if y = z then colourings w (A ++ x :: B) else 0 := by
  simpa using colourings_max (w := w) (A := A ++ [x]) (B := B) (p := p + 1) (by simpa using hA)

theorem colourings_cross_succ (hA : A.length = p) :
    colourings (cross (p + 1) o :: w) (A ++ x :: y :: z :: B) =
      colourings w (A ++ x :: z :: y :: B) := by
  simpa using colourings_cross (w := w) (A := A ++ [x]) (B := B) (p := p + 1) (o := o)
    (by simpa using hA)

/-- The colours above a slice, for given colours below it. -/
def outs : PlanarSlice → List Bool → Finset (List Bool)
  | min _, _ => {[false, false], [true, true]}
  | max _, I => if I = [true, true] ∨ I = [false, false] then {[]} else ∅
  | cross _ _, I => {I.reverse}

@[simp] theorem outs_setPos (g : PlanarSlice) (p : ℕ) : (g.setPos p).outs = g.outs := by
  cases g <;> rfl

theorem colourings_cons {I : List Bool} (hA : A.length = g.pos) (hI : I.length = g.inp) :
    colourings (g :: w) (A ++ (I ++ B)) = ∑ O ∈ g.outs I, colourings w (A ++ (O ++ B)) := by
  cases g with
  | min p =>
    obtain rfl := List.length_eq_zero_iff.1 hI
    simp [colourings_min (show A.length = p from hA), outs]
  | max p =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hI
    cases x <;> cases y <;> simp [colourings_max (show A.length = p from hA), outs]
  | cross p o =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hI
    simp [colourings_cross (show A.length = p from hA), outs]

/-- Every row of strands is cut at a slice that fits. -/
theorem exists_row_middle {α : Type*} {R : List α} {p q : ℕ} (h : p + q ≤ R.length) :
    ∃ A I B, A.length = p ∧ I.length = q ∧ R = A ++ (I ++ B) :=
  ⟨R.take p, (R.drop p).take q, (R.drop p).drop q, by simp; omega, by simp; omega, by simp⟩

/-- The colours above a slice. -/
theorem length_of_mem_outs {I O : List Bool} (h : O ∈ g.outs I) (hI : I.length = g.inp) :
    O.length = g.out := by
  cases g with
  | min p =>
    simp only [outs, Finset.mem_insert, Finset.mem_singleton] at h
    obtain rfl | rfl := h <;> rfl
  | max p =>
    simp only [outs] at h
    split_ifs at h <;> simp_all [out]
  | cross p o => simp_all [outs, out, inp]

/-- Lists with the same colourings have the same colourings above other slices. -/
theorem colourings_append_congr
    (h : ∀ R : List Bool, R.length = b → colourings w R = colourings w' R)
    (hu : Fits R.length u b) : colourings (u ++ w) R = colourings (u ++ w') R := by
  induction u generalizing R with
  | nil => exact h R hu
  | cons g u ih =>
    obtain ⟨A, I, B, hA, hI, rfl⟩ := exists_row_middle hu.1
    rw [List.cons_append, List.cons_append, colourings_cons hA hI, colourings_cons hA hI]
    refine Finset.sum_congr rfl fun O hO => ih ?_
    have h1 := hu.2
    have h2 := length_of_mem_outs hO hI
    rwa [show (A ++ (I ++ B)).length - g.inp + g.out = (A ++ (O ++ B)).length by
      simp; omega] at h1

/-- Slices side by side. -/
theorem colourings_exchange (g h : PlanarSlice) (d : ℕ)
    (hR : g.pos + g.inp + d + h.inp ≤ R.length) :
    colourings (g :: h.setPos (g.pos + g.out + d) :: w) R =
      colourings (h.setPos (g.pos + g.inp + d) :: g :: w) R := by
  obtain ⟨A, I, B, hA, hI, rfl⟩ := exists_row_middle (p := g.pos) (q := g.inp) (R := R) (by omega)
  obtain ⟨M, J, B, hM, hJ, rfl⟩ := exists_row_middle (p := d) (q := h.inp) (R := B)
    (by simp at hR; omega)
  rw [colourings_cons hA hI]
  have h1 : ∀ O ∈ g.outs I, colourings (h.setPos (g.pos + g.out + d) :: w)
      (A ++ (O ++ (M ++ (J ++ B)))) =
        ∑ P ∈ h.outs J, colourings w (A ++ (O ++ (M ++ (P ++ B)))) := by
    intro O hO
    have h2 := colourings_cons (g := h.setPos (g.pos + g.out + d)) (w := w) (A := A ++ O ++ M)
      (I := J) (B := B) (by simp [hA, hM, length_of_mem_outs hO hI, Nat.add_assoc])
      (by simpa using hJ)
    simpa using h2
  have h3 := colourings_cons (g := h.setPos (g.pos + g.inp + d)) (w := g :: w) (A := A ++ I ++ M)
      (I := J) (B := B) (by simp [hA, hM, hI, Nat.add_assoc]) (by simpa using hJ)
  simp only [List.append_assoc, outs_setPos] at h3
  rw [Finset.sum_congr rfl h1, h3, Finset.sum_comm]
  exact Finset.sum_congr rfl fun P _ => (colourings_cons hA hI).symm

/-- Every move keeps the colourings of the slices above it. -/
theorem colourings_move (h : IsotopyMove l l' ∨ VirtualMove l l' ∨ RealMove l l' ∨ OverMove l l')
    (hf : Fits R.length l b) (hf' : Fits R.length l' c) :
    colourings (l ++ w) R = colourings (l' ++ w) R := by
  rcases h with h | h | h | h
  · cases h with
    | exchange g h d => exact colourings_exchange g h d (by simpa using hf'.1)
    | straighten_left p =>
      obtain ⟨A, x, B, hA, rfl⟩ := exists_row_one (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      cases x <;> simp [colourings_min hA, colourings_max_succ hA]
    | straighten_right p =>
      obtain ⟨A, x, B, hA, rfl⟩ := exists_row_one (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      cases x <;> simp [colourings_max hA, colourings_min_succ hA]
    | turn_max p o =>
      obtain ⟨A, x, y, z, B, hA, rfl⟩ := exists_row_three (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      simp [colourings_max hA, colourings_max_succ hA, colourings_cross hA,
        colourings_cross_succ hA]
    | turn_min p o =>
      obtain ⟨A, x, B, hA, rfl⟩ := exists_row_one (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      simp [colourings_min hA, colourings_min_succ hA, colourings_cross hA,
        colourings_cross_succ hA]
  · cases h with
    | curl_max p =>
      obtain ⟨A, x, y, B, hA, rfl⟩ := exists_row_two (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      simp [colourings_max hA, colourings_cross hA, eq_comm]
    | curl_min p =>
      obtain ⟨A, B, hA, rfl⟩ := exists_row (n := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      simp [colourings_min hA, colourings_cross hA]
    | cancel p =>
      obtain ⟨A, x, y, B, hA, rfl⟩ := exists_row_two (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      simp [colourings_cross hA]
    | pass p o =>
      obtain ⟨A, x, y, z, B, hA, rfl⟩ := exists_row_three (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      simp [colourings_cross hA, colourings_cross_succ hA]
  · cases h with
    | spin p b =>
      obtain ⟨A, x, B, hA, rfl⟩ := exists_row_one (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      cases x <;> simp [colourings_max hA, colourings_max_succ hA, colourings_min hA,
        colourings_min_succ hA, colourings_cross hA, colourings_cross_succ hA]
    | cancel p b =>
      obtain ⟨A, x, y, B, hA, rfl⟩ := exists_row_two (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      simp [colourings_cross hA]
    | pass p b c d h =>
      obtain ⟨A, x, y, z, B, hA, rfl⟩ := exists_row_three (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      simp [colourings_cross hA, colourings_cross_succ hA]
  · cases h with
    | over p =>
      obtain ⟨A, x, y, z, B, hA, rfl⟩ := exists_row_three (p := p) (R := R)
        (by simp [Fits, pos, inp, out] at hf; omega)
      simp [colourings_cross hA, colourings_cross_succ hA]

/-- **Every move keeps the number of colourings.** -/
theorem colourings_congr (h : IsotopyMove l l' ∨ VirtualMove l l' ∨ RealMove l l' ∨ OverMove l l')
    (hf : Fits R.length (u ++ l ++ v) b) (hf' : Fits R.length (u ++ l' ++ v) c) :
    colourings (u ++ l ++ v) R = colourings (u ++ l' ++ v) R := by
  rw [List.append_assoc] at hf hf' ⊢
  rw [List.append_assoc]
  obtain ⟨a, h1, h2⟩ := hf.of_append
  obtain ⟨a', h1', h2'⟩ := hf'.of_append
  obtain rfl := h1.eq h1'
  obtain ⟨_, h3, _⟩ := h2.of_append
  obtain ⟨_, h3', _⟩ := h2'.of_append
  exact colourings_append_congr (fun R hR => by subst hR; exact colourings_move h h3 h3') h1

/-- Joined lists have the same colourings. -/
theorem Joined.colourings_eq (h : Joined a b w w') (hR : R.length = a) :
    colourings w R = colourings w' R := by
  subst hR
  obtain ⟨-, h⟩ := h
  induction h with
  | rel _ _ h =>
    obtain ⟨h1, h2, u, v, l, l', h, rfl, rfl⟩ := h
    exact colourings_congr (h.imp_right .inl) h1 h2
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end WKnot.PlanarSlice
