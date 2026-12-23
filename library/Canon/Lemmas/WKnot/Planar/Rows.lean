/-
Parts of a planar diagram and the rows of strands between them.
-/
import Canon.Lemmas.WKnot.GaussDiagram
import Canon.Lemmas.WKnot.Planar.Joined

/-!
# Parts of a planar diagram

A planar diagram of a long virtual knot is a list of slices.  This file says how the passages of a
diagram are read slice by slice.
-/

namespace WKnot

namespace PlanarSlice

variable {ι κ : Type*} {g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {u v w : List PlanarSlice}
  {A B R R' S : List (ℕ × Bool)} {cs : List (ι × ℤˣ)} {p a b : ℕ} {x y z : ℕ × Bool}

/-! ### Rows of strands -/

/-- A row of strands has a part on the left of its entry number `p`. -/
theorem exists_row {α : Type*} {R : List α} {n : ℕ} (h : n ≤ R.length) :
    ∃ A B, A.length = n ∧ R = A ++ B :=
  ⟨R.take n, R.drop n, by simpa using h, by simp⟩

/-- A row with more than `p` strands. -/
theorem exists_row_one {α : Type*} {R : List α} (h : p + 1 ≤ R.length) :
    ∃ A x B, A.length = p ∧ R = A ++ x :: B := by
  obtain ⟨A, B, rfl, rfl⟩ := exists_row (Nat.le_of_succ_le h)
  match B with
  | [] => simp at h
  | x :: B => exact ⟨A, x, B, rfl, rfl⟩

/-- A row with more than `p + 1` strands. -/
theorem exists_row_two {α : Type*} {R : List α} (h : p + 2 ≤ R.length) :
    ∃ A x y B, A.length = p ∧ R = A ++ x :: y :: B := by
  obtain ⟨A, x, B, rfl, rfl⟩ := exists_row_one (R := R) (Nat.le_of_succ_le h)
  match B with
  | [] => simp at h
  | y :: B => exact ⟨A, x, y, B, rfl, rfl⟩

/-- A row with more than `p + 2` strands. -/
theorem exists_row_three {α : Type*} {R : List α} (h : p + 3 ≤ R.length) :
    ∃ A x y z B, A.length = p ∧ R = A ++ x :: y :: z :: B := by
  obtain ⟨A, x, y, B, rfl, rfl⟩ := exists_row_two (R := R) (Nat.le_of_succ_le h)
  match B with
  | [] => simp at h
  | z :: B => exact ⟨A, x, y, z, B, rfl, rfl⟩

/-! ### Reading one slice -/

/-- Nothing is read. -/
theorem reads_nil : Reads g [] R S cs ↔ R = S ∧ cs = [] := Iff.rfl

/-- A minimum is read. -/
theorem reads_min (h : A.length = p) : Reads g (min p :: w) (A ++ B) S cs ↔
    ∃ x : ℕ × Bool, Reads g w (A ++ x :: (x.1, !x.2) :: B) S cs := by
  constructor
  · rintro ⟨A', B', t, up, h', hR, hr⟩
    obtain ⟨rfl, rfl⟩ := List.append_inj hR (h.trans h'.symm)
    exact ⟨(t, up), hr⟩
  · rintro ⟨x, hr⟩
    exact ⟨A, B, x.1, x.2, h, rfl, hr⟩

/-- A maximum is read. -/
theorem reads_max (h : A.length = p) : Reads g (max p :: w) (A ++ x :: y :: B) S cs ↔
    y = (x.1, !x.2) ∧ Reads g w (A ++ B) S cs := by
  constructor
  · rintro ⟨A', B', t, up, h', hR, hr⟩
    obtain ⟨rfl, e⟩ := List.append_inj hR (h.trans h'.symm)
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using e
    exact ⟨rfl, hr⟩
  · rintro ⟨rfl, hr⟩
    exact ⟨A, B, x.1, x.2, h, rfl, hr⟩

/-- A virtual crossing is read. -/
theorem reads_virtual (h : A.length = p) :
    Reads g (cross p none :: w) (A ++ x :: y :: B) S cs ↔ Reads g w (A ++ y :: x :: B) S cs := by
  constructor
  · rintro ⟨A', B', x', y', h', hR, hr⟩
    obtain ⟨rfl, e⟩ := List.append_inj hR (h.trans h'.symm)
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using e
    exact hr
  · exact fun hr => ⟨A, B, x, y, h, rfl, hr⟩

/-- A real crossing is read. -/
theorem reads_real {b : Bool} (h : A.length = p) :
    Reads g (cross p (some b) :: w) (A ++ x :: y :: B) S cs ↔
    ∃ s t a cs', x = below s x.2 ∧ y = below t y.2 ∧ cs = a :: cs' ∧
      g[s]? = some (if b then .inl a else .inr a) ∧ g[t]? = some (if b then .inr a else .inl a) ∧
      a.2 = (if b = (x.2 == y.2) then 1 else -1) ∧
      Reads g w (A ++ above t y.2 :: above s x.2 :: B) S cs' := by
  constructor
  · rintro ⟨A', B', s, t, up, up', a, cs', h', hR, rfl, hs, ht, ha, hr⟩
    obtain ⟨rfl, e⟩ := List.append_inj hR (h.trans h'.symm)
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using e
    exact ⟨s, t, a, cs', rfl, rfl, rfl, hs, ht, ha, hr⟩
  · rintro ⟨s, t, a, cs', hx, hy, rfl, hs, ht, ha, hr⟩
    exact ⟨A, B, s, t, x.2, y.2, a, cs', h, by rw [← hx, ← hy], rfl, hs, ht, ha, hr⟩

/-- A minimum on the right of one more strand is read. -/
theorem reads_min_succ (h : A.length = p) : Reads g (min (p + 1) :: w) (A ++ z :: B) S cs ↔
    ∃ x : ℕ × Bool, Reads g w (A ++ z :: x :: (x.1, !x.2) :: B) S cs := by
  simpa using reads_min (g := g) (A := A ++ [z]) (B := B) (p := p + 1) (by simpa using h)

/-- A maximum on the right of one more strand is read. -/
theorem reads_max_succ (h : A.length = p) :
    Reads g (max (p + 1) :: w) (A ++ z :: x :: y :: B) S cs ↔
      y = (x.1, !x.2) ∧ Reads g w (A ++ z :: B) S cs := by
  simpa using reads_max (g := g) (A := A ++ [z]) (B := B) (p := p + 1) (by simpa using h)

/-- A virtual crossing on the right of one more strand is read. -/
theorem reads_virtual_succ (h : A.length = p) :
    Reads g (cross (p + 1) none :: w) (A ++ z :: x :: y :: B) S cs ↔
      Reads g w (A ++ z :: y :: x :: B) S cs := by
  simpa using reads_virtual (g := g) (A := A ++ [z]) (B := B) (p := p + 1) (by simpa using h)

/-- A real crossing on the right of one more strand is read. -/
theorem reads_real_succ {b : Bool} (h : A.length = p) :
    Reads g (cross (p + 1) (some b) :: w) (A ++ z :: x :: y :: B) S cs ↔
    ∃ s t a cs', x = below s x.2 ∧ y = below t y.2 ∧ cs = a :: cs' ∧
      g[s]? = some (if b then .inl a else .inr a) ∧ g[t]? = some (if b then .inr a else .inl a) ∧
      a.2 = (if b = (x.2 == y.2) then 1 else -1) ∧
      Reads g w (A ++ z :: above t y.2 :: above s x.2 :: B) S cs' := by
  simpa only [List.append_assoc, List.singleton_append] using
    reads_real (g := g) (A := A ++ [z]) (B := B) (p := p + 1) (b := b) (by simpa using h)

/-! ### Reading several slices -/

/-- A diagram is read when its lower part and its upper part are. -/
theorem reads_append : Reads g (u ++ v) R R' cs ↔
    ∃ S c c', cs = c ++ c' ∧ Reads g u R S c ∧ Reads g v S R' c' := by
  induction u generalizing R cs with
  | nil =>
    simp only [List.nil_append, Reads]
    constructor
    · exact fun h => ⟨R, [], cs, rfl, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨S, c, c', rfl, ⟨rfl, rfl⟩, h⟩
      exact h
  | cons s u ih =>
    cases s with
    | min p =>
      simp only [List.cons_append, Reads, ih]
      constructor
      · rintro ⟨A, B, t, up, h, hR, S, c, c', hc, h1, h2⟩
        exact ⟨S, c, c', hc, ⟨A, B, t, up, h, hR, h1⟩, h2⟩
      · rintro ⟨S, c, c', hc, ⟨A, B, t, up, h, hR, h1⟩, h2⟩
        exact ⟨A, B, t, up, h, hR, S, c, c', hc, h1, h2⟩
    | max p =>
      simp only [List.cons_append, Reads, ih]
      constructor
      · rintro ⟨A, B, t, up, h, hR, S, c, c', hc, h1, h2⟩
        exact ⟨S, c, c', hc, ⟨A, B, t, up, h, hR, h1⟩, h2⟩
      · rintro ⟨S, c, c', hc, ⟨A, B, t, up, h, hR, h1⟩, h2⟩
        exact ⟨A, B, t, up, h, hR, S, c, c', hc, h1, h2⟩
    | cross p x =>
      cases x with
      | none =>
        simp only [List.cons_append, Reads, ih]
        constructor
        · rintro ⟨A, B, x, y, h, hR, S, c, c', hc, h1, h2⟩
          exact ⟨S, c, c', hc, ⟨A, B, x, y, h, hR, h1⟩, h2⟩
        · rintro ⟨S, c, c', hc, ⟨A, B, x, y, h, hR, h1⟩, h2⟩
          exact ⟨A, B, x, y, h, hR, S, c, c', hc, h1, h2⟩
      | some b =>
        simp only [List.cons_append, Reads, ih]
        constructor
        · rintro ⟨A, B, s, t, up, up', a, cs', h, hR, rfl, hs, ht, ha, S, c, c', rfl, h1, h2⟩
          exact ⟨S, a :: c, c', rfl, ⟨A, B, s, t, up, up', a, c, h, hR, rfl, hs, ht, ha, h1⟩, h2⟩
        · rintro ⟨S, _, c', rfl, ⟨A, B, s, t, up, up', a, c, h, hR, rfl, hs, ht, ha, h1⟩, h2⟩
          exact ⟨A, B, s, t, up, up', a, c ++ c', h, hR, rfl, hs, ht, ha, S, c, c', rfl, h1, h2⟩

/-- A slice is read independently of the strands beside it. -/
theorem exists_of_reads_singleton {s : PlanarSlice} (h : Reads g [s] R R' cs) :
    ∃ A I O B, A.length = s.pos ∧ I.length = s.inp ∧ O.length = s.out ∧ R = A ++ (I ++ B) ∧
      R' = A ++ (O ++ B) ∧
      ∀ A' B', Reads g [s.setPos A'.length] (A' ++ (I ++ B')) (A' ++ (O ++ B')) cs := by
  cases s with
  | min p =>
    obtain ⟨A, B, t, up, hA, rfl, rfl, rfl⟩ := h
    exact ⟨A, [], [(t, up), (t, !up)], B, hA, rfl, rfl, rfl, rfl,
      fun A' B' => ⟨A', B', t, up, rfl, rfl, rfl, rfl⟩⟩
  | max p =>
    obtain ⟨A, B, t, up, hA, rfl, rfl, rfl⟩ := h
    exact ⟨A, [(t, up), (t, !up)], [], B, hA, rfl, rfl, rfl, rfl,
      fun A' B' => ⟨A', B', t, up, rfl, rfl, rfl, rfl⟩⟩
  | cross p x =>
    cases x with
    | none =>
      obtain ⟨A, B, x, y, hA, rfl, rfl, rfl⟩ := h
      exact ⟨A, [x, y], [y, x], B, hA, rfl, rfl, rfl, rfl,
        fun A' B' => ⟨A', B', x, y, rfl, rfl, rfl, rfl⟩⟩
    | some b =>
      obtain ⟨A, B, s, t, up, up', a, cs', hA, rfl, rfl, hs, ht, ha, rfl, rfl⟩ := h
      exact ⟨A, [below s up, below t up'], [above t up', above s up], B, hA, rfl, rfl, rfl, rfl,
        fun A' B' => ⟨A', B', s, t, up, up', a, [], rfl, rfl, rfl, hs, ht, ha, rfl, rfl⟩⟩

/-- Slices that are read fit one above the other. -/
theorem Reads.fits (h : Reads g w R R' cs) : Fits R.length w R'.length := by
  induction w generalizing R cs with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons s w ih =>
    rw [← List.singleton_append, reads_append] at h
    obtain ⟨S, c, c', rfl, h1, h2⟩ := h
    obtain ⟨A, I, O, B, hA, hI, hO, rfl, rfl, -⟩ := exists_of_reads_singleton h1
    have := ih h2
    simp only [List.length_append, ← hA, ← hI, ← hO, Fits] at this ⊢
    refine ⟨by omega, ?_⟩
    rwa [show A.length + (I.length + B.length) - I.length + O.length =
      A.length + (O.length + B.length) by omega]

end PlanarSlice

end WKnot
