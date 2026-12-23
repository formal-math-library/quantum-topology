/-
Annular tangles that multiply by a tangle, and the identity annular tangle.
-/
import Canon.PlanarAlgebra.Operations

/-!
# Annular tangles from tangles

A list of slices without holes, put above or below a list of slices with one hole, gives again
a list with one hole.  So the product of a tangle with the action of an annular tangle is the
action of an annular tangle; the hole alone is the annular tangle that acts as the identity;
and an annular tangle put into the hole of an annular tangle is an annular tangle.
-/

namespace PlanarAlgebraB

universe u

variable {L : ℕ → Type u}

/-- A slice as a slice of the labels with holes: it is not a hole. -/
def Slice.unholed : Slice L → Slice (Holed L)
  | (i, Sum.inl c) => (i, Sum.inl c)
  | (i, Sum.inr x) => (i, Sum.inr ⟨x.1, some x.2⟩)

/-- Filling the holes does not change a slice that is not a hole. -/
theorem Slice.fill_unholed (t : List (Slice L)) (g : Slice L) : g.unholed.fill t = [g] := by
  rcases g with ⟨i, c | ⟨k, x⟩⟩ <;> rfl

/-- A slice that is not a hole contributes no hole. -/
theorem Slice.hole_unholed (g : Slice L) : g.unholed.hole = [] := by
  rcases g with ⟨i, c | ⟨k, x⟩⟩ <;> rfl

/-- A slice has the same number of upper end points when seen among the labels with holes. -/
theorem Slice.top_unholed (g : Slice L) : g.unholed.top = g.top := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩ <;> rfl

/-- A slice has the same number of lower end points when seen among the labels with holes. -/
theorem Slice.bot_unholed (g : Slice L) : g.unholed.bot = g.bot := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩ <;> rfl

/-- A slice that fits below a row still fits when seen among the labels with holes. -/
theorem Slice.Fits.unholed {s : Bool} {c : ℕ} {g : Slice L} (h : g.Fits s c) :
    g.unholed.Fits s c := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩ <;> exact h

/-- A list of slices seen among the labels with holes has no hole. -/
theorem holes_map_unholed (w : List (Slice L)) : holes (w.map Slice.unholed) = [] := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [List.map_cons, holes_cons, Slice.hole_unholed, ih]; rfl

/-- Filling the holes of a list of slices seen among the labels with holes gives the list back. -/
theorem fill_map_unholed (t w : List (Slice L)) : fill t (w.map Slice.unholed) = w := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [List.map_cons, fill_cons, Slice.fill_unholed, ih]; rfl

/-- A valid list of slices is valid when seen among the labels with holes. -/
theorem Valid.map_unholed {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    Valid s a (w.map Slice.unholed) b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    refine ⟨h.1.unholed, ?_⟩
    rw [Slice.top_unholed, Slice.bot_unholed]
    exact ih h.2

namespace AnnularTangle

variable {j k : ℕ}

/-- The product of a tangle with the action of an annular tangle is the action of an annular
tangle. -/
theorem exists_mul_left (T : TangleB L false k k) (A : AnnularTangle L j k) :
    ∃ A' : AnnularTangle L j k, ∀ X, A'.act X = T * A.act X := by
  obtain ⟨t⟩ := T
  obtain ⟨w⟩ := A
  refine ⟨ofWord (t.1.map Slice.unholed ++ w.1) ⟨t.2.map_unholed.append w.2.1, ?_⟩, ?_⟩
  · rw [holes_append, holes_map_unholed, w.2.2]; rfl
  · rintro ⟨x⟩
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    show fill x.1 (t.1.map Slice.unholed ++ w.1) = t.1 ++ fill x.1 w.1
    rw [fill_append, fill_map_unholed]

/-- The product of the action of an annular tangle with a tangle is the action of an annular
tangle. -/
theorem exists_mul_right (A : AnnularTangle L j k) (T : TangleB L false k k) :
    ∃ A' : AnnularTangle L j k, ∀ X, A'.act X = A.act X * T := by
  obtain ⟨t⟩ := T
  obtain ⟨w⟩ := A
  refine ⟨ofWord (w.1 ++ t.1.map Slice.unholed) ⟨w.2.1.append t.2.map_unholed, ?_⟩, ?_⟩
  · rw [holes_append, holes_map_unholed, w.2.2]; rfl
  · rintro ⟨x⟩
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    show fill x.1 (w.1 ++ t.1.map Slice.unholed) = fill x.1 w.1 ++ t.1
    rw [fill_append, fill_map_unholed]

/-- The hole alone is an annular tangle that acts as the identity. -/
theorem exists_act_eq_self (k : ℕ) : ∃ A : AnnularTangle L k k, ∀ X, A.act X = X := by
  have hv : Valid (L := Holed L) false k [(0, Sum.inr ⟨k, none⟩)] k ∧
      holes (L := L) [(0, Sum.inr ⟨k, none⟩)] = [k] := by
    refine ⟨⟨⟨Nat.le_of_eq (Nat.zero_add k), rfl⟩, ?_⟩, rfl⟩
    show k - k + k = k
    omega
  refine ⟨ofWord _ hv, ?_⟩
  rintro ⟨x⟩
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show fill x.1 [(0, Sum.inr ⟨k, none⟩)] = x.1
  have e : x.1.map (Slice.shift 0) = x.1 := by
    rw [List.map_congr_left (g := id) fun g _ => ?_, List.map_id]
    rcases g with ⟨i, t⟩
    show (0 + i, t) = (i, t)
    rw [Nat.zero_add]
  simp [fill, Slice.fill, e]

/-- Closing the last string around the right is the action of an annular tangle: the hole
between a cap and a cup on its right. -/
theorem exists_act_eq_closeRight (k : ℕ) :
    ∃ A : AnnularTangle L (k + 1) k, ∀ X, A.act X = TangleB.closeRight X := by
  have hv : Valid (L := Holed L) false k
      [Slice.cap k, (0, Sum.inr ⟨k + 1, none⟩), Slice.cup k] k ∧
      holes (L := L) [Slice.cap k, (0, Sum.inr ⟨k + 1, none⟩), Slice.cup k] = [k + 1] := by
    refine ⟨⟨Nat.le_refl k, ⟨?_, rfl⟩, ?_, ?_⟩, rfl⟩
    · show 0 + (k + 1) ≤ k - 0 + 2
      omega
    · show k + 2 ≤ k - 0 + 2 - (k + 1) + (k + 1)
      omega
    · show k - 0 + 2 - (k + 1) + (k + 1) - 2 + 0 = k
      omega
  refine ⟨ofWord _ hv, ?_⟩
  rintro ⟨x⟩
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show fill x.1 [Slice.cap k, (0, Sum.inr ⟨k + 1, none⟩), Slice.cup k] =
    Slice.cap k :: (x.1 ++ [Slice.cup k])
  have e : x.1.map (Slice.shift 0) = x.1 := by
    rw [List.map_congr_left (g := id) fun g _ => ?_, List.map_id]
    rcases g with ⟨i, t⟩
    show (0 + i, t) = (i, t)
    rw [Nat.zero_add]
  simp [fill, Slice.fill, Slice.cap, Slice.cup, e]

end AnnularTangle

/-- A list of slices with one hole is a list without holes, the hole, and a list without
holes. -/
theorem exists_eq_unholed_hole_unholed {w : List (Slice (Holed L))} {j : ℕ} (h : holes w = [j]) :
    ∃ (u v : List (Slice L)) (p : ℕ),
      w = u.map Slice.unholed ++ (p, Sum.inr ⟨j, none⟩) :: v.map Slice.unholed := by
  have key : ∀ w : List (Slice (Holed L)), holes w = [] → ∃ v : List (Slice L),
      w = v.map Slice.unholed := by
    intro w
    induction w with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons g w ih =>
      intro hw
      rw [holes_cons] at hw
      obtain ⟨hg, hw⟩ := List.append_eq_nil_iff.1 hw
      obtain ⟨v, rfl⟩ := ih hw
      rcases g with ⟨i, c | ⟨k, _ | x⟩⟩
      · exact ⟨(i, Sum.inl c) :: v, rfl⟩
      · cases hg
      · exact ⟨(i, Sum.inr ⟨k, x⟩) :: v, rfl⟩
  induction w with
  | nil => cases h
  | cons g w ih =>
    rw [holes_cons] at h
    rcases g with ⟨i, c | ⟨k, _ | x⟩⟩
    · obtain ⟨u, v, p, rfl⟩ := ih h
      exact ⟨(i, Sum.inl c) :: u, v, p, rfl⟩
    · obtain ⟨hk, hw⟩ := List.cons.inj h
      obtain ⟨v, rfl⟩ := key w hw
      cases hk
      exact ⟨[], v, i, rfl⟩
    · obtain ⟨u, v, p, rfl⟩ := ih h
      exact ⟨(i, Sum.inr ⟨k, x⟩) :: u, v, p, rfl⟩

/-- Moving a slice to the right does not change its hole. -/
theorem Slice.hole_shift (p : ℕ) (g : Slice (Holed L)) : (g.shift p).hole = g.hole := by
  rcases g with ⟨i, c | ⟨k, _ | x⟩⟩ <;> rfl

/-- Moving a list of slices to the right does not change its holes. -/
theorem holes_map_shift (p : ℕ) (w : List (Slice (Holed L))) :
    holes (w.map (Slice.shift p)) = holes w := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [List.map_cons, holes_cons, holes_cons, Slice.hole_shift, ih]

/-- Moving a slice `i` strings and then `p` strings to the right moves it `p + i` strings. -/
theorem Slice.shift_shift (p i : ℕ) (g : Slice L) : (g.shift i).shift p = g.shift (p + i) := by
  rcases g with ⟨n, t⟩
  show (p + (i + n), t) = (p + i + n, t)
  rw [Nat.add_assoc]

/-- Filling the hole commutes with moving a slice to the right. -/
theorem Slice.fill_shift (t : List (Slice L)) (p : ℕ) (g : Slice (Holed L)) :
    (g.shift p).fill t = (g.fill t).map (Slice.shift p) := by
  rcases g with ⟨i, c | ⟨k, _ | x⟩⟩
  · rfl
  · show t.map (Slice.shift (p + i)) = (t.map (Slice.shift i)).map (Slice.shift p)
    rw [List.map_map]
    exact List.map_congr_left fun g _ => (Slice.shift_shift p i g).symm
  · rfl

/-- Filling the holes commutes with moving a list of slices to the right. -/
theorem fill_map_shift (t : List (Slice L)) (p : ℕ) (w : List (Slice (Holed L))) :
    fill t (w.map (Slice.shift p)) = (fill t w).map (Slice.shift p) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, fill_cons, fill_cons, List.map_append, Slice.fill_shift, ih]

namespace AnnularTangle

variable {i j k : ℕ}

/-- Annular tangles compose: an annular tangle put into the hole of an annular tangle is an
annular tangle. -/
theorem exists_comp (A : AnnularTangle L j k) (B : AnnularTangle L i j) :
    ∃ C : AnnularTangle L i k, ∀ X, C.act X = A.act (B.act X) := by
  obtain ⟨w, hw, hj⟩ := A
  obtain ⟨b, hb, hi⟩ := B
  obtain ⟨u, v, p, rfl⟩ := exists_eq_unholed_hole_unholed hj
  obtain ⟨c, hu, hv⟩ := hw.of_append
  obtain ⟨⟨hp, hs⟩, hv⟩ := hv
  have hp' : p + j ≤ c := hp
  have hs' : shade false p = false := hs
  have hv' : Valid false (c - j + j) (v.map Slice.unholed) k := hv
  have e : c - j + j = c := by omega
  rw [e] at hv'
  have hb' : Valid false c (b.map (Slice.shift p)) c := by
    have hb0 : Valid (shade false p) j b j := by rw [hs']; exact hb
    have := hb0.shift (c - (p + j))
    have e' : p + j + (c - (p + j)) = c := by omega
    rwa [e'] at this
  refine ⟨ofWord (u.map Slice.unholed ++ (b.map (Slice.shift p) ++ v.map Slice.unholed))
    ⟨hu.append (hb'.append hv'), ?_⟩, ?_⟩
  · rw [holes_append, holes_append, holes_map_unholed, holes_map_unholed, holes_map_shift, hi]
    rfl
  · rintro ⟨x, hx⟩
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    show fill x (u.map Slice.unholed ++ (b.map (Slice.shift p) ++ v.map Slice.unholed)) =
      fill (fill x b) (u.map Slice.unholed ++ (p, Sum.inr ⟨j, none⟩) :: v.map Slice.unholed)
    rw [fill_append, fill_append, fill_append, fill_cons, fill_map_unholed, fill_map_unholed,
      fill_map_unholed, fill_map_unholed, fill_map_shift]
    rfl

end AnnularTangle

end PlanarAlgebraB
