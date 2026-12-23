/-
Structure of annular Temperley-Lieb diagrams: short returning curves and diagrams of radial curves.
-/
import Canon.PlanarAlgebra.AnnularTL.Diagram
import Mathlib.Tactic.Linarith

/-!
# Structure of annular diagrams

## Main results

* `AnnularTL.Diagram.exists_arc_eq_shift_one`: a diagram with a curve returning to the inner
  circle has one joining two neighbouring inner points.
* `AnnularTL.Diagram.exists_eq_rotation`: a diagram from `n ≥ 1` to `n` points all of whose
  curves join the two circles is a rotation.
* `AnnularTL.Diagram.eq_concentric`: a diagram without boundary points consists of concentric
  curves.
-/

namespace AnnularTL

namespace Point

variable {n : ℕ}

/-- Lifted points are ordered lexicographically by period and number. -/
theorem pos_lt_pos_iff {x y : Point n} :
    pos x < pos y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val < y.2.val) := by
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  have hi : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < n := by exact_mod_cast j.isLt
  simp only [pos]
  rcases lt_trichotomy a b with h | rfl | h
  · refine iff_of_true ?_ (Or.inl h)
    nlinarith
  · simp
  · refine iff_of_false (fun hlt => ?_) (by rintro (h' | ⟨h', -⟩) <;> omega)
    nlinarith

/-- Moving along the line by a whole number of periods is a deck translation. -/
theorem shift_mul_eq_translate (c : ℤ) (x : Point n) : x.shift (c * n) = x.translate c :=
  pos_injective (by rw [pos_shift, pos_translate])

end Point

namespace Diagram

variable {n p : ℕ}

/-- A curve that returns to the inner circle encloses a curve between two neighbouring inner
points. -/
theorem exists_arc_eq_shift_one (D : Diagram n p) {x y : Point n}
    (h : D.arc (Sum.inl x) = Sum.inl y) :
    ∃ u : Point n, D.arc (Sum.inl u) = Sum.inl (u.shift 1) := by
  suffices ∀ d : ℕ, ∀ x y : Point n, D.arc (Sum.inl x) = Sum.inl y → y.pos = x.pos + d →
      ∃ u : Point n, D.arc (Sum.inl u) = Sum.inl (u.shift 1) by
    rcases le_total x.pos y.pos with hle | hle
    · exact this (y.pos - x.pos).toNat x y h (by omega)
    · exact this (x.pos - y.pos).toNat y x (by rw [← h, D.arc_arc]) (by omega)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x y h hd
    rcases Nat.lt_trichotomy d 1 with h0 | rfl | h2
    · obtain rfl : d = 0 := by omega
      exact (D.arc_ne _ (h.trans (congrArg Sum.inl (Point.pos_injective (by omega))))).elim
    · exact ⟨x, h.trans (congrArg Sum.inl (Point.pos_injective (by rw [Point.pos_shift]; omega)))⟩
    have hz : (x.shift 1).pos = x.pos + 1 := Point.pos_shift 1 x
    have hx' : D.arc (Sum.inl y) = Sum.inl x := by rw [← h, D.arc_arc]
    rcases hw : D.arc (Sum.inl (x.shift 1)) with w | w
    · have hw' : D.arc (Sum.inl w) = Sum.inl (x.shift 1) := by rw [← hw, D.arc_arc]
      have hle : w.pos ≤ y.pos := by
        by_contra hlt
        refine D.noncrossing (Sum.inl x) (Sum.inl (x.shift 1)) ?_ ?_ ?_
        · show x.pos < (x.shift 1).pos
          omega
        · rw [h]
          show (x.shift 1).pos < y.pos
          omega
        · rw [h, hw]
          show y.pos < w.pos
          omega
      have hge : x.pos ≤ w.pos := by
        by_contra hlt
        refine D.noncrossing (Sum.inl w) (Sum.inl x) ?_ ?_ ?_
        · show w.pos < x.pos
          omega
        · rw [hw']
          show x.pos < (x.shift 1).pos
          omega
        · rw [h, hw']
          show (x.shift 1).pos < y.pos
          omega
      have hne : w.pos ≠ (x.shift 1).pos := fun e =>
        D.arc_ne _ (hw.trans (congrArg Sum.inl (Point.pos_injective e)))
      have hnx : w.pos ≠ x.pos := fun e => by
        rw [Point.pos_injective e, h] at hw'
        exact absurd (congrArg Point.pos (Sum.inl.inj hw')) (by omega)
      exact ih (w.pos - (x.shift 1).pos).toNat (by omega) (x.shift 1) w hw (by omega)
    · exact (D.noncrossing (Sum.inl x) (Sum.inl (x.shift 1))
        (by show x.pos < (x.shift 1).pos; omega)
        (by rw [h]; show (x.shift 1).pos < y.pos; omega)
        (by rw [h, hw]; exact trivial)).elim

/-- All `n` curves at the inner points join the two circles if and only if the curve at each
lift does. -/
theorem throughCount_eq_iff (D : Diagram n p) :
    D.throughCount = n ↔ ∀ x, (D.arc (Sum.inl x)).isRight := by
  rw [throughCount]
  conv_lhs => rhs; rw [← Fintype.card_fin n]
  rw [← Finset.card_univ (α := Fin n), Finset.card_filter_eq_iff]
  constructor
  · rintro h ⟨a, i⟩
    have := D.arc_translate a (Sum.inl (0, i))
    rw [show Boundary.translate a (Sum.inl (0, i) : Boundary n p) = Sum.inl (a, i) by
      simp [Boundary.translate, Point.translate]] at this
    rw [this]
    obtain ⟨t, ht⟩ := Sum.isRight_iff.1 (h i (Finset.mem_univ i))
    rw [ht]
    rfl
  · exact fun h i _ => h (0, i)

/-- A diagram with fewer curves joining the two circles than inner points has a curve between two
neighbouring inner points. -/
theorem exists_arc_eq_shift_one_of_throughCount_ne (D : Diagram n p) (h : D.throughCount ≠ n) :
    ∃ u : Point n, D.arc (Sum.inl u) = Sum.inl (u.shift 1) := by
  rw [Ne, throughCount_eq_iff, not_forall] at h
  obtain ⟨x, hx⟩ := h
  rcases hy : D.arc (Sum.inl x) with y | y
  · exact D.exists_arc_eq_shift_one hy
  · simp [hy] at hx

/-- The rotation carries the inner point numbered `j` to the outer point numbered `j + c`. -/
theorem rotation_arc_inl (c : ℤ) (x : Point n) :
    (rotation n c).arc (Sum.inl x) = Sum.inr (x.shift c) :=
  rfl

/-- The rotation carries the outer point numbered `j` to the inner point numbered `j - c`. -/
theorem rotation_arc_inr (c : ℤ) (x : Point n) :
    (rotation n c).arc (Sum.inr x) = Sum.inl (x.shift (-c)) :=
  rfl

/-- A diagram between circles with the same positive number of points, all of whose curves join
the two circles, is a rotation. -/
theorem exists_eq_rotation (D : Diagram n n) (hn : 0 < n) (h : D.throughCount = n) :
    ∃ c : ℤ, D = rotation n c := by
  rw [throughCount_eq_iff] at h
  choose f hf using fun x => Sum.isRight_iff.1 (h x)
  have hmono : ∀ x y : Point n, x.pos < y.pos → (f x).pos < (f y).pos := by
    intro x y hxy
    rcases lt_trichotomy (f x).pos (f y).pos with h' | h' | h'
    · exact h'
    · have : D.arc (Sum.inl x) = D.arc (Sum.inl y) := by rw [hf, hf, Point.pos_injective h']
      have := congrArg D.arc this
      rw [D.arc_arc, D.arc_arc] at this
      rw [Sum.inl.inj this] at hxy
      omega
    · exact (D.noncrossing (Sum.inl x) (Sum.inl y) hxy (by rw [hf]; exact trivial)
        (by rw [hf, hf]; exact h')).elim
  have htr : ∀ x, f (x.translate 1) = (f x).translate 1 := by
    intro x
    have := D.arc_translate 1 (Sum.inl x)
    rw [show Boundary.translate 1 (Sum.inl x : Boundary n n) = Sum.inl (x.translate 1) from rfl, hf,
      hf] at this
    exact Sum.inr.inj this
  have hle : ∀ (x : Point n) (d : ℕ), (f x).pos + d ≤ (f (x.shift d)).pos := by
    intro x d
    induction d with
    | zero => simp [Point.shift_zero]
    | succ d ih =>
      have := hmono (x.shift d) (x.shift (d + 1 : ℕ)) (by rw [Point.pos_shift, Point.pos_shift]; omega)
      omega
  have hone : ∀ x, (f (x.shift 1)).pos = (f x).pos + 1 := by
    intro x
    have h₁ := hle x 1
    have h₂ := hle (x.shift 1) (n - 1)
    rw [Point.shift_shift, show (1 : ℤ) + (n - 1 : ℕ) = 1 * n by omega,
      Point.shift_mul_eq_translate, htr, Point.pos_translate] at h₂
    simp only [Nat.cast_one] at h₁
    omega
  have hall : ∀ (x : Point n) (m : ℤ), (f (x.shift m)).pos = (f x).pos + m := by
    intro x m
    induction m using Int.induction_on with
    | zero => simp [Point.shift_zero]
    | succ m ih => rw [← Point.shift_shift, hone, ih]; ring
    | pred m ih =>
      have := hone (x.shift (-(m : ℤ) - 1))
      rw [Point.shift_shift, sub_add_cancel, ih] at this
      omega
  let o : Point n := (0, ⟨0, hn⟩)
  have ho : o.pos = 0 := by simp [o, Point.pos]
  refine ⟨(f o).pos, ?_⟩
  have hinl : ∀ x, D.arc (Sum.inl x) = Sum.inr (x.shift (f o).pos) := by
    intro x
    rw [hf]
    refine congrArg Sum.inr (Point.pos_injective ?_)
    have := hall o x.pos
    rw [show o.shift x.pos = x from Point.pos_injective (by rw [Point.pos_shift, ho, zero_add])]
      at this
    rw [Point.pos_shift]
    omega
  ext x
  · rcases x with x | x
    · rw [hinl, rotation_arc_inl]
    · rw [rotation_arc_inr]
      have := hinl (x.shift (-(f o).pos))
      rw [Point.shift_shift, neg_add_cancel, Point.shift_zero] at this
      rw [← this, D.arc_arc]
  · exact (D.loops_eq_zero o (h o)).trans rfl

/-- A diagram without boundary points consists of concentric curves. -/
theorem eq_concentric (D : Diagram 0 0) : D = concentric D.loops := by
  ext x
  · rcases x with x | x <;> exact x.2.elim0
  · rfl

end Diagram

end AnnularTL
