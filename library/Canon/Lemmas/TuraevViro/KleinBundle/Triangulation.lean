/-
The orientable interval bundle over the Klein bottle, triangulated by four tetrahedra.
-/
import Canon.Lemmas.TuraevViro.EdgeClasses
import Canon.Lemmas.TuraevViro.KleinBundle.Space

/-!
# Four tetrahedra in the interval bundle over the Klein bottle

The bundle is the product of the square with the interval, the bottom of the square being glued to
the top by a translation and its left side to the right one by a point reflection that exchanges
the ends of the interval.  The square has a diagonal, and the two triangles are the bases of four
tetrahedra, one for each triangle and each direction of the interval, whose vertex `3` opposite to
the base is ideal: the truncated tetrahedra are the four prisms over the triangles.

## Main definitions

* `TuraevViro.KleinBundle.triangulation`: the triangulation.
-/

noncomputable section

open Set
open scoped Real

namespace TuraevViro.KleinBundle

/-- The sides of the faces.  The tetrahedron `(c, e)` lies over the triangle below (`c = false`)
or above the diagonal, in the direction `e`. -/
@[reducible] def side : (Fin 4 × Bool) × Bool ≃ (Bool × Bool) × Fin 4 where
  toFun p := match p with
    | ((0, c), e) => ((c, e), 3)
    | ((1, e), c) => ((c, e), 1)
    | ((2, e), false) => ((false, e), 2)
    | ((2, e), true) => ((true, e), 0)
    | ((3, e), false) => ((false, e), 0)
    | ((3, e), true) => ((true, !e), 2)
  invFun q := match q with
    | ((c, e), 3) => ((0, c), e)
    | ((c, e), 1) => ((1, e), c)
    | ((false, e), 2) => ((2, e), false)
    | ((true, e), 0) => ((2, e), true)
    | ((false, e), 0) => ((3, e), false)
    | ((true, e), 2) => ((3, !e), true)
  left_inv := by decide
  right_inv := by decide

/-- The gluing maps of the faces: over the base and the diagonal the identity, over the bottom
and the right side of the square the maps to the top and to the left side. -/
@[reducible] def perm (f : Fin 4 × Bool) : Equiv.Perm (Fin 4) :=
  ![1, 1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2] f.1

/-- The vertex opposite to the base is ideal. -/
@[reducible] def ideal (_ : Bool × Bool) (a : Fin 4) : Prop := a = 3

/-- The space glued from the four tetrahedra. -/
abbrev Glued : Type := GluedSpace side perm ideal

/-- The points of a tetrahedron. -/
abbrev Point : Type := truncatedTetrahedron fun a => a = 3

/-- The class of a point of a tetrahedron. -/
def cls (t : Bool × Bool) (X : Point) : Glued := Quot.mk _ ⟨t, X⟩

/-- The greater coordinate of the projection to the square. -/
def upper (X : Fin 4 → ℝ) : ℝ := 1 - X 0 / (1 - X 3)

/-- The lesser coordinate of the projection to the square. -/
def lower (X : Fin 4 → ℝ) : ℝ := X 2 / (1 - X 3)

/-- The coordinates of a point in the square and the interval. -/
def coords (t : Bool × Bool) (X : Fin 4 → ℝ) : ℝ × ℝ × ℝ :=
  (if t.1 then lower X else upper X, if t.1 then upper X else lower X, if t.2 then -X 3 else X 3)

/-- The point of the bundle with given coordinates. -/
def ofCoords (p : ℝ × ℝ × ℝ) : Space :=
  mk ((Circle.exp (2 * π * p.2.1), Circle.exp (π * p.1)),
    projIcc 0 1 zero_le_one (1 / 2 + 3 / 4 * p.2.2))

/-- The bottom of the square is glued to the top. -/
theorem ofCoords_top (x h : ℝ) : ofCoords (x, 1, h) = ofCoords (x, 0, h) := by
  simp [ofCoords, Circle.exp_two_pi]

/-- Turning the interval changes the sign of the height. -/
theorem projIcc_neg (h : ℝ) : projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + 3 / 4 * -h) =
    unitInterval.symm (projIcc 0 1 zero_le_one (1 / 2 + 3 / 4 * h)) := by
  refine Subtype.ext ?_
  rw [unitInterval.coe_symm_eq, coe_projIcc, coe_projIcc]
  rcases le_total (1 / 2 + 3 / 4 * h) 0 with h1 | h1 <;>
    rcases le_total (1 / 2 + 3 / 4 * h) 1 with h2 | h2
  · rw [min_eq_right h2, max_eq_left h1, min_eq_left (by linarith), max_eq_right zero_le_one]
    ring
  · linarith
  · rw [min_eq_right h2, max_eq_right h1, min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_left h2, max_eq_right zero_le_one, min_eq_right (by linarith),
      max_eq_left (by linarith)]
    ring

/-- Half a turn of the circle changes the sign. -/
theorem exp_add_pi (a : ℝ) : Circle.exp (a + π) = -Circle.exp a := by
  rw [Circle.exp_add, ← mul_neg_one]
  exact congrArg _ (Circle.ext (by simp))

/-- The right side of the square is glued to the left one, by a point reflection. -/
theorem ofCoords_left (y h : ℝ) : ofCoords (0, 1 - y, -h) = ofCoords (1, y, h) := by
  refine (mk_eq_mk_iff.2 (Or.inr (Prod.ext (Prod.ext ?_ ?_) (projIcc_neg h)))).symm
  · show Circle.exp (2 * π * (1 - y)) = (Circle.exp (2 * π * y))⁻¹
    rw [← Circle.exp_neg, Circle.exp_eq_exp]
    exact ⟨1, by push_cast; ring⟩
  · show Circle.exp (π * 0) = -Circle.exp (π * 1)
    rw [← exp_add_pi, Circle.exp_eq_exp]
    exact ⟨-1, by push_cast; ring⟩

section Point

variable (X : Point)

/-- The ideal vertex is cut off. -/
theorem one_sub_pos : 0 < 1 - X.1 3 := by
  have := X.2.2 3 rfl
  linarith

/-- The barycentric coordinates have sum `1`. -/
theorem sum_eq : X.1 0 + X.1 1 + X.1 2 + X.1 3 = 1 := by
  have := X.2.1.2
  rwa [Fin.sum_univ_four] at this

/-- The first barycentric coordinate. -/
theorem apply_zero_eq : X.1 0 = (1 - X.1 3) * (1 - upper X.1) := by
  have := (one_sub_pos X).ne'
  rw [upper]
  field_simp
  ring

/-- The third barycentric coordinate. -/
theorem apply_two_eq : X.1 2 = (1 - X.1 3) * lower X.1 := by
  have := (one_sub_pos X).ne'
  rw [lower]
  field_simp

/-- The second barycentric coordinate. -/
theorem apply_one_eq : X.1 1 = (1 - X.1 3) * (upper X.1 - lower X.1) := by
  linarith [apply_zero_eq X, apply_two_eq X, sum_eq X]

/-- The projection to the square lies in the triangle. -/
theorem mem_triangle : 0 ≤ lower X.1 ∧ lower X.1 ≤ upper X.1 ∧ upper X.1 ≤ 1 := by
  have h := one_sub_pos X
  have h0 := X.2.1.1 0
  have h1 := X.2.1.1 1
  have h2 := X.2.1.1 2
  rw [apply_zero_eq, mul_nonneg_iff_of_pos_left h] at h0
  rw [apply_one_eq, mul_nonneg_iff_of_pos_left h] at h1
  rw [apply_two_eq, mul_nonneg_iff_of_pos_left h] at h2
  exact ⟨h2, by linarith, by linarith⟩

variable {X}

/-- The coordinates determine a point of a tetrahedron. -/
theorem point_ext {Y : Point} (h0 : upper X.1 = upper Y.1) (h2 : lower X.1 = lower Y.1)
    (h3 : X.1 3 = Y.1 3) : X = Y := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact (apply_zero_eq X).trans ((by rw [h0, h3] : _ = _).trans (apply_zero_eq Y).symm)
  · exact (apply_one_eq X).trans ((by rw [h0, h2, h3] : _ = _).trans (apply_one_eq Y).symm)
  · exact (apply_two_eq X).trans ((by rw [h2, h3] : _ = _).trans (apply_two_eq Y).symm)
  · exact h3

end Point

/-- The point of a tetrahedron with given coordinates. -/
def point (u v s : ℝ) (h : (0 ≤ v ∧ v ≤ u ∧ u ≤ 1) ∧ 0 ≤ s ∧ s ≤ 2 / 3) : Point :=
  ⟨![(1 - s) * (1 - u), (1 - s) * (u - v), (1 - s) * v, s], by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
    refine ⟨⟨fun i => ?_, ?_⟩, fun a ha => ?_⟩
    · fin_cases i
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) h1
      · exact h4
    · rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val]
      ring
    · obtain rfl : a = 3 := ha
      exact h5⟩

section Coordinates

variable {u v s : ℝ} (h : (0 ≤ v ∧ v ≤ u ∧ u ≤ 1) ∧ 0 ≤ s ∧ s ≤ 2 / 3)

/-- Its greater coordinate. -/
theorem upper_point : upper (point u v s h).1 = u := by
  have : 1 - s ≠ 0 := by linarith [h.2.2]
  show 1 - (1 - s) * (1 - u) / (1 - s) = u
  field_simp
  ring

/-- Its lesser coordinate. -/
theorem lower_point : lower (point u v s h).1 = v := by
  have : 1 - s ≠ 0 := by linarith [h.2.2]
  show (1 - s) * v / (1 - s) = v
  field_simp

end Coordinates

/-- Two glued points have the same class. -/
theorem cls_side {f : Fin 4 × Bool} {X Y : Point} (h0 : X.1 (side (f, false)).2 = 0)
    (h : ∀ i, Y.1 (perm f i) = X.1 i) : cls (side (f, false)).1 X = cls (side (f, true)).1 Y :=
  Quot.sound ⟨f, rfl, h0, rfl, funext fun i => by
    rw [Function.comp_apply, ← h, Equiv.apply_symm_apply]⟩

/-- The base belongs to the tetrahedra in both directions. -/
theorem cls_base {X : Point} (h : X.1 3 = 0) (c e e' : Bool) : cls (c, e) X = cls (c, e') X := by
  have key : cls (c, false) X = cls (c, true) X := cls_side (f := (0, c)) h fun _ => rfl
  cases e <;> cases e' <;> first | rfl | exact key | exact key.symm

/-- The side over the diagonal belongs to the tetrahedra over both triangles. -/
theorem cls_diagonal {X : Point} (h : X.1 1 = 0) (c c' e : Bool) :
    cls (c, e) X = cls (c', e) X := by
  have key : cls (false, e) X = cls (true, e) X := cls_side (f := (1, e)) h fun _ => rfl
  cases c <;> cases c' <;> first | rfl | exact key | exact key.symm

/-- The class lies over the point of the square and the interval. -/
def Over (g : Glued) (p : ℝ × ℝ × ℝ) : Prop := ∃ t X, cls t X = g ∧ coords t X.1 = p

/-- One class lies over a point. -/
theorem Over.eq {g g' : Glued} {p : ℝ × ℝ × ℝ} (h : Over g p) (h' : Over g' p) : g = g' := by
  obtain ⟨⟨c, e⟩, X, rfl, rfl⟩ := h
  obtain ⟨⟨c', e'⟩, Y, rfl, h⟩ := h'
  simp only [coords, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hX := mem_triangle X
  have hY := mem_triangle Y
  have X3 := X.2.1.1 3
  have Y3 := Y.2.1.1 3
  have e3 : X.1 3 = Y.1 3 ∧ (e = e' ∨ X.1 3 = 0) := by
    cases e <;> cases e' <;> simp at h3 ⊢ <;> first | linarith | constructor <;> linarith
  have e1 : upper X.1 = upper Y.1 ∧ lower X.1 = lower Y.1 ∧ (c = c' ∨ X.1 1 = 0) := by
    rw [apply_one_eq]
    cases c <;> cases c' <;> simp at h1 h2 ⊢ <;>
      first
      | exact ⟨by linarith, by linarith⟩
      | exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  obtain rfl := point_ext e1.1 e1.2.1 e3.1
  trans cls (c', e) X
  · rcases e1.2.2 with rfl | h
    · rfl
    · exact cls_diagonal h _ _ _
  · rcases e3.2 with rfl | h
    · rfl
    · exact cls_base h _ _ _

/-- The points of the square and the interval over which classes lie. -/
def IsBox (p : ℝ × ℝ × ℝ) : Prop := (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2.1 ∧ p.2.1 ≤ 1) ∧ |p.2.2| ≤ 2 / 3

/-- A class lies over a point of the square and the interval. -/
theorem Over.isBox {g : Glued} {p : ℝ × ℝ × ℝ} (h : Over g p) : IsBox p := by
  obtain ⟨⟨c, e⟩, X, rfl, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := mem_triangle X
  have h4 := X.2.1.1 3
  have h5 := X.2.2 3 rfl
  refine ⟨?_, ?_, ?_⟩
  · cases c <;> simp [coords] <;> constructor <;> linarith
  · cases c <;> simp [coords] <;> constructor <;> linarith
  · rw [abs_le]
    cases e <;> simp [coords] <;> constructor <;> linarith

/-- The class over a point of the triangle below the diagonal. -/
theorem over_point {x y h : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) (hh : |h| ≤ 2 / 3)
    (c : Bool) :
    Over (cls (c, decide (h < 0)) (point x y |h| ⟨⟨hy, hyx, hx⟩, abs_nonneg h, hh⟩))
      (if c then y else x, if c then x else y, h) := by
  refine ⟨_, _, rfl, ?_⟩
  rw [coords, upper_point, lower_point]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show (if decide (h < 0) = true then -|h| else |h|) = h
  rcases lt_or_ge h 0 with h0 | h0
  · rw [if_pos (decide_eq_true h0), abs_of_neg h0, neg_neg]
  · rw [if_neg (by simpa using h0), abs_of_nonneg h0]

/-- There is a class over every point of the square and the interval. -/
theorem exists_over {p : ℝ × ℝ × ℝ} (h : IsBox p) : ∃ g, Over g p := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  rcases le_total y x with h | h
  · exact ⟨_, by simpa using over_point h3 h h2 h5 false⟩
  · exact ⟨_, by simpa using over_point h1 h h4 h5 true⟩

/-- The bottom of the square is glued to the top. -/
theorem Over.top {g : Glued} {x h : ℝ} (H : Over g (x, 0, h)) : Over g (x, 1, h) := by
  obtain ⟨⟨h1, h2⟩, -, h5⟩ := H.isBox
  have e := over_point le_rfl h1 h2 h5 false
  have e' := over_point h1 h2 le_rfl h5 true
  have key := cls_side (f := (2, decide (h < 0)))
    (X := point x 0 |h| ⟨⟨le_rfl, h1, h2⟩, abs_nonneg h, h5⟩)
    (Y := point 1 x |h| ⟨⟨h1, h2, le_rfl⟩, abs_nonneg h, h5⟩) (mul_zero _) fun i => by
      fin_cases i
      · show (1 - |h|) * (1 - x) = (1 - |h|) * (1 - x)
        rfl
      · show (1 - |h|) * x = (1 - |h|) * (x - 0)
        ring
      · show (1 - |h|) * (1 - 1) = (1 - |h|) * 0
        ring
      · rfl
  simp only [Bool.false_eq_true, if_false, if_true] at e e'
  rw [H.eq e]
  exact key ▸ e'

/-- The right side of the square is glued to the left one. -/
theorem Over.left {g : Glued} {y h : ℝ} (H : Over g (1, y, h)) : Over g (0, 1 - y, -h) := by
  obtain ⟨-, ⟨h1, h2⟩, h5⟩ := H.isBox
  have e := over_point h1 h2 le_rfl h5 false
  have hY : (0 : ℝ) ≤ 0 ∧ 0 ≤ 1 - y ∧ 1 - y ≤ 1 := ⟨le_rfl, sub_nonneg.2 h2, sub_le_self 1 h1⟩
  have key := cls_side (f := (3, decide (h < 0)))
    (X := point 1 y |h| ⟨⟨h1, h2, le_rfl⟩, abs_nonneg h, h5⟩)
    (Y := point (1 - y) 0 |h| ⟨hY, abs_nonneg h, h5⟩)
    (show (1 - |h|) * (1 - 1) = 0 by ring) fun i => by
      fin_cases i
      · show (1 - |h|) * 0 = (1 - |h|) * (1 - 1)
        ring
      · show (1 - |h|) * (1 - y - 0) = (1 - |h|) * (1 - y)
        ring
      · show (1 - |h|) * (1 - (1 - y)) = (1 - |h|) * y
        ring
      · rfl
  simp only [Bool.false_eq_true, if_false] at e
  refine ⟨_, _, key.symm.trans (H.eq e).symm, ?_⟩
  rw [coords, upper_point, lower_point]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show (if (!decide (h < 0)) = true then -|h| else |h|) = -h
  rcases lt_or_ge h 0 with h0 | h0
  · rw [if_neg (by simpa using h0), abs_of_neg h0]
  · rw [if_pos (by simpa using h0), abs_of_nonneg h0]

/-- The class over a point of the top lies over the bottom. -/
theorem Over.bottom {g : Glued} {x h : ℝ} (H : Over g (x, 1, h)) : Over g (x, 0, h) := by
  obtain ⟨h1, -, h5⟩ := H.isBox
  obtain ⟨g', hg'⟩ := exists_over (p := (x, 0, h)) ⟨h1, ⟨le_rfl, zero_le_one⟩, h5⟩
  rwa [H.eq hg'.top]

/-- The class over a point of the left side lies over the right one. -/
theorem Over.right {g : Glued} {y h : ℝ} (H : Over g (0, y, h)) : Over g (1, 1 - y, -h) := by
  obtain ⟨-, ⟨h1, h2⟩, h5⟩ := H.isBox
  obtain ⟨g', hg'⟩ := exists_over (p := (1, 1 - y, -h)) ⟨⟨zero_le_one, le_rfl⟩,
    ⟨sub_nonneg.2 h2, sub_le_self 1 h1⟩, (abs_neg h).trans_le h5⟩
  have h := hg'.left
  rw [sub_sub_cancel, neg_neg] at h
  rwa [H.eq h]

/-- Glued points go to one point of the bundle. -/
theorem ofCoords_side (f : Fin 4 × Bool) {X Y : Point} (h0 : X.1 (side (f, false)).2 = 0)
    (h : ∀ i, Y.1 (perm f i) = X.1 i) :
    ofCoords (coords (side (f, false)).1 X.1) = ofCoords (coords (side (f, true)).1 Y.1) := by
  have hX := one_sub_pos X
  have hs := sum_eq X
  obtain ⟨k, e⟩ := f
  fin_cases k
  · obtain rfl : X = Y := Subtype.ext (funext fun i => (h i).symm)
    change X.1 3 = 0 at h0
    simp [coords, h0]
  · obtain rfl : X = Y := Subtype.ext (funext fun i => (h i).symm)
    change X.1 1 = 0 at h0
    rw [apply_one_eq, mul_eq_zero] at h0
    have h1 := sub_eq_zero.1 (h0.resolve_left hX.ne')
    simp [coords, h1]
  · change X.1 2 = 0 at h0
    have y0 : Y.1 1 = X.1 0 := h 0
    have y1 : Y.1 2 = X.1 1 := h 1
    have y2 : Y.1 0 = X.1 2 := h 2
    have y3 : Y.1 3 = X.1 3 := h 3
    have e0 : lower X.1 = 0 := by simp [lower, h0]
    have e1 : upper Y.1 = 1 := by simp [upper, y2, h0]
    have e2 : lower Y.1 = upper X.1 := by
      rw [lower, upper, y1, y3]
      field_simp
      linarith
    show ofCoords (upper X.1, lower X.1, if e then -X.1 3 else X.1 3) =
      ofCoords (lower Y.1, upper Y.1, if e then -Y.1 3 else Y.1 3)
    rw [e0, e1, e2, y3, ofCoords_top]
  · change X.1 0 = 0 at h0
    have y0 : Y.1 2 = X.1 0 := h 0
    have y1 : Y.1 1 = X.1 1 := h 1
    have y2 : Y.1 0 = X.1 2 := h 2
    have y3 : Y.1 3 = X.1 3 := h 3
    have e0 : upper X.1 = 1 := by simp [upper, h0]
    have e1 : lower Y.1 = 0 := by simp [lower, y0, h0]
    have e2 : upper Y.1 = 1 - lower X.1 := by rw [lower, upper, y2, y3]
    show ofCoords (upper X.1, lower X.1, if e then -X.1 3 else X.1 3) =
      ofCoords (lower Y.1, upper Y.1, if !e then -Y.1 3 else Y.1 3)
    rw [e0, e1, e2, y3, ← ofCoords_left]
    cases e <;> simp

/-- The map of the glued space to the bundle. -/
def toSpace : Glued → Space :=
  Quot.lift (fun p => ofCoords (coords p.1 p.2.1)) fun p q h => by
    obtain ⟨t, X⟩ := p
    obtain ⟨t', Y⟩ := q
    obtain ⟨f, h1, h2, h3, h4⟩ := h
    dsimp only at h1 h2 h3 h4 ⊢
    subst h1 h3
    exact ofCoords_side f h2 fun i => by rw [h4, Function.comp_apply, Equiv.symm_apply_apply]

/-- Where the map sends the class over a point. -/
theorem Over.toSpace_eq {g : Glued} {p : ℝ × ℝ × ℝ} (h : Over g p) : toSpace g = ofCoords p := by
  obtain ⟨t, X, rfl, rfl⟩ := h
  rfl

/-- The map is continuous. -/
theorem continuous_toSpace : Continuous toSpace := by
  refine continuous_quot_lift _ (continuous_sigma fun t => ?_)
  have h3 : ∀ X : Point, 1 - X.1 3 ≠ 0 := fun X => (one_sub_pos X).ne'
  have hi : ∀ i, Continuous fun X : Point => X.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hu : Continuous fun X : Point => upper X.1 :=
    continuous_const.sub ((hi 0).div (continuous_const.sub (hi 3)) h3)
  have hl : Continuous fun X : Point => lower X.1 :=
    (hi 2).div (continuous_const.sub (hi 3)) h3
  have hc : Continuous fun X : Point => coords t X.1 := by
    obtain ⟨c, e⟩ := t
    cases c <;> cases e
    exacts [hu.prodMk (hl.prodMk (hi 3)), hu.prodMk (hl.prodMk (hi 3).neg),
      hl.prodMk (hu.prodMk (hi 3)), hl.prodMk (hu.prodMk (hi 3).neg)]
  have ho : Continuous ofCoords := by
    refine continuous_mk.comp (Continuous.prodMk ?_ (continuous_projIcc.comp ?_)) <;> fun_prop
  exact ho.comp hc

/-- An integer between `-1` and `1` is one of three. -/
theorem int_cases {m : ℤ} {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (h : b = a + m) :
    b = a ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  have h1 : (-2 : ℝ) < m := by linarith
  have h2 : (m : ℝ) < 2 := by linarith
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by
    have : -2 < m := by exact_mod_cast h1
    have : m < 2 := by exact_mod_cast h2
    omega
  · push_cast at h
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · push_cast at h
    exact Or.inl (by linarith)
  · push_cast at h
    exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)

/-- Only the class of the height modulo the integers matters. -/
theorem Over.wrap {g : Glued} {x y y' h : ℝ} (H : Over g (x, y, h)) (hy' : 0 ≤ y' ∧ y' ≤ 1)
    {m : ℤ} (hm : y' = y + m) : Over g (x, y', h) := by
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := int_cases H.isBox.2.1 hy' hm
  exacts [H, H.top, H.bottom]

/-- The height in the interval. -/
theorem projIcc_inj {h h' : ℝ} (hh : |h| ≤ 2 / 3) (hh' : |h'| ≤ 2 / 3)
    (e : projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + 3 / 4 * h) =
      projIcc 0 1 zero_le_one (1 / 2 + 3 / 4 * h')) : h = h' := by
  rw [abs_le] at hh hh'
  have e := congrArg Subtype.val e
  rw [coe_projIcc, coe_projIcc, min_eq_right (by linarith), min_eq_right (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)] at e
  linarith

/-- The map is injective. -/
theorem injective_toSpace : Function.Injective toSpace := by
  intro g g' hg
  obtain ⟨⟨x, y, h⟩, H⟩ : ∃ p, Over g p := by
    obtain ⟨⟨t, X⟩, rfl⟩ := Quot.exists_rep g
    exact ⟨_, t, X, rfl, rfl⟩
  obtain ⟨⟨x', y', h'⟩, H'⟩ : ∃ p, Over g' p := by
    obtain ⟨⟨t, X⟩, rfl⟩ := Quot.exists_rep g'
    exact ⟨_, t, X, rfl, rfl⟩
  rw [H.toSpace_eq, H'.toSpace_eq] at hg
  obtain ⟨hx, hy, hh⟩ := H.isBox
  obtain ⟨hx', hy', hh'⟩ := H'.isBox
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpi := Real.pi_pos
  rcases mk_eq_mk_iff.1 hg with e | e <;> simp only [turn, Prod.mk.injEq] at e <;>
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
  · obtain rfl := projIcc_inj hh' hh e3
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e1
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 e2
    have hm' : y' = y + m := mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (by linarith)
    have hn' : x' = x + 2 * n := mul_left_cancel₀ hpi.ne' (by linarith)
    have h1 : (-1 : ℝ) < n := by linarith [hx.1, hx.2, hx'.1, hx'.2]
    have h2 : (n : ℝ) < 1 := by linarith [hx.1, hx.2, hx'.1, hx'.2]
    obtain rfl : n = 0 := by
      have : -1 < n := by exact_mod_cast h1
      have : n < 1 := by exact_mod_cast h2
      omega
    obtain rfl : x' = x := by simpa using hn'
    exact (H.wrap hy' hm').eq H'
  · obtain rfl := projIcc_inj hh' ((abs_neg h).trans_le hh) (e3.trans (projIcc_neg h).symm)
    rw [← Circle.exp_neg, Circle.exp_eq_exp] at e1
    rw [← exp_add_pi, Circle.exp_eq_exp] at e2
    obtain ⟨m, hm⟩ := e1
    obtain ⟨n, hn⟩ := e2
    have hm' : y' = 1 - y + (m - 1 : ℤ) := mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (by
      push_cast
      linarith)
    have hn' : x' = x + (2 * n + 1 : ℤ) := mul_left_cancel₀ hpi.ne' (by
      push_cast
      linarith)
    obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := int_cases hx hx' hn'
    · have : ((2 * n + 1 : ℤ) : ℝ) = 0 := by linarith
      have : 2 * n + 1 = 0 := by exact_mod_cast this
      omega
    · exact (H.right.wrap hy' hm').eq H'
    · exact (H.left.wrap hy' hm').eq H'

/-- Every point of the circle has an angle. -/
theorem exists_angle (z : Circle) : ∃ s : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ Circle.exp (2 * π * s) = z := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  refine ⟨Int.fract (a / (2 * π)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    Circle.exp_eq_exp.2 ⟨-⌊a / (2 * π)⌋, ?_⟩⟩
  have := Real.pi_pos.ne'
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- The points in the upper half of the second circle are in the range. -/
theorem exists_toSpace_eq (z : Circle) (t : unitInterval) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ g, toSpace g = mk ((z, Circle.exp (π * x)), t) := by
  obtain ⟨y, hy, rfl⟩ := exists_angle z
  obtain ⟨g, hg⟩ := exists_over (p := (x, y, 4 / 3 * (t - 1 / 2))) ⟨hx, hy, by
    have := t.2.1
    have := t.2.2
    rw [abs_le]
    constructor <;> simp only <;> linarith⟩
  refine ⟨g, hg.toSpace_eq.trans (congrArg mk (Prod.ext rfl ?_))⟩
  show projIcc 0 1 zero_le_one (1 / 2 + 3 / 4 * (4 / 3 * ((t : ℝ) - 1 / 2))) = t
  rw [show 1 / 2 + 3 / 4 * (4 / 3 * ((t : ℝ) - 1 / 2)) = t by ring, projIcc_val]

/-- The map is onto. -/
theorem surjective_toSpace : Function.Surjective toSpace := by
  intro q
  obtain ⟨⟨⟨z, w⟩, t⟩, rfl⟩ := mk_surjective q
  obtain ⟨s, ⟨h0, h1⟩, rfl⟩ := exists_angle w
  rcases le_total s (1 / 2) with h | h
  · obtain ⟨g, hg⟩ := exists_toSpace_eq z t (x := 2 * s) ⟨by linarith, by linarith⟩
    exact ⟨g, hg.trans (by rw [show π * (2 * s) = 2 * π * s by ring])⟩
  · obtain ⟨g, hg⟩ := exists_toSpace_eq z⁻¹ (unitInterval.symm t) (x := 2 * s - 1)
      ⟨by linarith, by linarith⟩
    refine ⟨g, hg.trans ((mk_turn _).symm.trans (congrArg mk ?_))⟩
    rw [turn, inv_inv, unitInterval.symm_symm, ← exp_add_pi,
      show π * (2 * s - 1) + π = 2 * π * s by ring]

/-- A tetrahedron without the corner at its ideal vertex is compact. -/
theorem compactSpace_point : CompactSpace Point := by
  refine isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ (Fin 4)).inter_right ?_)
  simp only [forall_eq]
  exact isClosed_le (continuous_apply 3) continuous_const

/-- The homeomorphism of the glued space onto the bundle. -/
def homeo : Glued ≃ₜ Space := by
  have := compactSpace_point
  have : CompactSpace Glued := Quot.mk_surjective.compactSpace continuous_quot_mk
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toSpace ⟨injective_toSpace, surjective_toSpace⟩) continuous_toSpace

/-- The triangulation of the bundle by four tetrahedra. -/
@[reducible] def triangulation : GluedTetrahedra Space where
  Tet := Bool × Bool
  Face := Fin 4 × Bool
  side := side
  perm := perm
  perm_apex := by decide
  ideal := ideal
  ideal_perm := by decide
  homeo := homeo

/-- The points on the cuts at the ideal vertices are those of the boundary. -/
theorem homeo_cls_mem_boundary_iff (t : Bool × Bool) (X : Point) :
    homeo (cls t X) ∈ boundary ↔ X.1 3 = 2 / 3 := by
  have h0 := X.2.1.1 3
  have h1 := X.2.2 3 rfl
  show ofCoords (coords t X.1) ∈ boundary ↔ _
  rw [ofCoords, mk_mem_boundary_iff, projIcc_eq_zero, projIcc_eq_one]
  dsimp only [coords]
  split_ifs
  · exact ⟨fun h => h.elim (fun h => by linarith) fun h => by linarith,
      fun h => Or.inl (by linarith)⟩
  · exact ⟨fun h => h.elim (fun h => by linarith) fun h => by linarith,
      fun h => Or.inr (by linarith)⟩

end TuraevViro.KleinBundle

end
