/-
Columns in a truncated tetrahedron, from the two sides at one edge to the two at the opposite edge.
-/
import Canon.Lemmas.SpineCalculus.Moves.TwoThreeHomeomorph
import Canon.ThreeDIndex.Moves

/-!
# Columns in a truncated tetrahedron

A tetrahedron with its four vertices cut off is filled by segments that lead from the two sides at
the edge `01` to the two sides at the opposite edge `23`.  With the distances `X a = 2 / 3 - x a`
from the truncation triangles, a segment keeps `z = X 0 / (X 0 + X 1)` and `w = X 2 / (X 2 + X 3)`,
and along it `s = x 2 + x 3` rises from `bot w` to `top z`.  The truncation triangles, `z = 0`,
`z = 1`, `w = 0` and `w = 1`, consist of whole segments.

The two tetrahedra of the pillow of a 0–2 move have the two sides at the new edge in common, so
each segment of the one runs on in the other, and the pillow is filled by columns from its outer
sides to its outer sides.

## Main definitions

* `SpineCalculus.Pillow.colPoint`: the point with given `z`, `w` and `s`.
* `SpineCalculus.Pillow.column`: the point of the pillow at a height over a point of the base.
-/

noncomputable section

open Set TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.Pillow

/-- The barycentric coordinates of the point at the height `s` over `z` and `w`. -/
def colPoint (z w s : ℝ) : Fin 4 → ℝ :=
  ![2 / 3 - z * (1 / 3 + s), 2 / 3 - (1 - z) * (1 / 3 + s), 2 / 3 - w * (4 / 3 - s),
    2 / 3 - (1 - w) * (4 / 3 - s)]

/-- The height of the upper end over `z`. -/
def top (z : ℝ) : ℝ :=
  2 / (3 * max z (1 - z)) - 1 / 3

/-- The height of the lower end over `w`. -/
def bot (w : ℝ) : ℝ :=
  4 / 3 - 2 / (3 * max w (1 - w))

/-- The length of the segment over `z` and `w`. -/
def len (z w : ℝ) : ℝ :=
  top z - bot w

/-- The points of the plane that have a segment over them. -/
def base : Set (ℝ × ℝ) :=
  {b | b.1 ∈ Icc (0 : ℝ) 1 ∧ b.2 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ len b.1 b.2}

/-- The coordinates add up to one. -/
theorem sum_colPoint (z w s : ℝ) : ∑ a, colPoint z w s a = 1 := by
  simp [colPoint, Fin.sum_univ_four]
  ring

theorem half_le_max (z : ℝ) : 1 / 2 ≤ max z (1 - z) := by
  rcases le_total z (1 - z) with h | h
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

/-- The height is below the upper end exactly when the first two coordinates are not negative. -/
theorem le_top_iff {z s : ℝ} (hs : -(1 / 3) ≤ s) :
    s ≤ top z ↔ z * (1 / 3 + s) ≤ 2 / 3 ∧ (1 - z) * (1 / 3 + s) ≤ 2 / 3 := by
  have hm : 0 < max z (1 - z) := lt_of_lt_of_le (by norm_num) (half_le_max z)
  have h1 : s ≤ top z ↔ max z (1 - z) * (1 / 3 + s) ≤ 2 / 3 := by
    unfold top
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [h1, max_mul_of_nonneg _ _ (by linarith), max_le_iff]

/-- The height is above the lower end exactly when the last two coordinates are not negative. -/
theorem bot_le_iff {w s : ℝ} (hs : s ≤ 4 / 3) :
    bot w ≤ s ↔ w * (4 / 3 - s) ≤ 2 / 3 ∧ (1 - w) * (4 / 3 - s) ≤ 2 / 3 := by
  have hm : 0 < max w (1 - w) := lt_of_lt_of_le (by norm_num) (half_le_max w)
  have h1 : bot w ≤ s ↔ max w (1 - w) * (4 / 3 - s) ≤ 2 / 3 := by
    unfold bot
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [h1, max_mul_of_nonneg _ _ (by linarith), max_le_iff]

/-- The lower end is not below the edge `01`. -/
theorem bot_nonneg (w : ℝ) : 0 ≤ bot w := by
  have hm := half_le_max w
  unfold bot
  rw [sub_nonneg, div_le_iff₀ (by linarith)]
  linarith

/-- The upper end is not above the edge `23`. -/
theorem top_le_one (z : ℝ) : top z ≤ 1 := by
  have hm := half_le_max z
  unfold top
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith

/-- The points between the ends lie in the truncated tetrahedron. -/
theorem colPoint_mem {z w s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hb : bot w ≤ s) (ht : s ≤ top z) : colPoint z w s ∈ IdealPiece := by
  have h0 := (bot_nonneg w).trans hb
  have h1 := ht.trans (top_le_one z)
  obtain ⟨a0, a1⟩ := (le_top_iff (by linarith)).1 ht
  obtain ⟨a2, a3⟩ := (bot_le_iff (by linarith)).1 hb
  refine ⟨⟨fun a => ?_, sum_colPoint z w s⟩, fun a _ => ?_⟩
  · fin_cases a <;> simp [colPoint] <;> linarith
  · have b0 := mul_nonneg hz.1 (by linarith : 0 ≤ 1 / 3 + s)
    have b1 := mul_nonneg (sub_nonneg.2 hz.2) (by linarith : 0 ≤ 1 / 3 + s)
    have b2 := mul_nonneg hw.1 (by linarith : 0 ≤ 4 / 3 - s)
    have b3 := mul_nonneg (sub_nonneg.2 hw.2) (by linarith : 0 ≤ 4 / 3 - s)
    fin_cases a <;> simp [colPoint] <;> linarith

open Classical in
/-- The point of the truncated tetrahedron at the height `s` over `z` and `w`, or its centre when
there is none. -/
def piece (z w s : ℝ) : IdealPiece :=
  if h : colPoint z w s ∈ IdealPiece then ⟨colPoint z w s, h⟩ else
    ⟨fun _ => 1 / 4, ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_four]⟩,
      fun _ _ => by norm_num⟩

/-- The coordinates of the point. -/
theorem piece_val {z w s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hb : bot w ≤ s) (ht : s ≤ top z) : (piece z w s).1 = colPoint z w s := by
  rw [piece, dif_pos (colPoint_mem hz hw hb ht)]

/-- The first place of a point of the tetrahedron. -/
def placeZ (x : Fin 4 → ℝ) : ℝ :=
  (2 / 3 - x 0) / (4 / 3 - x 0 - x 1)

/-- The second place of a point of the tetrahedron. -/
def placeW (x : Fin 4 → ℝ) : ℝ :=
  (2 / 3 - x 2) / (4 / 3 - x 2 - x 3)

/-- The height of a point of the tetrahedron. -/
def height (x : Fin 4 → ℝ) : ℝ :=
  x 2 + x 3

/-- The four coordinates of a point add up to one. -/
theorem sum_four' (x : IdealPiece) : x.1 0 + x.1 1 + x.1 2 + x.1 3 = 1 :=
  (Fin.sum_univ_four x.1).symm.trans x.2.1.2

/-- The first place as an equation. -/
theorem placeZ_mul (x : IdealPiece) : placeZ x.1 * (1 / 3 + height x.1) = 2 / 3 - x.1 0 := by
  have h := sum_four' x
  have e : 1 / 3 + height x.1 = 4 / 3 - x.1 0 - x.1 1 := by unfold height; linarith
  rw [e]
  exact div_mul_cancel₀ _ (by linarith [x.2.1.1 2, x.2.1.1 3] : 4 / 3 - x.1 0 - x.1 1 ≠ 0)

/-- The second place as an equation. -/
theorem placeW_mul (x : IdealPiece) : placeW x.1 * (4 / 3 - height x.1) = 2 / 3 - x.1 2 := by
  have h := sum_four' x
  have e : 4 / 3 - height x.1 = 4 / 3 - x.1 2 - x.1 3 := by unfold height; ring
  rw [e]
  exact div_mul_cancel₀ _ (by linarith [x.2.1.1 0, x.2.1.1 1] : 4 / 3 - x.1 2 - x.1 3 ≠ 0)

/-- A point has the coordinates of its places and height. -/
theorem colPoint_place (x : IdealPiece) :
    colPoint (placeZ x.1) (placeW x.1) (height x.1) = x.1 := by
  have h := sum_four' x
  have hh : height x.1 = x.1 2 + x.1 3 := rfl
  have hz := placeZ_mul x
  have hw := placeW_mul x
  funext a
  fin_cases a <;> simp only [colPoint, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · linear_combination -hz
  · linear_combination hz - hh - h
  · linear_combination -hw
  · linear_combination hw + hh

/-- The places and the height of a point lie in their ranges. -/
theorem place_mem (x : IdealPiece) : placeZ x.1 ∈ Icc (0 : ℝ) 1 ∧ placeW x.1 ∈ Icc (0 : ℝ) 1 ∧
    bot (placeW x.1) ≤ height x.1 ∧ height x.1 ≤ top (placeZ x.1) := by
  have h := sum_four' x
  have l : ∀ a, x.1 a ≤ 2 / 3 := fun a => x.2.2 a trivial
  have n : ∀ a, 0 ≤ x.1 a := x.2.1.1
  have hh : height x.1 = x.1 2 + x.1 3 := rfl
  have hz := placeZ_mul x
  have hw := placeW_mul x
  refine ⟨⟨div_nonneg ?_ ?_, div_le_one_of_le₀ ?_ ?_⟩, ⟨div_nonneg ?_ ?_, div_le_one_of_le₀ ?_ ?_⟩,
    (bot_le_iff ?_).2 ⟨?_, ?_⟩, (le_top_iff ?_).2 ⟨?_, ?_⟩⟩ <;>
    linarith [l 0, l 1, l 2, l 3, n 0, n 1, n 2, n 3]

/-- A point has a segment through it. -/
theorem place_mem_base (x : IdealPiece) : (placeZ x.1, placeW x.1) ∈ base := by
  obtain ⟨hz, hw, hb, ht⟩ := place_mem x
  exact ⟨hz, hw, sub_nonneg.2 (hb.trans ht)⟩

/-- A point is the point with its places and height. -/
theorem piece_place (x : IdealPiece) :
    piece (placeZ x.1) (placeW x.1) (height x.1) = x := by
  obtain ⟨hz, hw, hb, ht⟩ := place_mem x
  exact Subtype.ext ((piece_val hz hw hb ht).trans (colPoint_place x))

/-- The places and the height are told by the coordinates. -/
theorem place_colPoint {z w s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    placeZ (colPoint z w s) = z ∧ placeW (colPoint z w s) = w ∧ height (colPoint z w s) = s := by
  have e0 : 4 / 3 - colPoint z w s 0 - colPoint z w s 1 = 1 / 3 + s := by
    simp [colPoint]; ring
  have e1 : 4 / 3 - colPoint z w s 2 - colPoint z w s 3 = 4 / 3 - s := by
    simp [colPoint]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [placeZ, e0, div_eq_iff (by linarith)]
    simp [colPoint]
  · rw [placeW, e1, div_eq_iff (by linarith)]
    simp [colPoint]
  · simp [height, colPoint]
    ring

/-- The upper end of a segment lies on a side at the edge `23`, and no other point does. -/
theorem colPoint_upper {z w s : ℝ} (h0 : 0 ≤ s) (ht : s ≤ top z) :
    (colPoint z w s 0 = 0 ∨ colPoint z w s 1 = 0) ↔ s = top z := by
  have hm : 0 < max z (1 - z) := lt_of_lt_of_le (by norm_num) (half_le_max z)
  obtain ⟨a0, a1⟩ := (le_top_iff (by linarith)).1 ht
  have key : s = top z ↔ max z (1 - z) * (1 / 3 + s) = 2 / 3 := by
    unfold top
    rw [eq_sub_iff_add_eq, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  rw [key, max_mul_of_nonneg _ _ (by linarith)]
  simp only [colPoint, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro (h | h)
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  · intro h
    rcases le_total (z * (1 / 3 + s)) ((1 - z) * (1 / 3 + s)) with h' | h'
    · rw [max_eq_right h'] at h; right; linarith
    · rw [max_eq_left h'] at h; left; linarith

/-- The lower end of a segment with `w ≤ 1 / 2` lies on the side opposite to `3`. -/
theorem colPoint_three {z w s : ℝ} (hb : bot w ≤ s) (h1 : s ≤ 1) :
    colPoint z w s 3 = 0 ↔ s = bot w ∧ w ≤ 1 / 2 := by
  have hm : 0 < max w (1 - w) := lt_of_lt_of_le (by norm_num) (half_le_max w)
  obtain ⟨a0, a1⟩ := (bot_le_iff (by linarith)).1 hb
  have key : s = bot w ↔ max w (1 - w) * (4 / 3 - s) = 2 / 3 := by
    unfold bot
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff (by positivity)]
    constructor <;> intro h <;> linarith
  rw [key, max_mul_of_nonneg _ _ (by linarith)]
  simp only [colPoint, Matrix.cons_val]
  constructor
  · intro h
    rw [max_eq_right (by linarith)]
    refine ⟨by linarith, ?_⟩
    by_contra hw
    nlinarith
  · rintro ⟨h, hw⟩
    rw [max_eq_right (by nlinarith)] at h
    linarith

/-- The lower end of a segment with `1 / 2 ≤ w` lies on the side opposite to `2`. -/
theorem colPoint_two {z w s : ℝ} (hb : bot w ≤ s) (h1 : s ≤ 1) :
    colPoint z w s 2 = 0 ↔ s = bot w ∧ 1 / 2 ≤ w := by
  have hm : 0 < max w (1 - w) := lt_of_lt_of_le (by norm_num) (half_le_max w)
  obtain ⟨a0, a1⟩ := (bot_le_iff (by linarith)).1 hb
  have key : s = bot w ↔ max w (1 - w) * (4 / 3 - s) = 2 / 3 := by
    unfold bot
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff (by positivity)]
    constructor <;> intro h <;> linarith
  rw [key, max_mul_of_nonneg _ _ (by linarith)]
  simp only [colPoint, Matrix.cons_val]
  constructor
  · intro h
    rw [max_eq_left (by linarith)]
    refine ⟨by linarith, ?_⟩
    by_contra hw
    nlinarith
  · rintro ⟨h, hw⟩
    rw [max_eq_left (by nlinarith)] at h
    linarith

/-- The ends depend continuously on the places. -/
theorem continuous_top : Continuous top := by
  unfold top
  refine (Continuous.div continuous_const (by fun_prop) fun z => ?_).sub continuous_const
  have := half_le_max z
  positivity

/-- The ends depend continuously on the places. -/
theorem continuous_bot : Continuous bot := by
  unfold bot
  refine continuous_const.sub (Continuous.div continuous_const (by fun_prop) fun z => ?_)
  have := half_le_max z
  positivity

/-- The part of a column of the pillow near the edge `01` that the first pressing leaves: nothing
far from `w = 1 / 2`, all of it there. -/
def thin (w : ℝ) : ℝ :=
  max 0 (1 - 64 * |w - 1 / 2|)

/-- A **pressing** of a space: a deformation from the identity through homeomorphisms, which may
cease to be injective at its end. -/
structure IsPressing {S : Type*} [TopologicalSpace S] (F : C(unitInterval × S, S)) : Prop where
  /-- It starts at the identity. -/
  zero : ∀ p, F (0, p) = p
  /-- Before its end it runs through homeomorphisms. -/
  isHomeomorph : ∀ r : unitInterval, r < 1 → IsHomeomorph fun p => F (r, p)

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- The point of a tetrahedron of the pillow with given coordinates at the names. -/
def pillowPoint (j : Fin 2) (x : IdealPiece) : GluedSpace T'.side T'.perm T'.ideal :=
  gluedPoint T' (m.pillow j) (permPoint (m.label j) x)

/-- The point of the pillow at the height `h` over `z` and `w`: up to the height `len z w` it lies
in the second tetrahedron, from its outer sides upwards, and then in the first, down to its outer
sides at the height `2 * len z w`. -/
def column (z w h : ℝ) : GluedSpace T'.side T'.perm T'.ideal :=
  if h ≤ len z w then pillowPoint m 1 (piece z w (bot w + h)) else
    pillowPoint m 0 (piece z w (top z - (h - len z w)))

/-- The two tetrahedra of the pillow are glued along the sides at the new edge. -/
theorem pillowPoint_inner {x : IdealPiece} (hx : x.1 0 = 0 ∨ x.1 1 = 0) :
    pillowPoint m 0 x = pillowPoint m 1 x := by
  have key : ∀ o : Fin 4, o = 0 ∨ o = 1 → x.1 o = 0 → pillowPoint m 0 x = pillowPoint m 1 x := by
    intro o ho h
    obtain ⟨h1, h2⟩ := m.glue_inner o ho
    rw [pillowPoint, gluedPoint_neighbourSide T' (m.pillow 0) (m.label 0 o) _ (by simpa using h),
      h1, h2, permPoint_permPoint, inv_mul_cancel_right]
    rfl
  exact hx.elim (key 0 (.inl rfl)) (key 1 (.inr rfl))

/-- The first tetrahedron of the pillow is glued to the chosen sides of the two faces. -/
theorem pillowPoint_first {x : IdealPiece} (i : Fin 2) (hx : x.1 (cavityApex i) = 0) :
    pillowPoint m 0 x =
      gluedPoint T' (m.keep (m.outerSide i).1).1 (permPoint (m.outerMap i) x) := by
  obtain ⟨h1, h2⟩ := m.glue_first i
  have h3 := m.outerMap_apex i
  rw [gluedPoint_neighbourSide T' (m.keep (m.outerSide i).1).1 (m.outerSide i).2 _
    (by rw [← h3]; simpa using hx), h1, h2, permPoint_permPoint, inv_mul_cancel_right]
  rfl

/-- The upper half of a column, the middle included, lies in the first tetrahedron. -/
theorem column_of_ge {z w h : ℝ} (hb : (z, w) ∈ base) (hh : len z w ≤ h) :
    column m z w h = pillowPoint m 0 (piece z w (top z - (h - len z w))) := by
  rcases hh.eq_or_lt with rfl | hh
  · rw [column, if_pos le_rfl, sub_self, sub_zero, show bot w + len z w = top z by
      unfold len; ring]
    refine (pillowPoint_inner m ?_).symm
    have hl : bot w ≤ top z := sub_nonneg.1 hb.2.2
    rw [piece_val hb.1 hb.2.1 hl le_rfl]
    exact (colPoint_upper ((bot_nonneg w).trans hl) le_rfl).2 rfl
  · rw [column, if_neg (not_le.2 hh)]

end SpineCalculus.Pillow

end
