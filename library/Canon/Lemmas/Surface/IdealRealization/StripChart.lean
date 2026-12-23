/-
The open square of two faces glued along a side, as the plane, the side being the real axis.
-/
import Canon.Lemmas.Surface.IdealRealization.SquareChart
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# The strip chart of the square of two glued faces

Let `side : F → Fin 3 → E` be a labelling of the sides of a family of ideal triangles in which no
label is used three times, and let `a ≠ b` be two faces with `side a k = side b l`, so that the
side `k` of `a` is glued to the side `l` of `b` in `Surface.IdealRealization side`.  The family
of faces may be infinite: the glued space may be a covering space of a triangulated surface.

The two faces form a square, parametrised by `Surface.IdealRealization.squareChart`, and the open
square (the image of `Surface.SquareChart.inner`: the two faces without their four other sides)
is parametrised by the plane `ℂ` in such a way that, at the point of the face `a` with
barycentric coordinates `u`,

* the real part is `log (u (k + 1) / u k)`, the position along the common side, and
* the imaginary part is `u (k + 2) / (u k * u (k + 1))`, which vanishes on the common side,

and at the point of the face `b` with barycentric coordinates `u` the real part is
`- log (u (l + 1) / u l)` and the imaginary part is `- u (l + 2) / (u l * u (l + 1))`.
So the common side is the real axis, the face `a` the closed upper half plane, the face `b` the
closed lower half plane, and the collar `u (k + 2) < ε * (u k * u (k + 1))` of the common side in
each of the two faces is the strip where the imaginary part is less than `ε` in absolute value.

## Main definitions and statements

* `Surface.SquareChart.stripCoord`, `Surface.SquareChart.stripInv`: the coordinate on the plane
  square and its inverse; `Surface.SquareChart.stripHomeomorph : ↥inner ≃ₜ ℂ`.
* `Surface.IdealRealization.squareChart`: the parametrisation of the square of two faces;
  `Surface.IdealRealization.squareHomeomorph`: restricted to the open square it is a
  homeomorphism onto its image, which is open
  (`Surface.IdealRealization.isOpen_image_squareChart`).
* `Surface.IdealRealization.stripChart hs hne hab : ↥(squareChart side a k b l '' inner) ≃ₜ ℂ`:
  the strip chart.
* `Surface.IdealRealization.stripChart_mk_left`, `Surface.IdealRealization.stripChart_mk_right`:
  its values on the two faces.
* `Surface.IdealRealization.im_stripChart_eq_zero_iff`: the common side is the real axis.
* `Surface.IdealRealization.mk_ne_mk_of_collar`: collars of sides with different labels are
  disjoint.
-/

open Topology Set

namespace Surface

/-- **Collars of two sides of one face are disjoint.**  In an ideal triangle, no point with
positive coordinates lies in the collars `u (k + 2) < ε * (u k * u (k + 1))` and
`u (k + 3) < ε' * (u (k + 1) * u (k + 2))` of two consecutive sides when `ε * ε' ≤ 1`. -/
theorem idealTriangle_not_collar_add_one {u : idealTriangle} {k : Fin 3} {ε ε' : ℝ} (hε : 0 < ε)
    (hεε' : ε * ε' ≤ 1) (h1 : 0 < (u : Fin 3 → ℝ) (k + 1))
    (hc : (u : Fin 3 → ℝ) (k + 2) < ε * ((u : Fin 3 → ℝ) k * (u : Fin 3 → ℝ) (k + 1)))
    (hc' : (u : Fin 3 → ℝ) k < ε' * ((u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 2))) :
    False := by
  have h2 := idealTriangle_nonneg u.2 (k + 2)
  have hlt := idealTriangle_lt_one u.2 (k + 1)
  -- `u (k + 2) < ε u k u (k + 1) < ε ε' u (k + 1)² u (k + 2) ≤ u (k + 2)`
  have hstep : ε * ((u : Fin 3 → ℝ) k * (u : Fin 3 → ℝ) (k + 1)) <
      ε * (ε' * ((u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 2)) *
        (u : Fin 3 → ℝ) (k + 1)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hc' h1) hε
  have hsq : (u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 1) ≤ 1 := by nlinarith
  have hle : ε * (ε' * ((u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 2)) *
      (u : Fin 3 → ℝ) (k + 1)) ≤ (u : Fin 3 → ℝ) (k + 2) := by
    have h3 : ε * (ε' * ((u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 2)) *
        (u : Fin 3 → ℝ) (k + 1)) =
        (ε * ε') * ((u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 1)) *
          (u : Fin 3 → ℝ) (k + 2) := by ring
    rw [h3]
    have h4 : (ε * ε') * ((u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 1)) ≤ 1 := by
      have h5 : 0 ≤ (u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 1) := mul_self_nonneg _
      by_cases h6 : 0 ≤ ε * ε'
      · calc (ε * ε') * ((u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 1)) ≤ 1 * 1 :=
              mul_le_mul hεε' hsq h5 zero_le_one
          _ = 1 := one_mul 1
      · have : (ε * ε') * ((u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 1)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h6) h5
        linarith
    calc (ε * ε') * ((u : Fin 3 → ℝ) (k + 1) * (u : Fin 3 → ℝ) (k + 1)) *
          (u : Fin 3 → ℝ) (k + 2) ≤ 1 * (u : Fin 3 → ℝ) (k + 2) :=
          mul_le_mul_of_nonneg_right h4 h2
      _ = (u : Fin 3 → ℝ) (k + 2) := one_mul _
  linarith


namespace SquareChart


/-! ### The coordinate on the plane square -/

/-- The strip coordinate of a point of the plane square: with `a = 1 + min x y` and
`b = 1 - max x y`, the complex number with real part `log (a / b)` and imaginary part
`2 (y - x) / (a b)`. -/
noncomputable def stripCoord (z : Punctured) : ℂ :=
  (Real.log ((1 + min (px z) (py z)) / (1 - max (px z) (py z))) : ℝ) +
    (2 * (py z - px z) / ((1 + min (px z) (py z)) * (1 - max (px z) (py z))) : ℝ) * Complex.I

/-- The real part of the strip coordinate. -/
theorem stripCoord_re (z : Punctured) :
    (stripCoord z).re = Real.log ((1 + min (px z) (py z)) / (1 - max (px z) (py z))) := by
  rw [stripCoord, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero, add_zero]

/-- The imaginary part of the strip coordinate. -/
theorem stripCoord_im (z : Punctured) :
    (stripCoord z).im =
      2 * (py z - px z) / ((1 + min (px z) (py z)) * (1 - max (px z) (py z))) := by
  rw [stripCoord, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
    mul_one, zero_add]

/-- On the open square, one plus the smaller coordinate is positive. -/
theorem one_add_min_pos {z : Punctured} (hz : z ∈ inner) : 0 < 1 + min (px z) (py z) := by
  have hx := abs_lt.1 hz.1
  have hy := abs_lt.1 hz.2
  have : -1 < min (px z) (py z) := lt_min hx.1 hy.1
  linarith

/-- On the open square, one minus the larger coordinate is positive. -/
theorem one_sub_max_pos {z : Punctured} (hz : z ∈ inner) : 0 < 1 - max (px z) (py z) := by
  have hx := abs_lt.1 hz.1
  have hy := abs_lt.1 hz.2
  have : max (px z) (py z) < 1 := max_lt hx.2 hy.2
  linarith

/-- The strip coordinate is continuous on the open square. -/
theorem continuous_stripCoord_inner : Continuous fun z : inner => stripCoord (z : Punctured) := by
  have hpx : Continuous fun z : inner => px (z : Punctured) :=
    continuous_px.comp continuous_subtype_val
  have hpy : Continuous fun z : inner => py (z : Punctured) :=
    continuous_py.comp continuous_subtype_val
  have ha : Continuous fun z : inner => 1 + min (px (z : Punctured)) (py (z : Punctured)) :=
    continuous_const.add (hpx.min hpy)
  have hb : Continuous fun z : inner => 1 - max (px (z : Punctured)) (py (z : Punctured)) :=
    continuous_const.sub (hpx.max hpy)
  have ha0 : ∀ z : inner, 1 + min (px (z : Punctured)) (py (z : Punctured)) ≠ 0 :=
    fun z => (one_add_min_pos z.2).ne'
  have hb0 : ∀ z : inner, 1 - max (px (z : Punctured)) (py (z : Punctured)) ≠ 0 :=
    fun z => (one_sub_max_pos z.2).ne'
  have hre : Continuous fun z : inner =>
      Real.log ((1 + min (px (z : Punctured)) (py (z : Punctured))) /
        (1 - max (px (z : Punctured)) (py (z : Punctured)))) :=
    (ha.div hb hb0).log fun z => div_ne_zero (ha0 z) (hb0 z)
  have him : Continuous fun z : inner =>
      2 * (py (z : Punctured) - px (z : Punctured)) /
        ((1 + min (px (z : Punctured)) (py (z : Punctured))) *
          (1 - max (px (z : Punctured)) (py (z : Punctured)))) :=
    (continuous_const.mul (hpy.sub hpx)).div (ha.mul hb) fun z => mul_ne_zero (ha0 z) (hb0 z)
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)

/-! ### The inverse of the coordinate -/

/-- The quantity `b = 1 - max x y` of the point of the open square with strip coordinate `w`:
the positive root of `(|im w| e / 2) b² + (1 + e) b = 2`, where `e = exp (re w)`. -/
noncomputable def stripB (w : ℂ) : ℝ :=
  4 / ((1 + Real.exp w.re) +
    Real.sqrt ((1 + Real.exp w.re) ^ 2 + 4 * |w.im| * Real.exp w.re))

/-- The first coordinate of the point of the open square with strip coordinate `w`. -/
noncomputable def stripX (w : ℂ) : ℝ :=
  (Real.exp w.re * stripB w - stripB w) / 2 - w.im * (Real.exp w.re * stripB w) * stripB w / 4

/-- The second coordinate of the point of the open square with strip coordinate `w`. -/
noncomputable def stripY (w : ℂ) : ℝ :=
  (Real.exp w.re * stripB w - stripB w) / 2 + w.im * (Real.exp w.re * stripB w) * stripB w / 4

/-- The denominator in `stripB` is positive. -/
theorem stripB_denom_pos (w : ℂ) :
    0 < (1 + Real.exp w.re) +
      Real.sqrt ((1 + Real.exp w.re) ^ 2 + 4 * |w.im| * Real.exp w.re) := by
  have h1 := Real.exp_pos w.re
  have h2 := Real.sqrt_nonneg ((1 + Real.exp w.re) ^ 2 + 4 * |w.im| * Real.exp w.re)
  linarith

/-- The quantity `b` is positive. -/
theorem stripB_pos (w : ℂ) : 0 < stripB w :=
  div_pos (by norm_num) (stripB_denom_pos w)

/-- The quadratic equation satisfied by `b`. -/
theorem stripB_quadratic (w : ℂ) :
    |w.im| * (Real.exp w.re * stripB w) * stripB w / 2 =
      2 - Real.exp w.re * stripB w - stripB w := by
  have he := Real.exp_pos w.re
  have hD : 0 ≤ (1 + Real.exp w.re) ^ 2 + 4 * |w.im| * Real.exp w.re := by positivity
  have hs := Real.sq_sqrt hD
  have hden := stripB_denom_pos w
  set s := Real.sqrt ((1 + Real.exp w.re) ^ 2 + 4 * |w.im| * Real.exp w.re) with hsdef
  have hb : stripB w = 4 / ((1 + Real.exp w.re) + s) := rfl
  rw [hb]
  field_simp
  nlinarith [hs]

/-- The quantities `a = e b` and `b` have sum at most `2`. -/
theorem stripB_sum_le (w : ℂ) : Real.exp w.re * stripB w + stripB w ≤ 2 := by
  have h := stripB_quadratic w
  have h1 : 0 ≤ |w.im| * (Real.exp w.re * stripB w) * stripB w / 2 := by
    have := stripB_pos w
    have := Real.exp_pos w.re
    positivity
  linarith

/-- The two coordinates with strip coordinate `w` are `a - 1` and `1 - b`, in the order given by
the sign of the imaginary part. -/
theorem stripX_stripY_of_nonneg {w : ℂ} (h : 0 ≤ w.im) :
    stripX w = Real.exp w.re * stripB w - 1 ∧ stripY w = 1 - stripB w := by
  have hq := stripB_quadratic w
  rw [abs_of_nonneg h] at hq
  constructor
  · rw [stripX]
    linarith
  · rw [stripY]
    linarith

/-- The two coordinates with strip coordinate `w` are `1 - b` and `a - 1` when the imaginary
part is not positive. -/
theorem stripX_stripY_of_nonpos {w : ℂ} (h : w.im ≤ 0) :
    stripX w = 1 - stripB w ∧ stripY w = Real.exp w.re * stripB w - 1 := by
  have hq := stripB_quadratic w
  rw [abs_of_nonpos h] at hq
  constructor
  · rw [stripX]
    linarith
  · rw [stripY]
    linarith

/-- The smaller of the two coordinates with strip coordinate `w` is `a - 1`, the larger is
`1 - b`. -/
theorem min_max_stripX_stripY (w : ℂ) :
    min (stripX w) (stripY w) = Real.exp w.re * stripB w - 1 ∧
      max (stripX w) (stripY w) = 1 - stripB w := by
  have hle : Real.exp w.re * stripB w - 1 ≤ 1 - stripB w := by
    linarith [stripB_sum_le w]
  rcases le_total 0 w.im with h | h
  · obtain ⟨hx, hy⟩ := stripX_stripY_of_nonneg h
    rw [hx, hy]
    exact ⟨min_eq_left hle, max_eq_right hle⟩
  · obtain ⟨hx, hy⟩ := stripX_stripY_of_nonpos h
    rw [hx, hy]
    exact ⟨min_eq_right hle, max_eq_left hle⟩

/-- The two coordinates with strip coordinate `w` are less than `1` in absolute value. -/
theorem abs_stripX_lt_abs_stripY_lt (w : ℂ) : |stripX w| < 1 ∧ |stripY w| < 1 := by
  have hb := stripB_pos w
  have ha : 0 < Real.exp w.re * stripB w := mul_pos (Real.exp_pos _) hb
  have hs := stripB_sum_le w
  rw [abs_lt, abs_lt]
  rcases le_total 0 w.im with h | h
  · obtain ⟨hx, hy⟩ := stripX_stripY_of_nonneg h
    rw [hx, hy]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨hx, hy⟩ := stripX_stripY_of_nonpos h
    rw [hx, hy]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The point of the plane square with strip coordinate `w`. -/
noncomputable def stripInv (w : ℂ) : Punctured :=
  mk (stripX w) (stripY w) (abs_stripX_lt_abs_stripY_lt w).1.le
    (abs_stripX_lt_abs_stripY_lt w).2.le fun h => (abs_stripX_lt_abs_stripY_lt w).1.ne h.1

/-- The first coordinate of the point with strip coordinate `w`. -/
theorem px_stripInv (w : ℂ) : px (stripInv w) = stripX w :=
  rfl

/-- The second coordinate of the point with strip coordinate `w`. -/
theorem py_stripInv (w : ℂ) : py (stripInv w) = stripY w :=
  rfl

/-- The point with strip coordinate `w` lies in the open square. -/
theorem stripInv_mem_inner (w : ℂ) : stripInv w ∈ inner :=
  abs_stripX_lt_abs_stripY_lt w

/-- The quantity `b` depends continuously on `w`. -/
theorem continuous_stripB : Continuous stripB := by
  unfold stripB
  have hre : Continuous fun w : ℂ => Real.exp w.re := Real.continuous_exp.comp Complex.continuous_re
  have him : Continuous fun w : ℂ => |w.im| := continuous_abs.comp Complex.continuous_im
  refine continuous_const.div ((continuous_const.add hre).add
    ((((continuous_const.add hre).pow 2).add ((continuous_const.mul him).mul hre)).sqrt)) ?_
  exact fun w => (stripB_denom_pos w).ne'

/-- The point with strip coordinate `w` depends continuously on `w`. -/
theorem continuous_stripInv : Continuous stripInv := by
  have hre : Continuous fun w : ℂ => Real.exp w.re := Real.continuous_exp.comp Complex.continuous_re
  have ha : Continuous fun w : ℂ => Real.exp w.re * stripB w := hre.mul continuous_stripB
  have h1 : Continuous fun w : ℂ => (Real.exp w.re * stripB w - stripB w) / 2 :=
    (ha.sub continuous_stripB).div_const 2
  have h2 : Continuous fun w : ℂ => w.im * (Real.exp w.re * stripB w) * stripB w / 4 :=
    ((Complex.continuous_im.mul ha).mul continuous_stripB).div_const 4
  exact continuous_mk (h1.sub h2) (h1.add h2) _ _ _

/-- The strip coordinate of the point with strip coordinate `w` is `w`. -/
theorem stripCoord_stripInv (w : ℂ) : stripCoord (stripInv w) = w := by
  have hb := stripB_pos w
  have he := Real.exp_pos w.re
  have hb0 : stripB w ≠ 0 := hb.ne'
  have he0 : Real.exp w.re ≠ 0 := he.ne'
  obtain ⟨hmin, hmax⟩ := min_max_stripX_stripY w
  apply Complex.ext
  · rw [stripCoord_re, px_stripInv, py_stripInv, hmin, hmax]
    have h1 : (1 + (Real.exp w.re * stripB w - 1)) / (1 - (1 - stripB w)) = Real.exp w.re := by
      rw [show 1 + (Real.exp w.re * stripB w - 1) = Real.exp w.re * stripB w by ring,
        show 1 - (1 - stripB w) = stripB w by ring, mul_div_assoc, div_self hb0, mul_one]
    rw [h1, Real.log_exp]
  · rw [stripCoord_im, px_stripInv, py_stripInv, hmin, hmax]
    have h1 : stripY w - stripX w = w.im * (Real.exp w.re * stripB w) * stripB w / 2 := by
      rw [stripX, stripY]
      ring
    rw [h1, show 1 + (Real.exp w.re * stripB w - 1) = Real.exp w.re * stripB w by ring,
      show 1 - (1 - stripB w) = stripB w by ring]
    field_simp

/-- The point of the open square with the strip coordinate of `z` is `z`. -/
theorem stripInv_stripCoord {z : Punctured} (hz : z ∈ inner) : stripInv (stripCoord z) = z := by
  have ha := one_add_min_pos hz
  have hb := one_sub_max_pos hz
  set a := 1 + min (px z) (py z) with hadef
  set b := 1 - max (px z) (py z) with hbdef
  -- the sum and the difference of the coordinates
  have hsum : a - b = px z + py z := by
    rw [hadef, hbdef]
    linarith [min_add_max (px z) (py z)]
  have hdiff : |py z - px z| = 2 - a - b := by
    rw [hadef, hbdef]
    rcases le_total (px z) (py z) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (by linarith)]
      ring
  have hab : a + b ≤ 2 := by
    have := abs_nonneg (py z - px z)
    linarith
  have hre : (stripCoord z).re = Real.log (a / b) := stripCoord_re z
  have him : (stripCoord z).im = 2 * (py z - px z) / (a * b) := stripCoord_im z
  have hexp : Real.exp (stripCoord z).re = a / b := by
    rw [hre, Real.exp_log (div_pos ha hb)]
  have habs : |(stripCoord z).im| = 2 * (2 - a - b) / (a * b) := by
    rw [him, abs_div, abs_mul, abs_of_pos (mul_pos ha hb), hdiff]
    norm_num
  -- the quantity `b` is recovered
  have hB : stripB (stripCoord z) = b := by
    have hsq : (1 + a / b) ^ 2 + 4 * (2 * (2 - a - b) / (a * b)) * (a / b) =
        ((4 - a - b) / b) ^ 2 := by
      field_simp
      ring
    have hnn : 0 ≤ (4 - a - b) / b := div_nonneg (by linarith) hb.le
    rw [stripB, hexp, habs, hsq, Real.sqrt_sq hnn]
    field_simp
    ring
  refine ext ?_ ?_
  · rw [px_stripInv, stripX, hB, hexp, him]
    field_simp
    linarith
  · rw [py_stripInv, stripY, hB, hexp, him]
    field_simp
    linarith

/-- **The strip coordinate is a homeomorphism** of the open plane square onto the plane. -/
noncomputable def stripHomeomorph : inner ≃ₜ ℂ where
  toFun z := stripCoord (z : Punctured)
  invFun w := ⟨stripInv w, stripInv_mem_inner w⟩
  left_inv z := Subtype.ext (stripInv_stripCoord z.2)
  right_inv w := stripCoord_stripInv w
  continuous_toFun := continuous_stripCoord_inner
  continuous_invFun := continuous_stripInv.subtype_mk _

/-! ### The values of the coordinate on the two triangles -/

/-- The strip coordinate of the point of the triangle `x ≤ y` with barycentric coordinates
`u`. -/
theorem stripCoord_upper (k : Fin 3) {u : idealTriangle} (h0 : 0 < (u : Fin 3 → ℝ) k)
    (h1 : 0 < (u : Fin 3 → ℝ) (k + 1)) :
    stripCoord (upper k u) =
      (Real.log ((u : Fin 3 → ℝ) (k + 1) / (u : Fin 3 → ℝ) k) : ℝ) +
        ((u : Fin 3 → ℝ) (k + 2) / ((u : Fin 3 → ℝ) k * (u : Fin 3 → ℝ) (k + 1)) : ℝ) *
          Complex.I := by
  have hs := idealTriangle_sum u.2 k
  have hle := px_upper_le k u
  have h0' : (u : Fin 3 → ℝ) k ≠ 0 := h0.ne'
  have h1' : (u : Fin 3 → ℝ) (k + 1) ≠ 0 := h1.ne'
  apply Complex.ext
  · rw [stripCoord_re, min_eq_left hle, max_eq_right hle, px_upper, py_upper, Complex.add_re,
      Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    congr 1
    field_simp
    ring
  · rw [stripCoord_im, min_eq_left hle, max_eq_right hle, px_upper, py_upper, Complex.add_im,
      Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    have h2 : (u : Fin 3 → ℝ) (k + 2) = 1 - (u : Fin 3 → ℝ) k - (u : Fin 3 → ℝ) (k + 1) := by
      linarith
    rw [h2]
    field_simp
    ring

/-- The strip coordinate of the point of the triangle `y ≤ x` with barycentric coordinates
`u`. -/
theorem stripCoord_lower (l : Fin 3) {u : idealTriangle} (h0 : 0 < (u : Fin 3 → ℝ) l)
    (h1 : 0 < (u : Fin 3 → ℝ) (l + 1)) :
    stripCoord (lower l u) =
      (-Real.log ((u : Fin 3 → ℝ) (l + 1) / (u : Fin 3 → ℝ) l) : ℝ) +
        (-((u : Fin 3 → ℝ) (l + 2) / ((u : Fin 3 → ℝ) l * (u : Fin 3 → ℝ) (l + 1))) : ℝ) *
          Complex.I := by
  have hs := idealTriangle_sum u.2 l
  have hle := py_lower_le l u
  have h0' : (u : Fin 3 → ℝ) l ≠ 0 := h0.ne'
  have h1' : (u : Fin 3 → ℝ) (l + 1) ≠ 0 := h1.ne'
  apply Complex.ext
  · rw [stripCoord_re, min_eq_right hle, max_eq_left hle, px_lower, py_lower, Complex.add_re,
      Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      ← Real.log_inv, inv_div]
    congr 1
    field_simp
    ring
  · rw [stripCoord_im, min_eq_right hle, max_eq_left hle, px_lower, py_lower, Complex.add_im,
      Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    have h2 : (u : Fin 3 → ℝ) (l + 2) = 1 - (u : Fin 3 → ℝ) l - (u : Fin 3 → ℝ) (l + 1) := by
      linarith
    rw [h2]
    field_simp
    ring

/-- The strip coordinate of a point of the open square is real exactly on the diagonal. -/
theorem stripCoord_im_eq_zero_iff {z : Punctured} (hz : z ∈ inner) :
    (stripCoord z).im = 0 ↔ px z = py z := by
  have ha := one_add_min_pos hz
  have hb := one_sub_max_pos hz
  rw [stripCoord_im, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (mul_pos ha hb).ne'
  · intro h
    left
    linarith

/-- The strip coordinate of a point of the open square has nonnegative imaginary part exactly in
the triangle `x ≤ y`. -/
theorem stripCoord_im_nonneg_iff {z : Punctured} (hz : z ∈ inner) :
    0 ≤ (stripCoord z).im ↔ px z ≤ py z := by
  have ha := one_add_min_pos hz
  have hb := one_sub_max_pos hz
  rw [stripCoord_im, div_nonneg_iff]
  constructor
  · rintro (h | h)
    · linarith [h.1]
    · exact absurd h.2 (not_le.2 (mul_pos ha hb))
  · intro h
    left
    exact ⟨by linarith, (mul_pos ha hb).le⟩

/-- The strip coordinate of a point of the open square has nonpositive imaginary part exactly in
the triangle `y ≤ x`. -/
theorem stripCoord_im_nonpos_iff {z : Punctured} (hz : z ∈ inner) :
    (stripCoord z).im ≤ 0 ↔ py z ≤ px z := by
  have ha := one_add_min_pos hz
  have hb := one_sub_max_pos hz
  rw [stripCoord_im, div_nonpos_iff]
  constructor
  · rintro (h | h)
    · exact absurd h.2 (not_le.2 (mul_pos ha hb))
    · linarith [h.1]
  · intro h
    right
    exact ⟨by linarith, (mul_pos ha hb).le⟩

end SquareChart

namespace IdealRealization

open SquareChart

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### Collars of the sides -/

/-- **Collars of sides with different labels are disjoint.**  Let `ε, ε' > 0` with
`ε * ε' ≤ 1`.  A point of the collar `u (k + 2) < ε * (u k * u (k + 1))` of the side `k` of a
face `f` and a point of the collar `u' (k' + 2) < ε' * (u' k' * u' (k' + 1))` of the side `k'`
of a face `f'` are different points of the glued space when the two sides have different
labels. -/
theorem mk_ne_mk_of_collar (hs : SideLeTwo side) {f f' : F} {k k' : Fin 3}
    {u u' : idealTriangle} {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hεε' : ε * ε' ≤ 1)
    (hside : side f k ≠ side f' k')
    (h0 : 0 < (u : Fin 3 → ℝ) k) (h1 : 0 < (u : Fin 3 → ℝ) (k + 1))
    (hc : (u : Fin 3 → ℝ) (k + 2) < ε * ((u : Fin 3 → ℝ) k * (u : Fin 3 → ℝ) (k + 1)))
    (h0' : 0 < (u' : Fin 3 → ℝ) k') (h1' : 0 < (u' : Fin 3 → ℝ) (k' + 1))
    (hc' : (u' : Fin 3 → ℝ) (k' + 2) < ε' * ((u' : Fin 3 → ℝ) k' * (u' : Fin 3 → ℝ) (k' + 1))) :
    mk side f u ≠ mk side f' u' := by
  intro h
  have key : ∀ κ k : Fin 3, κ ≠ k → κ + 2 = k ∨ κ + 2 = k + 1 := by decide
  rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, rfl⟩ | ⟨κ, l, -, hs', hu, hu', -, -⟩
  · -- the same point of the same face: two different sides
    have hkk' : k ≠ k' := fun hkk' => hside (by rw [hkk'])
    have key2 : ∀ k k' : Fin 3, k ≠ k' → k' = k + 1 ∨ k = k' + 1 := by decide
    have e1 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
    have e2 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
    rcases key2 k k' hkk' with rfl | rfl
    · rw [e1, e2] at hc'
      rw [e1] at h1'
      exact idealTriangle_not_collar_add_one hε hεε' h1 hc hc'
    · rw [e1, e2] at hc
      rw [e1] at h1
      exact idealTriangle_not_collar_add_one hε' (by rwa [mul_comm]) h1' hc' hc
  · -- glued points lie on the sides `κ` and `l`, which must be `k` and `k'`
    have hu₀ : (u : Fin 3 → ℝ) (κ + 2) = 0 := hu
    have hu₀' : (u' : Fin 3 → ℝ) (l + 2) = 0 := hu'
    have hκ : κ = k := by
      by_contra hκ
      rcases key κ k hκ with h' | h'
      · rw [h'] at hu₀
        exact h0.ne' hu₀
      · rw [h'] at hu₀
        exact h1.ne' hu₀
    have hl : l = k' := by
      by_contra hl
      rcases key l k' hl with h' | h'
      · rw [h'] at hu₀'
        exact h0'.ne' hu₀'
      · rw [h'] at hu₀'
        exact h1'.ne' hu₀'
    subst hκ
    subst hl
    exact hside hs'

/-! ### The square of two faces -/

variable (side) (a : F) (k : Fin 3) (b : F) (l : Fin 3)

/-- The parametrisation of the square formed by the faces `a` and `b` of a glued space of ideal
triangles, the side `k` of `a` being glued to the side `l` of `b`: the triangle `x ≤ y` of the
plane square is laid on `a` and the triangle `y ≤ x` on `b`, the diagonal `x = y` on the common
side. -/
noncomputable def squareChart (z : Punctured) : IdealRealization side :=
  if px z ≤ py z then mk side a (upperCoord k z) else mk side b (lowerCoord l z)

variable {side a k b l}

/-- On the diagonal the two triangles are glued. -/
theorem mk_upperCoord_eq (hne : a ≠ b) (hab : side a k = side b l) {z : Punctured}
    (h : px z = py z) : mk side a (upperCoord k z) = mk side b (lowerCoord l z) := by
  refine mk_eq_mk_of_glued ⟨k, l, ?_, hab, ?_, ?_, ?_, ?_⟩
  · intro h'
    exact hne (Prod.ext_iff.1 h').1
  · show DiagonalExchange.tri k _ _ _ (k + 2) = 0
    rw [DiagonalExchange.tri_add_two, h, max_self, min_self]
    ring
  · show DiagonalExchange.tri l _ _ _ (l + 2) = 0
    rw [DiagonalExchange.tri_add_two, h, max_self, min_self]
    ring
  · show DiagonalExchange.tri l _ _ _ l = DiagonalExchange.tri k _ _ _ (k + 1)
    rw [DiagonalExchange.tri_self, DiagonalExchange.tri_add_one]
  · show DiagonalExchange.tri l _ _ _ (l + 1) = DiagonalExchange.tri k _ _ _ k
    rw [DiagonalExchange.tri_self, DiagonalExchange.tri_add_one]

/-- The parametrisation of the square on the triangle `x ≤ y`. -/
theorem squareChart_of_le {z : Punctured} (h : px z ≤ py z) :
    squareChart side a k b l z = mk side a (upperCoord k z) :=
  if_pos h

/-- The parametrisation of the square on the triangle `y ≤ x`. -/
theorem squareChart_of_ge (hne : a ≠ b) (hab : side a k = side b l) {z : Punctured}
    (h : py z ≤ px z) : squareChart side a k b l z = mk side b (lowerCoord l z) := by
  by_cases h' : px z ≤ py z
  · rw [squareChart_of_le h', mk_upperCoord_eq hne hab (le_antisymm h' h)]
  · exact if_neg h'

/-- The parametrisation of the square restricted to the triangle `x ≤ y` is the first face. -/
theorem squareChart_upper (u : idealTriangle) :
    squareChart side a k b l (upper k u) = mk side a u := by
  rw [squareChart_of_le (px_upper_le k u), upperCoord_upper]

/-- The parametrisation of the square restricted to the triangle `y ≤ x` is the second face. -/
theorem squareChart_lower (hne : a ≠ b) (hab : side a k = side b l) (u : idealTriangle) :
    squareChart side a k b l (lower l u) = mk side b u := by
  rw [squareChart_of_ge hne hab (py_lower_le l u), lowerCoord_lower]

/-- The parametrisation of the square of two faces is continuous. -/
theorem continuous_squareChart (hne : a ≠ b) (hab : side a k = side b l) :
    Continuous (squareChart side a k b l) :=
  Continuous.if_le ((continuous_mk side a).comp (continuous_upperCoord k))
    ((continuous_mk side b).comp (continuous_lowerCoord l)) continuous_px continuous_py
    fun _ h => mk_upperCoord_eq hne hab h

/-- A point of the first of two faces glued along a side, with positive coordinates at the two
ends of that side, is identified in the glued space with another point of the triangles only if
both lie on the common side and are glued there. -/
theorem eq_or_glued_of_mk_eq (hs : SideLeTwo side) {f f' : F} {k k' : Fin 3} (hf : f ≠ f')
    (hd : side f k = side f' k') {g : F} {u u' : idealTriangle}
    (h : mk side f u = mk side g u') (h0 : 0 < (u : Fin 3 → ℝ) k)
    (h1 : 0 < (u : Fin 3 → ℝ) (k + 1)) :
    (g = f ∧ u' = u) ∨ (g = f' ∧ (u : Fin 3 → ℝ) (k + 2) = 0 ∧ (u' : Fin 3 → ℝ) (k' + 2) = 0 ∧
      (u' : Fin 3 → ℝ) k' = (u : Fin 3 → ℝ) (k + 1) ∧
      (u' : Fin 3 → ℝ) (k' + 1) = (u : Fin 3 → ℝ) k) := by
  rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, rfl⟩ | ⟨κ, l, hne, hs', hu, hu', e1, e2⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have key : ∀ κ k : Fin 3, κ ≠ k → κ + 2 = k ∨ κ + 2 = k + 1 := by decide
    have hu₀ : (u : Fin 3 → ℝ) (κ + 2) = 0 := hu
    have hκ : κ = k := by
      by_contra hκ
      rcases key κ k hκ with h' | h'
      · rw [h'] at hu₀
        exact h0.ne' hu₀
      · rw [h'] at hu₀
        exact h1.ne' hu₀
    subst hκ
    rcases hs (f, κ) (f', k') (g, l) hd (hd.symm.trans hs') with h' | h' | h'
    · exact absurd (Prod.ext_iff.1 h').1 hf
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
      exact Or.inr ⟨rfl, hu₀, hu', e1, e2⟩
    · exact absurd h' hne

/-- A point of the open square has the same image as no other point of the square. -/
theorem eq_of_squareChart_eq (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    {z z' : Punctured} (hz : z ∈ SquareChart.inner)
    (h : squareChart side a k b l z = squareChart side a k b l z') : z = z' := by
  rcases exists_eq_upper_or_lower (k₁ := k) (k₂ := l) z with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
    rcases exists_eq_upper_or_lower (k₁ := k) (k₂ := l) z' with ⟨u', rfl⟩ | ⟨u', rfl⟩
  · rw [squareChart_upper, squareChart_upper] at h
    obtain ⟨h0, h1⟩ := upper_mem_inner.1 hz
    rcases eq_or_glued_of_mk_eq hs hne hab h h0 h1 with ⟨-, rfl⟩ | ⟨h', -⟩
    · rfl
    · exact absurd h' hne
  · rw [squareChart_upper, squareChart_lower hne hab] at h
    obtain ⟨h0, h1⟩ := upper_mem_inner.1 hz
    rcases eq_or_glued_of_mk_eq hs hne hab h h0 h1 with ⟨h', -⟩ | ⟨-, hu, -, e1, e2⟩
    · exact absurd h'.symm hne
    · have hsum := idealTriangle_sum u.2 k
      refine SquareChart.ext ?_ ?_
      · rw [px_upper, px_lower, e2]
        linarith
      · rw [py_upper, py_lower, e1]
        linarith
  · rw [squareChart_lower hne hab, squareChart_upper] at h
    obtain ⟨h0, h1⟩ := lower_mem_inner.1 hz
    rcases eq_or_glued_of_mk_eq hs hne.symm hab.symm h h0 h1 with ⟨h', -⟩ | ⟨-, hu, -, e1, e2⟩
    · exact absurd h' hne
    · have hsum := idealTriangle_sum u.2 l
      refine SquareChart.ext ?_ ?_
      · rw [px_upper, px_lower, e2]
        linarith
      · rw [py_upper, py_lower, e1]
        linarith
  · rw [squareChart_lower hne hab, squareChart_lower hne hab] at h
    obtain ⟨h0, h1⟩ := lower_mem_inner.1 hz
    rcases eq_or_glued_of_mk_eq hs hne.symm hab.symm h h0 h1 with ⟨-, rfl⟩ | ⟨h', -⟩
    · rfl
    · exact absurd h'.symm hne

/-- The open square of two faces meets no third face. -/
theorem eq_or_eq_of_mk_mem (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    {g : F} {u : idealTriangle}
    (h : mk side g u ∈ squareChart side a k b l '' SquareChart.inner) : g = a ∨ g = b := by
  obtain ⟨z, hz, hzu⟩ := h
  rcases exists_eq_upper_or_lower (k₁ := k) (k₂ := l) z with ⟨u₀, rfl⟩ | ⟨u₀, rfl⟩
  · rw [squareChart_upper] at hzu
    obtain ⟨h0, h1⟩ := upper_mem_inner.1 hz
    rcases eq_or_glued_of_mk_eq hs hne hab hzu h0 h1 with ⟨h', -⟩ | ⟨h', -⟩
    · exact Or.inl h'
    · exact Or.inr h'
  · rw [squareChart_lower hne hab] at hzu
    obtain ⟨h0, h1⟩ := lower_mem_inner.1 hz
    rcases eq_or_glued_of_mk_eq hs hne.symm hab.symm hzu h0 h1 with ⟨h', -⟩ | ⟨h', -⟩
    · exact Or.inr h'
    · exact Or.inl h'

/-- The parametrisation of the square of two faces maps the open subsets of the open square onto
open sets of the glued space. -/
theorem isOpen_image_squareChart (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l) {O : Set Punctured} (hO : IsOpen O) (hOi : O ⊆ SquareChart.inner) :
    IsOpen (squareChart side a k b l '' O) := by
  rw [isOpen_iff]
  intro g
  have h : {u : idealTriangle | mk side g u ∈ squareChart side a k b l '' O} =
      {u | g = a ∧ u ∈ upper k ⁻¹' O} ∪ {u | g = b ∧ u ∈ lower l ⁻¹' O} := by
    ext u
    constructor
    · rintro ⟨z, hz, hzu⟩
      have hzi := hOi hz
      rcases eq_or_eq_of_mk_mem hs hne hab ⟨z, hzi, hzu⟩ with hg | hg
      · refine Or.inl ⟨hg, ?_⟩
        have hzu' : squareChart side a k b l z = squareChart side a k b l (upper k u) := by
          rw [squareChart_upper, hzu, hg]
        show upper k u ∈ O
        rw [← eq_of_squareChart_eq hs hne hab hzi hzu']
        exact hz
      · refine Or.inr ⟨hg, ?_⟩
        have hzu' : squareChart side a k b l z = squareChart side a k b l (lower l u) := by
          rw [squareChart_lower hne hab, hzu, hg]
        show lower l u ∈ O
        rw [← eq_of_squareChart_eq hs hne hab hzi hzu']
        exact hz
    · rintro (⟨rfl, hu⟩ | ⟨rfl, hu⟩)
      · exact ⟨_, hu, squareChart_upper u⟩
      · exact ⟨_, hu, squareChart_lower hne hab u⟩
  rw [h]
  exact (SquareChart.isOpen_setOf_and _ (hO.preimage (continuous_upper k))).union
    (SquareChart.isOpen_setOf_and _ (hO.preimage (continuous_lower l)))

/-- The parametrisation of the square of two faces, restricted to the open square, is a
homeomorphism onto its image. -/
noncomputable def squareHomeomorph (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l) :
    SquareChart.inner ≃ₜ
      (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side)) :=
  (Equiv.ofBijective
    (fun z : SquareChart.inner => (⟨squareChart side a k b l z, mem_image_of_mem _ z.2⟩ :
      (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side))))
    ⟨fun z z' h => Subtype.ext
        (eq_of_squareChart_eq hs hne hab z.2 (congrArg Subtype.val h)),
      fun s => ⟨⟨s.2.choose, s.2.choose_spec.1⟩, Subtype.ext s.2.choose_spec.2⟩⟩
    ).toHomeomorphOfContinuousOpen
    (((continuous_squareChart hne hab).comp continuous_subtype_val).subtype_mk _)
    (fun O hO => by
      have h1 : IsOpen (Subtype.val '' O : Set Punctured) :=
        isOpen_inner.isOpenEmbedding_subtypeVal.isOpenMap O hO
      have h2 : IsOpen (squareChart side a k b l '' (Subtype.val '' O)) :=
        isOpen_image_squareChart hs hne hab h1 (by rintro _ ⟨z, -, rfl⟩; exact z.2)
      have h3 : (Equiv.ofBijective
          (fun z : SquareChart.inner => (⟨squareChart side a k b l z, mem_image_of_mem _ z.2⟩ :
            (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side))))
          ⟨fun z z' h => Subtype.ext
            (eq_of_squareChart_eq hs hne hab z.2 (congrArg Subtype.val h)),
            fun s => ⟨⟨s.2.choose, s.2.choose_spec.1⟩, Subtype.ext s.2.choose_spec.2⟩⟩) '' O =
          Subtype.val ⁻¹' (squareChart side a k b l '' (Subtype.val '' O)) := by
        ext s
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, ⟨z, hz, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, hs⟩
          exact ⟨z, hz, Subtype.ext hs⟩
      rw [h3]
      exact h2.preimage continuous_subtype_val)

/-! ### The strip chart -/

/-- **The strip chart** of the open square of two faces glued along a side: a homeomorphism onto
the plane which sends the common side to the real axis, the first face to the closed upper half
plane and the second to the closed lower half plane. -/
noncomputable def stripChart (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l) :
    (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side)) ≃ₜ ℂ :=
  (squareHomeomorph hs hne hab).symm.trans stripHomeomorph

/-- The strip chart at the image of a point of the open plane square is the strip coordinate of
that point. -/
theorem stripChart_squareChart (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    {z : Punctured} (hz : z ∈ SquareChart.inner) :
    stripChart hs hne hab ⟨squareChart side a k b l z, mem_image_of_mem _ hz⟩ =
      stripCoord z := by
  have h : (squareHomeomorph hs hne hab).symm
      ⟨squareChart side a k b l z, mem_image_of_mem _ hz⟩ = ⟨z, hz⟩ := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  change stripHomeomorph ((squareHomeomorph hs hne hab).symm _) = _
  rw [h]
  rfl

/-- The points of the first face with positive coordinates at the two ends of the common side
lie in the open square. -/
theorem mk_left_mem {u : idealTriangle}
    (h0 : 0 < (u : Fin 3 → ℝ) k) (h1 : 0 < (u : Fin 3 → ℝ) (k + 1)) :
    mk side a u ∈ squareChart side a k b l '' SquareChart.inner :=
  ⟨upper k u, upper_mem_inner.2 ⟨h0, h1⟩, squareChart_upper u⟩

/-- The points of the second face with positive coordinates at the two ends of the common side
lie in the open square. -/
theorem mk_right_mem (hne : a ≠ b) (hab : side a k = side b l) {u : idealTriangle}
    (h0 : 0 < (u : Fin 3 → ℝ) l) (h1 : 0 < (u : Fin 3 → ℝ) (l + 1)) :
    mk side b u ∈ squareChart side a k b l '' SquareChart.inner :=
  ⟨lower l u, lower_mem_inner.2 ⟨h0, h1⟩, squareChart_lower hne hab u⟩

/-- The points of the first face in the open square are those with positive coordinates at the
two ends of the common side. -/
theorem mk_left_mem_iff (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    {u : idealTriangle} :
    mk side a u ∈ squareChart side a k b l '' SquareChart.inner ↔
      0 < (u : Fin 3 → ℝ) k ∧ 0 < (u : Fin 3 → ℝ) (k + 1) := by
  constructor
  · rintro ⟨z, hz, hzu⟩
    have hzu' : squareChart side a k b l z = squareChart side a k b l (upper k u) := by
      rw [squareChart_upper, hzu]
    rw [eq_of_squareChart_eq hs hne hab hz hzu'] at hz
    exact upper_mem_inner.1 hz
  · rintro ⟨h0, h1⟩
    exact mk_left_mem h0 h1

/-- The points of the second face in the open square are those with positive coordinates at the
two ends of the common side. -/
theorem mk_right_mem_iff (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    {u : idealTriangle} :
    mk side b u ∈ squareChart side a k b l '' SquareChart.inner ↔
      0 < (u : Fin 3 → ℝ) l ∧ 0 < (u : Fin 3 → ℝ) (l + 1) := by
  constructor
  · rintro ⟨z, hz, hzu⟩
    have hzu' : squareChart side a k b l z = squareChart side a k b l (lower l u) := by
      rw [squareChart_lower hne hab, hzu]
    rw [eq_of_squareChart_eq hs hne hab hz hzu'] at hz
    exact lower_mem_inner.1 hz
  · rintro ⟨h0, h1⟩
    exact mk_right_mem hne hab h0 h1

/-- **The strip chart on the first face.**  At the point of the face `a` with barycentric
coordinates `u` the strip chart has real part `log (u (k + 1) / u k)` and imaginary part
`u (k + 2) / (u k * u (k + 1))`. -/
theorem stripChart_mk_left (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    {u : idealTriangle} (h0 : 0 < (u : Fin 3 → ℝ) k) (h1 : 0 < (u : Fin 3 → ℝ) (k + 1)) :
    stripChart hs hne hab ⟨mk side a u, mk_left_mem h0 h1⟩ =
      (Real.log ((u : Fin 3 → ℝ) (k + 1) / (u : Fin 3 → ℝ) k) : ℝ) +
        ((u : Fin 3 → ℝ) (k + 2) / ((u : Fin 3 → ℝ) k * (u : Fin 3 → ℝ) (k + 1)) : ℝ) *
          Complex.I := by
  rw [← stripCoord_upper k h0 h1,
    ← stripChart_squareChart hs hne hab (upper_mem_inner.2 ⟨h0, h1⟩)]
  congr 1
  exact Subtype.ext (squareChart_upper u).symm

/-- **The strip chart on the second face.**  At the point of the face `b` with barycentric
coordinates `u` the strip chart has real part `- log (u (l + 1) / u l)` and imaginary part
`- u (l + 2) / (u l * u (l + 1))`. -/
theorem stripChart_mk_right (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    {u : idealTriangle} (h0 : 0 < (u : Fin 3 → ℝ) l) (h1 : 0 < (u : Fin 3 → ℝ) (l + 1)) :
    stripChart hs hne hab ⟨mk side b u, mk_right_mem hne hab h0 h1⟩ =
      (-Real.log ((u : Fin 3 → ℝ) (l + 1) / (u : Fin 3 → ℝ) l) : ℝ) +
        (-((u : Fin 3 → ℝ) (l + 2) / ((u : Fin 3 → ℝ) l * (u : Fin 3 → ℝ) (l + 1))) : ℝ) *
          Complex.I := by
  rw [← stripCoord_lower l h0 h1,
    ← stripChart_squareChart hs hne hab (lower_mem_inner.2 ⟨h0, h1⟩)]
  congr 1
  exact Subtype.ext (squareChart_lower hne hab u).symm

/-- **The common side is the real axis.**  A point of the open square of two faces lies on
their common side exactly when its strip chart is real. -/
theorem im_stripChart_eq_zero_iff (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l)
    (x : (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side))) :
    (stripChart hs hne hab x).im = 0 ↔
      ∃ u : idealTriangle, (u : Fin 3 → ℝ) (k + 2) = 0 ∧ mk side a u = x := by
  obtain ⟨_, z, hz, rfl⟩ := x
  rw [stripChart_squareChart hs hne hab hz, stripCoord_im_eq_zero_iff hz]
  constructor
  · intro h
    refine ⟨upperCoord k z, ?_, (squareChart_of_le h.le).symm⟩
    show DiagonalExchange.tri k _ _ _ (k + 2) = 0
    rw [DiagonalExchange.tri_add_two, h, max_self, min_self]
    ring
  · rintro ⟨u, hu, hx⟩
    have hzu : squareChart side a k b l z = squareChart side a k b l (upper k u) := by
      rw [squareChart_upper]
      exact hx.symm
    have hsum := idealTriangle_sum u.2 k
    rw [eq_of_squareChart_eq hs hne hab hz hzu, px_upper, py_upper]
    linarith

/-- **The first face is the upper half plane.**  A point of the open square of two faces lies in
the first face exactly when its strip chart has nonnegative imaginary part. -/
theorem im_stripChart_nonneg_iff (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l)
    (x : (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side))) :
    0 ≤ (stripChart hs hne hab x).im ↔ (x : IdealRealization side) ∈ range (mk side a) := by
  obtain ⟨_, z, hz, rfl⟩ := x
  rw [stripChart_squareChart hs hne hab hz, stripCoord_im_nonneg_iff hz]
  constructor
  · intro h
    exact ⟨upperCoord k z, (squareChart_of_le h).symm⟩
  · rintro ⟨u, hu⟩
    have hzu : squareChart side a k b l z = squareChart side a k b l (upper k u) := by
      rw [squareChart_upper]
      exact hu.symm
    rw [eq_of_squareChart_eq hs hne hab hz hzu]
    exact px_upper_le k u

/-- **The second face is the lower half plane.**  A point of the open square of two faces lies
in the second face exactly when its strip chart has nonpositive imaginary part. -/
theorem im_stripChart_nonpos_iff (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l)
    (x : (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side))) :
    (stripChart hs hne hab x).im ≤ 0 ↔ (x : IdealRealization side) ∈ range (mk side b) := by
  obtain ⟨_, z, hz, rfl⟩ := x
  rw [stripChart_squareChart hs hne hab hz, stripCoord_im_nonpos_iff hz]
  constructor
  · intro h
    exact ⟨lowerCoord l z, (squareChart_of_ge hne hab h).symm⟩
  · rintro ⟨u, hu⟩
    have hzu : squareChart side a k b l z = squareChart side a k b l (lower l u) := by
      rw [squareChart_lower hne hab]
      exact hu.symm
    rw [eq_of_squareChart_eq hs hne hab hz hzu]
    exact py_lower_le l u

/-- **The collar of the common side is a strip.**  A point of the open square of two faces has
a strip chart of imaginary part less than `ε` in absolute value exactly when it lies in the
collar `u (k + 2) < ε * (u k * u (k + 1))` of the common side in one of the two faces. -/
theorem abs_im_stripChart_lt_iff (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l)
    (x : (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side))) (ε : ℝ) :
    |(stripChart hs hne hab x).im| < ε ↔
      (∃ u : idealTriangle, 0 < (u : Fin 3 → ℝ) k ∧ 0 < (u : Fin 3 → ℝ) (k + 1) ∧
        (u : Fin 3 → ℝ) (k + 2) < ε * ((u : Fin 3 → ℝ) k * (u : Fin 3 → ℝ) (k + 1)) ∧
        mk side a u = x) ∨
      ∃ u : idealTriangle, 0 < (u : Fin 3 → ℝ) l ∧ 0 < (u : Fin 3 → ℝ) (l + 1) ∧
        (u : Fin 3 → ℝ) (l + 2) < ε * ((u : Fin 3 → ℝ) l * (u : Fin 3 → ℝ) (l + 1)) ∧
        mk side b u = x := by
  -- the imaginary part at a point of each of the two faces
  have hleft : ∀ u : idealTriangle, ∀ h0 : 0 < (u : Fin 3 → ℝ) k,
      ∀ h1 : 0 < (u : Fin 3 → ℝ) (k + 1),
      (|(stripChart hs hne hab ⟨mk side a u, mk_left_mem h0 h1⟩).im| < ε ↔
        (u : Fin 3 → ℝ) (k + 2) < ε * ((u : Fin 3 → ℝ) k * (u : Fin 3 → ℝ) (k + 1))) := by
    intro u h0 h1
    have h2 := idealTriangle_nonneg u.2 (k + 2)
    have hpos : 0 < (u : Fin 3 → ℝ) k * (u : Fin 3 → ℝ) (k + 1) := mul_pos h0 h1
    rw [stripChart_mk_left hs hne hab h0 h1, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add,
      abs_of_nonneg (div_nonneg h2 hpos.le), div_lt_iff₀ hpos]
  have hright : ∀ u : idealTriangle, ∀ h0 : 0 < (u : Fin 3 → ℝ) l,
      ∀ h1 : 0 < (u : Fin 3 → ℝ) (l + 1),
      (|(stripChart hs hne hab ⟨mk side b u, mk_right_mem hne hab h0 h1⟩).im| < ε ↔
        (u : Fin 3 → ℝ) (l + 2) < ε * ((u : Fin 3 → ℝ) l * (u : Fin 3 → ℝ) (l + 1))) := by
    intro u h0 h1
    have h2 := idealTriangle_nonneg u.2 (l + 2)
    have hpos : 0 < (u : Fin 3 → ℝ) l * (u : Fin 3 → ℝ) (l + 1) := mul_pos h0 h1
    rw [stripChart_mk_right hs hne hab h0 h1, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add, abs_neg,
      abs_of_nonneg (div_nonneg h2 hpos.le), div_lt_iff₀ hpos]
  constructor
  · intro h
    obtain ⟨_, z, hz, rfl⟩ := x
    rcases exists_eq_upper_or_lower (k₁ := k) (k₂ := l) z with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨h0, h1⟩ := upper_mem_inner.1 hz
      have hxe : (⟨squareChart side a k b l (upper k u), mem_image_of_mem _ hz⟩ :
          (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side))) =
          ⟨mk side a u, mk_left_mem h0 h1⟩ :=
        Subtype.ext (squareChart_upper u)
      rw [hxe] at h
      exact Or.inl ⟨u, h0, h1, (hleft u h0 h1).1 h, (squareChart_upper u).symm⟩
    · obtain ⟨h0, h1⟩ := lower_mem_inner.1 hz
      have hxe : (⟨squareChart side a k b l (lower l u), mem_image_of_mem _ hz⟩ :
          (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side))) =
          ⟨mk side b u, mk_right_mem hne hab h0 h1⟩ :=
        Subtype.ext (squareChart_lower hne hab u)
      rw [hxe] at h
      exact Or.inr ⟨u, h0, h1, (hright u h0 h1).1 h, (squareChart_lower hne hab u).symm⟩
  · rintro (⟨u, h0, h1, hc, hx⟩ | ⟨u, h0, h1, hc, hx⟩)
    · have hxe : x = ⟨mk side a u, mk_left_mem h0 h1⟩ := Subtype.ext hx.symm
      rw [hxe]
      exact (hleft u h0 h1).2 hc
    · have hxe : x = ⟨mk side b u, mk_right_mem hne hab h0 h1⟩ := Subtype.ext hx.symm
      rw [hxe]
      exact (hright u h0 h1).2 hc

/-! ### Translates of the square in a covering glued from translates -/

section Translate

variable {G : Type*} [Group G] {side' : G × F → Fin 3 → E} [MulAction G (IdealRealization side')]
  {p q : G × F}

/-- **Translates of the collar of a side are disjoint.**  In a glued space of copies `(g, f)` of
triangles in which different copies of one side have different labels, a translation by `g` of
the copies that carries a point of the collar `|im| < ε` of the common side of two faces, read
in the strip chart, to a point of the same collar is trivial, when `ε ≤ 1`. -/
theorem eq_one_of_abs_im_stripChart_lt
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    (hs : SideLeTwo side') (hne : p ≠ q) (hpq : side' p k = side' q l) {ε : ℝ} (hε : ε ≤ 1)
    (x x' : (squareChart side' p k q l '' SquareChart.inner : Set (IdealRealization side')))
    (g : G) (hg : g • (x : IdealRealization side') = x')
    (hx : |(stripChart hs hne hpq x).im| < ε) (hx' : |(stripChart hs hne hpq x').im| < ε) :
    g = 1 := by
  have hε0 : 0 < ε := (abs_nonneg _).trans_lt hx
  have hεε : ε * ε ≤ 1 := by nlinarith
  by_contra hg1
  have hside : ∀ (r : G × F) (j : Fin 3), side' (g * r.1, r.2) j ≠ side' r j := fun r j h =>
    hg1 (mul_eq_right.1 (hinj (g * r.1) r.1 r.2 j h))
  rw [abs_im_stripChart_lt_iff] at hx hx'
  rcases hx with ⟨u, h0, h1, hc, hxu⟩ | ⟨u, h0, h1, hc, hxu⟩ <;>
    rcases hx' with ⟨u', h0', h1', hc', hxu'⟩ | ⟨u', h0', h1', hc', hxu'⟩
  · refine mk_ne_mk_of_collar hs hε0 hε0 hεε (hside p k) h0 h1 hc h0' h1' hc' ?_
    rw [← hmk, hxu, hg, hxu']
  · have hside' : side' (g * p.1, p.2) k ≠ side' q l := by
      rw [← hpq]
      exact hside p k
    refine mk_ne_mk_of_collar hs hε0 hε0 hεε hside' h0 h1 hc h0' h1' hc' ?_
    rw [← hmk, hxu, hg, hxu']
  · have hside' : side' (g * q.1, q.2) l ≠ side' p k := by
      rw [hpq]
      exact hside q l
    refine mk_ne_mk_of_collar hs hε0 hε0 hεε hside' h0 h1 hc h0' h1' hc' ?_
    rw [← hmk, hxu, hg, hxu']
  · refine mk_ne_mk_of_collar hs hε0 hε0 hεε (hside q l) h0 h1 hc h0' h1' hc' ?_
    rw [← hmk, hxu, hg, hxu']

/-- **Translates of a subset of the collar of a side are disjoint.**  In the situation of
`Surface.IdealRealization.eq_one_of_abs_im_stripChart_lt`, if a translate of the preimage, under
the strip chart, of a subset of the strip `|im| < 1` meets this preimage, the translation is
trivial. -/
theorem eq_one_of_smul_inter_nonempty
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    (hs : SideLeTwo side') (hne : p ≠ q) (hpq : side' p k = side' q l) {C : Set ℂ}
    (hC : ∀ w ∈ C, |w.im| < 1) (g : G)
    (h : ((g • ·) '' ((fun u : (squareChart side' p k q l '' SquareChart.inner :
        Set (IdealRealization side')) => (u : IdealRealization side')) ''
          (stripChart hs hne hpq ⁻¹' C)) ∩
      (fun u : (squareChart side' p k q l '' SquareChart.inner :
        Set (IdealRealization side')) => (u : IdealRealization side')) ''
          (stripChart hs hne hpq ⁻¹' C)).Nonempty) : g = 1 := by
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ⟨x', hx', hxx'⟩⟩ := h
  exact eq_one_of_abs_im_stripChart_lt hinj hmk hs hne hpq le_rfl x x' g hxx'.symm
    (hC _ hx) (hC _ hx')

end Translate

end IdealRealization

end Surface
