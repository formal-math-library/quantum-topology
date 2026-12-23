/-
The complementary regions of the two arcs of the lens in the closed unit disc.
-/
import Canon.Lemmas.MarkedSurface.DiscLens
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Convex

/-!
# The regions cut off by the two arcs of the lens

In the closed unit disc the real diameter `{im x = 0}` and the circular arc
`{3 |x|² + 8 im x = 3}` through `1`, `i / 3` and `-1` (see `Canon.Lemmas.MarkedSurface.DiscLens`)
each cut the disc into two pieces: the two open half-discs, and the part below the arc, inside
the circle `3 |x|² + 8 im x = 3`, and the part above it, outside that circle.  Each piece is open
in the disc and connected, and every point of the arc is a limit of points of either piece.  A
function on the disc that is constant off the arc near every point off the arc is therefore
determined by two values.

* `MarkedSurface.isPreconnected_disc_of_starConvex`: a subset of the disc that is star-shaped in
  the plane about a point of the disc is connected.
* `MarkedSurface.isPreconnected_disc_im_pos`, `MarkedSurface.isPreconnected_disc_im_neg`: the
  open half-discs are connected.
* `MarkedSurface.isPreconnected_disc_below_circleArc`,
  `MarkedSurface.isPreconnected_disc_above_circleArc`: the two sides of the circular arc are
  connected; the side above the arc is star-shaped about `i`.
* `MarkedSurface.mem_closure_disc_im_pos`, `MarkedSurface.mem_closure_disc_im_neg`,
  `MarkedSurface.mem_closure_disc_below_circleArc`,
  `MarkedSurface.mem_closure_disc_above_circleArc`: the points of an arc are limits of points of
  either side.
-/

open Topology Metric Complex Set

namespace MarkedSurface

/-- A subset of the closed unit disc is preconnected if the corresponding subset of the plane is
star-shaped about a point of the disc that it contains. -/
theorem isPreconnected_disc_of_starConvex {A : Set ℂ} {c : ℂ} (hc : c ∈ A)
    (hcb : c ∈ closedBall (0 : ℂ) 1) (hA : StarConvex ℝ c A) :
    IsPreconnected {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ A} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have himage : Subtype.val '' {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ A} =
      closedBall (0 : ℂ) 1 ∩ A := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨hz, hzA⟩
      exact ⟨⟨z, hz⟩, hzA, rfl⟩
  rw [himage]
  exact ((((convex_closedBall (0 : ℂ) 1).starConvex hcb).inter hA).isPathConnected
    ⟨hcb, hc⟩).isConnected.isPreconnected

/-- A point `x` of the closed unit disc is a limit of points of a subset of the disc if the
points `x + t v`, for small positive `t`, lie in the disc and in the subset. -/
theorem mem_closure_disc_of_forall_add_smul {P : Set (closedBall (0 : ℂ) 1)}
    (x : closedBall (0 : ℂ) 1) (v : ℂ) {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ t : ℝ, 0 < t → t < τ → ∃ y ∈ P, (y : ℂ) = (x : ℂ) + t • v) : x ∈ closure P := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht0, htτ, htε⟩ : ∃ t : ℝ, 0 < t ∧ t < τ ∧ t * ‖v‖ < ε := by
    refine ⟨min (τ / 2) (ε / (2 * (‖v‖ + 1))), by positivity,
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hτ), ?_⟩
    have h1 : min (τ / 2) (ε / (2 * (‖v‖ + 1))) ≤ ε / (2 * (‖v‖ + 1)) := min_le_right _ _
    have h2 : ε / (2 * (‖v‖ + 1)) * ‖v‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)) h2
  obtain ⟨y, hy, hyx⟩ := h t ht0 htτ
  refine ⟨y, hy, ?_⟩
  rw [Subtype.dist_eq, dist_comm, dist_eq_norm, hyx, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht0]
  exact htε

/-! ### The two sides of the real diameter -/

/-- The open upper half of the closed unit disc is connected. -/
theorem isPreconnected_disc_im_pos :
    IsPreconnected {x : closedBall (0 : ℂ) 1 | 0 < (x : ℂ).im} := by
  refine isPreconnected_disc_of_starConvex (c := I / 2) (A := {z : ℂ | 0 < z.im}) ?_ ?_ ?_
  · show 0 < (I / 2).im
    norm_num
  · rw [mem_closedBall_zero_iff]
    norm_num
  · refine Convex.starConvex ?_ (by show 0 < (I / 2).im; norm_num)
    exact (convex_halfSpace_im_gt 0)

/-- The open lower half of the closed unit disc is connected. -/
theorem isPreconnected_disc_im_neg :
    IsPreconnected {x : closedBall (0 : ℂ) 1 | (x : ℂ).im < 0} := by
  refine isPreconnected_disc_of_starConvex (c := -I / 2) (A := {z : ℂ | z.im < 0}) ?_ ?_ ?_
  · show (-I / 2).im < 0
    norm_num
  · rw [mem_closedBall_zero_iff]
    norm_num
  · refine Convex.starConvex ?_ (by show (-I / 2).im < 0; norm_num)
    exact (convex_halfSpace_im_lt 0)

/-- The points `x + t (i / 2 - x)`, for `0 < t < 1`, of the segment from a point `x` of the
closed unit disc to `i / 2` lie in the disc. -/
private theorem norm_add_smul_sub_le {x c : ℂ} (hx : ‖x‖ ≤ 1) (hc : ‖c‖ ≤ 1) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) : ‖x + t • (c - x)‖ ≤ 1 := by
  have h1 : x + t • (c - x) = (1 - t) • x + t • c := by
    rw [smul_sub, sub_smul, one_smul]
    ring
  rw [h1]
  calc ‖(1 - t) • x + t • c‖ ≤ ‖(1 - t) • x‖ + ‖t • c‖ := norm_add_le _ _
    _ = (1 - t) * ‖x‖ + t * ‖c‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0,
        abs_of_pos (by linarith)]
    _ ≤ (1 - t) * 1 + t * 1 := by
      have h2 : 0 ≤ 1 - t := by linarith
      nlinarith
    _ = 1 := by ring

/-- Every point of the real diameter of the closed unit disc is a limit of points of the open
upper half-disc. -/
theorem mem_closure_disc_im_pos {x : closedBall (0 : ℂ) 1} (hx : (x : ℂ).im = 0) :
    x ∈ closure {y : closedBall (0 : ℂ) 1 | 0 < (y : ℂ).im} := by
  have hxn : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  refine mem_closure_disc_of_forall_add_smul x (I / 2 - (x : ℂ)) one_pos fun t ht0 ht1 => ?_
  refine ⟨⟨(x : ℂ) + t • (I / 2 - (x : ℂ)), mem_closedBall_zero_iff.2
    (norm_add_smul_sub_le hxn (by norm_num) ht0 ht1)⟩, ?_, rfl⟩
  show 0 < ((x : ℂ) + t • (I / 2 - (x : ℂ))).im
  simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, sub_im, hx]
  norm_num
  positivity

/-- Every point of the real diameter of the closed unit disc is a limit of points of the open
lower half-disc. -/
theorem mem_closure_disc_im_neg {x : closedBall (0 : ℂ) 1} (hx : (x : ℂ).im = 0) :
    x ∈ closure {y : closedBall (0 : ℂ) 1 | (y : ℂ).im < 0} := by
  have hxn : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  refine mem_closure_disc_of_forall_add_smul x (-I / 2 - (x : ℂ)) one_pos fun t ht0 ht1 => ?_
  refine ⟨⟨(x : ℂ) + t • (-I / 2 - (x : ℂ)), mem_closedBall_zero_iff.2
    (norm_add_smul_sub_le hxn (by norm_num) ht0 ht1)⟩, ?_, rfl⟩
  show ((x : ℂ) + t • (-I / 2 - (x : ℂ))).im < 0
  simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, sub_im, hx]
  norm_num
  positivity

/-! ### The two sides of the circular arc -/

/-- The part of the closed unit disc below the circular arc through `1`, `i / 3` and `-1`, that
is inside the circle `3 |x|² + 8 im x = 3`, is connected: it is convex. -/
theorem isPreconnected_disc_below_circleArc :
    IsPreconnected {x : closedBall (0 : ℂ) 1 |
      3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im < 3} := by
  refine isPreconnected_disc_of_starConvex (c := 0)
    (A := {z : ℂ | 3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im < 3}) ?_ ?_ ?_
  · show 3 * ((0 : ℂ).re ^ 2 + (0 : ℂ).im ^ 2) + 8 * (0 : ℂ).im < 3
    norm_num
  · exact mem_closedBall_self zero_le_one
  · intro z hz a b ha hb hab
    have hz' : 3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im < 3 := hz
    show 3 * ((a • (0 : ℂ) + b • z).re ^ 2 + (a • (0 : ℂ) + b • z).im ^ 2) +
      8 * (a • (0 : ℂ) + b • z).im < 3
    simp only [smul_zero, zero_add, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_zero]
    have hb1 : b ≤ 1 := by linarith
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · rw [← hb0]
      norm_num
    · -- `b (3 |z|² + 8 im z) < 3 b ≤ 3` and `b² |z|² ≤ b |z|²`
      have h1 : b * (3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im) < b * 3 :=
        mul_lt_mul_of_pos_left hz' hb0
      have h2 : 0 ≤ (1 - b) * b * (z.re ^ 2 + z.im ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) hb) (by positivity)
      nlinarith

/-- The part of the closed unit disc above the circular arc through `1`, `i / 3` and `-1`, that
is outside the circle `3 |x|² + 8 im x = 3`, is connected: it is star-shaped about `i`. -/
theorem isPreconnected_disc_above_circleArc :
    IsPreconnected {x : closedBall (0 : ℂ) 1 |
      3 < 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im} := by
  have hI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_I]
  have key : StarConvex ℝ I (closedBall (0 : ℂ) 1 ∩
      {z : ℂ | 3 < 3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im}) := by
    rintro z ⟨hzb, hz⟩ a b ha hb hab
    have hz' : 3 < 3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im := hz
    have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hzb
      have h2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) h1
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h2
    refine ⟨((convex_closedBall (0 : ℂ) 1).starConvex hI) hzb ha hb hab, ?_⟩
    show 3 < 3 * ((a • I + b • z).re ^ 2 + (a • I + b • z).im ^ 2) + 8 * (a • I + b • z).im
    simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      zero_mul, mul_zero, sub_zero, add_zero, mul_one, zero_add]
    have ha' : a = 1 - b := by linarith
    subst ha'
    have hb1 : b ≤ 1 := by linarith
    have him : z.im ≤ 1 := by nlinarith [sq_nonneg z.re, sq_nonneg (z.im - 1)]
    -- the quantity is `3 + 8 + (1 - b) ...`; it decreases along the segment from `i` to `z`
    nlinarith [mul_nonneg hb (sub_nonneg.2 hb1), mul_nonneg (mul_nonneg hb (sub_nonneg.2 hb1))
      (sub_nonneg.2 him), mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hn),
      mul_nonneg (mul_nonneg hb (sub_nonneg.2 hb1)) (sub_nonneg.2 hn), sq_nonneg z.re,
      sq_nonneg (z.im - 1)]
  have h := isPreconnected_disc_of_starConvex (c := I)
    (A := closedBall (0 : ℂ) 1 ∩ {z : ℂ | 3 < 3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im})
    ⟨hI, by show 3 < 3 * ((I : ℂ).re ^ 2 + (I : ℂ).im ^ 2) + 8 * (I : ℂ).im; norm_num⟩ hI key
  have heq : {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ closedBall (0 : ℂ) 1 ∩
      {z : ℂ | 3 < 3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im}} =
      {x : closedBall (0 : ℂ) 1 | 3 < 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im} := by
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  rwa [heq] at h

/-- Every point of the circular arc through `1`, `i / 3` and `-1` in the closed unit disc is a
limit of points of the disc below the arc: the points on the segment towards `0`. -/
theorem mem_closure_disc_below_circleArc {x : closedBall (0 : ℂ) 1}
    (hx : 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3) :
    x ∈ closure {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im < 3} := by
  have hxn : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  have hn : (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 ≤ 1 := by
    have h2 : ‖(x : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hxn
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h2
  refine mem_closure_disc_of_forall_add_smul x (0 - (x : ℂ)) one_pos fun t ht0 ht1 => ?_
  refine ⟨⟨(x : ℂ) + t • (0 - (x : ℂ)), mem_closedBall_zero_iff.2
    (norm_add_smul_sub_le hxn (by simp) ht0 ht1)⟩, ?_, rfl⟩
  show 3 * (((x : ℂ) + t • (0 - (x : ℂ))).re ^ 2 + ((x : ℂ) + t • (0 - (x : ℂ))).im ^ 2) +
    8 * ((x : ℂ) + t • (0 - (x : ℂ))).im < 3
  simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_sub, neg_re,
    neg_im, zero_mul, sub_zero, add_zero]
  -- with `s = 1 - t`: `3 s² |x|² + 8 s im x < 3`, since `3 |x|² + 8 im x = 3` and `0 < s < 1`
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 ≤ (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 := by positivity
  nlinarith [mul_pos ht0 h1, mul_nonneg (mul_pos ht0 h1).le h2]

/-- Every point of the circular arc through `1`, `i / 3` and `-1` in the closed unit disc is a
limit of points of the disc above the arc: the points on the segment towards `i`. -/
theorem mem_closure_disc_above_circleArc {x : closedBall (0 : ℂ) 1}
    (hx : 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3) :
    x ∈ closure {y : closedBall (0 : ℂ) 1 |
      3 < 3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im} := by
  have hxn : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  have hn : (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 ≤ 1 := by
    have h2 : ‖(x : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hxn
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h2
  refine mem_closure_disc_of_forall_add_smul x (I - (x : ℂ)) one_pos fun t ht0 ht1 => ?_
  refine ⟨⟨(x : ℂ) + t • (I - (x : ℂ)), mem_closedBall_zero_iff.2
    (norm_add_smul_sub_le hxn (by simp) ht0 ht1)⟩, ?_, rfl⟩
  show 3 < 3 * (((x : ℂ) + t • (I - (x : ℂ))).re ^ 2 + ((x : ℂ) + t • (I - (x : ℂ))).im ^ 2) +
    8 * ((x : ℂ) + t • (I - (x : ℂ))).im
  simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im,
    I_re, I_im, zero_mul, sub_zero, add_zero, zero_sub]
  have h1 : 0 < 1 - t := by linarith
  have him : (x : ℂ).im ≤ 1 := by nlinarith [sq_nonneg (x : ℂ).re, sq_nonneg ((x : ℂ).im - 1)]
  nlinarith [mul_pos ht0 h1, mul_nonneg (mul_pos ht0 h1).le (sub_nonneg.2 him),
    mul_nonneg (mul_pos ht0 h1).le (sub_nonneg.2 hn), sq_nonneg (x : ℂ).re,
    sq_nonneg ((x : ℂ).im - 1), mul_pos ht0 ht0]

end MarkedSurface
