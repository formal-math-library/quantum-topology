/-
The pictures of the normal form of the two-strand twist: pairs of bands about the axis.
-/
import Canon.Lemmas.Skein.StripMove
import Canon.Lemmas.Skein.TwoStrand.Model
import Canon.Lemmas.Skein.TwoStrand.HalfTurns

/-!
# Pairs of bands about the axis in the standard ball

In the standard ball of `ℝ³`, with the first coordinate along the strands, the pictures of the
normal form of the two-strand twist consist of two bands of half-width `1/16` whose centres run
at distance `1` from the axis:

* the straight pair `Skein.TwoStrand.straightPair 1 (1/16) 3`, with the strips
  `Skein.TwoStrand.strip (sgn k) (1/16)`, `k : Fin 2`;
* `Skein.TwoStrand.rigidPair φ`: the centre of the band `k` lies at the angle
  `Skein.TwoStrand.halfTurns` (plus a half turn for the second band) about the axis, and its
  cross-section is turned by the angle `φ k`.  For `φ = halfTurns` this is the straight pair
  twisted rigidly about the axis, for `φ = 0` the flat two-braid, with horizontal cross-sections.

The file contains the dictionary between these parametrisations and the strips of
`Canon.Lemmas.Skein.StripTube`, and the strip move which carries the straight pair to the pairs
about the axis.
-/

open Set Real
open Complex (I exp)
open scoped ContDiff

noncomputable section

namespace Skein.TwoStrand

open StripTube

/-- The sign of a strand: `1` for the first, `-1` for the second. -/
def sgn (k : Fin 2) : ℝ := ![1, -1] k

/-- The sign of the first strand is `1`. -/
@[simp] theorem sgn_zero : sgn 0 = 1 := rfl

/-- The sign of the second strand is `-1`. -/
@[simp] theorem sgn_one : sgn 1 = -1 := rfl

/-- The sign of a strand has absolute value `1`. -/
theorem abs_sgn (k : Fin 2) : |sgn k| = 1 := by
  fin_cases k <;> simp [sgn]

/-- The two strands have opposite signs. -/
theorem sgn_of_ne {k k' : Fin 2} (h : k' ≠ k) : sgn k' = -sgn k := by
  fin_cases k <;> fin_cases k' <;> simp_all [sgn]

/-- The rectangle of the parameters of a band in the standard ball. -/
def rect : Set (ℝ × ℝ) := Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1

/-- A parameter lies in the rectangle when its lengthwise coordinate is at most `3` and its
transverse coordinate at most `1` in absolute value. -/
theorem mem_rect {q : ℝ × ℝ} : q ∈ rect ↔ |q.1| ≤ 3 ∧ |q.2| ≤ 1 := by
  rw [rect, mem_prod, mem_Icc, mem_Icc, abs_le, abs_le]

/-- The picture swept out by a pair of parametrised bands. -/
def pic (σ : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ k, σ k '' rect

/-- A point lies in the picture of a pair of bands when it is the value of one of the bands at a
parameter of the rectangle. -/
theorem mem_pic {σ : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ pic σ ↔ ∃ k, ∃ q ∈ rect, σ k q = p := by
  simp [pic]

/-- A pair of bands about the axis: the centre of the band `k` lies at distance `1` from the
axis at the angle `halfTurns` (plus a half turn for the second band), and its cross-section, of
half-width `1/16`, is turned by the angle `φ k`. -/
def rigidPair (φ : Fin 2 → ℝ → ℝ) (k : Fin 2) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1, sgn k * cos (halfTurns q.1) + q.2 / 16 * cos (φ k q.1),
    sgn k * sin (halfTurns q.1) + q.2 / 16 * sin (φ k q.1)]

/-- The straight pair is the picture of its two strips. -/
theorem pic_strip : pic (fun k => strip (sgn k) (1 / 16)) = straightPair 1 (1 / 16) 3 := by
  ext p
  rw [mem_pic]
  constructor
  · rintro ⟨k, q, hq, rfl⟩
    rw [mem_rect] at hq
    refine ⟨hq.1, rfl, ?_⟩
    show |(|sgn k + 1 / 16 * q.2|) - 1| ≤ 1 / 16
    have h2 := abs_le.1 hq.2
    fin_cases k
    · simp only [Fin.zero_eta, sgn_zero]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 + 1 / 16 * q.2 by linarith), abs_le]
      constructor <;> linarith
    · simp only [Fin.mk_one, sgn_one]
      rw [abs_of_nonpos (show -1 + 1 / 16 * q.2 ≤ (0 : ℝ) by linarith), abs_le]
      constructor <;> linarith
  · rintro ⟨h0, h2, h1⟩
    rcases le_or_gt 0 (p 1) with hp | hp
    · rw [abs_of_nonneg hp, abs_le] at h1
      refine ⟨0, (p 0, 16 * (p 1 - 1)), mem_rect.2 ⟨h0, ?_⟩, ?_⟩
      · rw [abs_le]
        constructor <;> linarith
      · ext i
        fin_cases i
        · rfl
        · simp [strip]
        · simp [strip, h2]
    · rw [abs_of_neg hp, abs_le] at h1
      refine ⟨1, (p 0, 16 * (p 1 + 1)), mem_rect.2 ⟨h0, ?_⟩, ?_⟩
      · rw [abs_le]
        constructor <;> linarith
      · ext i
        fin_cases i
        · rfl
        · simp [strip]
        · simp [strip, h2]

/-- The twist by `halfTurns` carries the straight strips to the bands whose cross-sections are
turned by `halfTurns`. -/
theorem axisTwist_strip (k : Fin 2) (q : ℝ × ℝ) :
    Surface.axisTwist halfTurns (strip (sgn k) (1 / 16) q) =
      rigidPair (fun _ => halfTurns) k q := by
  rw [Surface.axisTwist_apply]
  ext i
  fin_cases i
  · rfl
  · simp [rigidPair, strip]
    ring
  · simp [rigidPair, strip]
    ring

/-- The straight pair twisted by `halfTurns`, as a picture. -/
theorem axisTwist_image_straightPair :
    Surface.axisTwist halfTurns '' straightPair 1 (1 / 16) 3 =
      pic (rigidPair fun _ => halfTurns) := by
  rw [← pic_strip, pic, pic, image_iUnion]
  refine iUnion_congr fun k => ?_
  rw [image_image]
  exact image_congr fun q _ => axisTwist_strip k q

/-- The bands about the axis lie in the standard ball. -/
theorem rigidPair_mem_standardBall (φ : Fin 2 → ℝ → ℝ) (k : Fin 2) {q : ℝ × ℝ} (hq : q ∈ rect) :
    rigidPair φ k q ∈ standardBall := by
  rw [mem_rect] at hq
  have h1 : |sgn k * cos (halfTurns q.1)| ≤ 1 := by
    rw [abs_mul, abs_sgn, one_mul]
    exact abs_cos_le_one _
  have h2 : |sgn k * sin (halfTurns q.1)| ≤ 1 := by
    rw [abs_mul, abs_sgn, one_mul]
    exact abs_sin_le_one _
  have h3 : |q.2 / 16 * cos (φ k q.1)| ≤ 1 / 16 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    calc |q.2| / 16 * |cos (φ k q.1)| ≤ 1 / 16 * 1 :=
          mul_le_mul (by linarith [hq.2]) (abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 / 16 := by ring
  have h4 : |q.2 / 16 * sin (φ k q.1)| ≤ 1 / 16 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    calc |q.2| / 16 * |sin (φ k q.1)| ≤ 1 / 16 * 1 :=
          mul_le_mul (by linarith [hq.2]) (abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 / 16 := by ring
  intro i
  fin_cases i
  · exact hq.1
  · show |sgn k * cos (halfTurns q.1) + q.2 / 16 * cos (φ k q.1)| ≤ 3
    exact (abs_add_le _ _).trans (by linarith)
  · show |sgn k * sin (halfTurns q.1) + q.2 / 16 * sin (φ k q.1)| ≤ 3
    exact (abs_add_le _ _).trans (by linarith)

/-- A pair of bands about the axis lies in the standard ball. -/
theorem pic_rigidPair_subset (φ : Fin 2 → ℝ → ℝ) : pic (rigidPair φ) ⊆ standardBall := by
  intro p hp
  obtain ⟨k, q, hq, rfl⟩ := mem_pic.1 hp
  exact rigidPair_mem_standardBall φ k hq

/-- The straight pair lies in the standard ball. -/
theorem straightPair_subset_standardBall : straightPair 1 (1 / 16) 3 ⊆ standardBall := by
  rintro p ⟨h0, h2, h1⟩
  intro i
  fin_cases i
  · exact h0
  · show |p 1| ≤ 3
    have := abs_le.1 h1
    linarith
  · show |p 2| ≤ 3
    rw [h2]
    norm_num

/-! ### The dictionary with the strips of `StripTube` -/

/-- The centre lines of the straight pair, as complex cross-section coordinates. -/
def centre₀ (k : Fin 2) (_ : ℝ) : ℂ := (sgn k : ℂ)

/-- The half-width vectors of the straight pair. -/
def halfWidth (_ : Fin 2) (_ : ℝ) : ℂ := 1 / 16

/-- The centre lines of the pairs about the axis. -/
def centre (k : Fin 2) (y : ℝ) : ℂ := (sgn k : ℂ) * exp (halfTurns y * I)

/-- The centre lines of the straight pair are smooth. -/
theorem contDiff_centre₀ (k : Fin 2) : ContDiff ℝ ∞ (centre₀ k) := contDiff_const

/-- The centre lines of the pairs about the axis are smooth. -/
theorem contDiff_centre (k : Fin 2) : ContDiff ℝ ∞ (centre k) := by
  unfold centre
  exact contDiff_const.mul (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp contDiff_halfTurns).mul contDiff_const))

/-- The point of the cylinder coordinates on the cross-section of the band `k` of a pair about the
axis is the value of `rigidPair`. -/
theorem pt_centre (φ : Fin 2 → ℝ → ℝ) (k : Fin 2) (y s : ℝ) :
    pt y (centre k y + s * (exp (φ k y * I) * halfWidth k y)) = rigidPair φ k (y, s) := by
  ext i
  fin_cases i
  · rfl
  · simp [pt, centre, halfWidth, rigidPair, Complex.exp_re, Complex.exp_im, Complex.mul_re]
    ring
  · simp [pt, centre, halfWidth, rigidPair, Complex.exp_re, Complex.exp_im, Complex.mul_im]
    ring

/-- The point of the cylinder coordinates on the cross-section of the band `k` of the straight pair
is the value of the straight strip. -/
theorem pt_centre₀ (k : Fin 2) (y s : ℝ) :
    pt y (centre₀ k y + s * halfWidth k y) = strip (sgn k) (1 / 16) (y, s) := by
  ext i
  fin_cases i
  · rfl
  · simp [pt, centre₀, halfWidth, strip]
    ring
  · simp [pt, centre₀, halfWidth, strip]

/-- A strip of `StripTube` with the centre line and the turned half-width vector of a pair about
the axis, over a set of heights, is the image of a rectangle. -/
theorem strip_inter_slab (φ : Fin 2 → ℝ → ℝ) (k : Fin 2) (J : Set ℝ) :
    StripTube.strip (centre k) (fun y => exp (φ k y * I) * halfWidth k y) ∩ slab J =
      rigidPair φ k '' (J ×ˢ Icc (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨⟨s, hs, hp⟩, hJ⟩
    refine ⟨(p 0, s), ⟨hJ, abs_le.1 hs⟩, ?_⟩
    rw [← pt_centre, ← hp, pt_cx]
  · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    refine ⟨⟨s, abs_le.2 hs, ?_⟩, hy⟩
    rw [← pt_centre]
    rfl

/-- The strip of the band `k` of the straight pair over the heights `J` is the image of the straight
strip. -/
theorem strip₀_inter_slab (k : Fin 2) (J : Set ℝ) :
    StripTube.strip (centre₀ k) (halfWidth k) ∩ slab J =
      strip (sgn k) (1 / 16) '' (J ×ˢ Icc (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨⟨s, hs, hp⟩, hJ⟩
    refine ⟨(p 0, s), ⟨hJ, abs_le.1 hs⟩, ?_⟩
    rw [← pt_centre₀, ← hp, pt_cx]
  · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    refine ⟨⟨s, abs_le.2 hs, ?_⟩, hy⟩
    rw [← pt_centre₀]
    rfl

/-- The strips of the straight pair, over the heights of the standard ball. -/
theorem iUnion_strip₀_inter_slab :
    (⋃ k, StripTube.strip (centre₀ k) (halfWidth k)) ∩ slab (Icc (-3 : ℝ) 3) =
      straightPair 1 (1 / 16) 3 := by
  rw [iUnion_inter, ← pic_strip, pic]
  exact iUnion_congr fun k => strip₀_inter_slab k _

/-- The moved strips, over the heights of the standard ball, are the bands about the axis. -/
theorem iUnion_moved_inter_slab (φ : Fin 2 → ℝ → ℝ) :
    (⋃ k, IsStripMove.moved halfWidth centre φ k) ∩ slab (Icc (-3 : ℝ) 3) =
      pic (rigidPair φ) := by
  rw [iUnion_inter, pic]
  exact iUnion_congr fun k => strip_inter_slab φ k _

/-- The centre lines of the straight pair are at the distance `1` from the axis. -/
theorem norm_centre₀ (k : Fin 2) (y : ℝ) : ‖centre₀ k y‖ = 1 := by
  rw [centre₀, Complex.norm_real, Real.norm_eq_abs, abs_sgn]

/-- The centre lines of the pairs about the axis are at the distance `1` from the axis. -/
theorem norm_centre (k : Fin 2) (y : ℝ) : ‖centre k y‖ = 1 := by
  rw [centre, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sgn,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The half-width vectors of the straight pair have the length `1 / 16`. -/
theorem norm_halfWidth (k : Fin 2) (y : ℝ) : ‖halfWidth k y‖ = 1 / 16 := by
  rw [halfWidth]
  norm_num

/-- Off the two windows the centre lines of the pairs about the axis are those of the straight
pair. -/
theorem centre_of_abs_ge (k : Fin 2) {y : ℝ} (hy : 9 / 8 ≤ |y|) : centre k y = centre₀ k y := by
  have h : exp (halfTurns y * I) = 1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_halfTurns_of_abs_ge hy,
      sin_halfTurns_of_abs_ge hy]
    simp
  rw [centre, h, mul_one, centre₀]

/-- The pairs about the axis are obtained from the straight pair by a strip move over the heights
of the standard ball, in the cylinder of radius `2`. -/
theorem isStripMove_centre {φ : Fin 2 → ℝ → ℝ} (hφ : ∀ k y, 3 < |y| → exp (φ k y * I) = 1) :
    IsStripMove (Icc (-3 : ℝ) 3) 2 (1 / 2) 1 centre₀ halfWidth centre φ where
  pos := by norm_num
  lt := by norm_num
  width i y _ := by
    rw [norm_halfWidth]
    norm_num
  sep₀ i j hij y _ := by
    have h : centre₀ i y - centre₀ j y = ((2 * sgn i : ℝ) : ℂ) := by
      rw [centre₀, centre₀, sgn_of_ne hij.symm]
      push_cast
      ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sgn]
    norm_num
  inside₀ i y _ := by
    rw [norm_centre₀]
    norm_num
  ends i y hy := by
    have hy' : 3 < |y| := by
      by_contra h
      exact hy (abs_le.1 (not_lt.1 h))
    exact ⟨centre_of_abs_ge i (by linarith), hφ i y hy'⟩
  inside i y _ := by
    rw [norm_centre]
    norm_num
  sep i j hij y _ := by
    have h : centre i y - centre j y = ((2 * sgn i : ℝ) : ℂ) * exp (halfTurns y * I) := by
      rw [centre, centre, sgn_of_ne hij.symm]
      push_cast
      ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sgn,
      Complex.norm_exp_ofReal_mul_I, norm_halfWidth, norm_halfWidth]
    norm_num

/-- The cylinder of the strip move lies in the standard ball. -/
theorem cyl_subset_standardBall : cyl (Icc (-3 : ℝ) 3) 2 ⊆ standardBall := by
  rintro p ⟨h0, h1⟩
  have hre : |p 1| ≤ ‖cx p‖ := Complex.abs_re_le_norm (cx p)
  have him : |p 2| ≤ ‖cx p‖ := Complex.abs_im_le_norm (cx p)
  intro i
  fin_cases i
  · exact abs_le.2 h0
  · show |p 1| ≤ 3
    linarith
  · show |p 2| ≤ 3
    linarith

end Skein.TwoStrand
