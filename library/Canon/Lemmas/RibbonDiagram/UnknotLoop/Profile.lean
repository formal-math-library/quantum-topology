/-
The shape of the closure of a vertical strand, after straightening its crossing.
-/
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.RibbonGraph.ZigzagProfile
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The shape of the closure of a vertical strand

The closure of a vertical strand meets the horizontal plane of height `z` in at most two points,
opposite to each other with respect to the vertical axis through the centre of the square. On the
strands of the loop they are `±(b z, e z)` from the axis, with `b = crossOffset`, `e = crossSide`.
Multiplying the horizontal coordinates, read as a complex number, by a suitable nonzero complex
number depending on the height carries the loop into the plane `y = 1 / 2`, and there every ray
from the point of height `5 / 8` of the axis meets it once.

## Main definitions

* `RibbonDiagramB.UnknotLoop.crossOffset`, `RibbonDiagramB.UnknotLoop.crossSide`: the offsets.
* `RibbonDiagramB.UnknotLoop.flatX c p`, `RibbonDiagramB.UnknotLoop.flatY c p`: the horizontal
  coordinates straightened in the proportion `c`.
* `RibbonDiagramB.UnknotLoop.OnLoop p`: `p` is a point of the loop.

## Main results

* `RibbonDiagramB.UnknotLoop.eq_of_flat_smul_eq`: two points of the loop on one ray are equal.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.UnknotLoop

/-! ### Profiles -/

/-- A positive smooth function of `q ≥ 0` that equals `q` from `δ` on. -/
def guard (δ q : ℝ) : ℝ :=
  q + (1 - smoothStep (δ / 2) δ q)

theorem contDiff_guard (δ : ℝ) : ContDiff ℝ ∞ (guard δ) :=
  contDiff_id.add (contDiff_const.sub (contDiff_smoothStep _ _))

theorem guard_eq {δ q : ℝ} (hδ : 0 < δ) (h : δ ≤ q) : guard δ q = q := by
  rw [guard, smoothStep_of_ge (by linarith) h]
  ring

theorem guard_pos {δ q : ℝ} (hδ : 0 < δ) (h : 0 ≤ q) : 0 < guard δ q := by
  rcases h.eq_or_lt with h | h
  · rw [guard, ← h, smoothStep_of_le (by linarith) (by linarith)]
    norm_num
  · have := smoothStep_le_one (δ / 2) δ q
    rw [guard]
    linarith

/-- The step with which the two strands of the crossing exchange their places. -/
def crossStep (z : ℝ) : ℝ :=
  smoothStep (4 / 9) (5 / 9) (8 * z - 6)

/-- The step with which the framing makes its full turn. -/
def twistStep (z : ℝ) : ℝ :=
  smoothStep (4 / 9) (5 / 9) (8 * z - 5)

/-- The first coordinate, from the axis, of the strand that crosses in front. -/
def crossOffset (z : ℝ) : ℝ :=
  (smoothStep (1 / 9) (2 / 9) (8 * z - 6) - smoothStep (7 / 9) (8 / 9) (8 * z - 6)) / 4

/-- The second coordinate, from the axis, of the strand that crosses in front. -/
def crossSide (z : ℝ) : ℝ :=
  -1 / 4 + crossStep z / 2

theorem contDiff_crossStep : ContDiff ℝ ∞ crossStep :=
  (contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_twistStep : ContDiff ℝ ∞ twistStep :=
  (contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_crossOffset : ContDiff ℝ ∞ crossOffset :=
  (((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    ((contDiff_smoothStep _ _).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const _

theorem contDiff_crossSide : ContDiff ℝ ∞ crossSide :=
  contDiff_const.add (contDiff_crossStep.div_const _)

theorem crossStep_low {z : ℝ} (h : z ≤ 3 / 4) : crossStep z = 0 :=
  smoothStep_of_le (by norm_num) (by linarith)

theorem crossStep_high {z : ℝ} (h : 31 / 36 ≤ z) : crossStep z = 1 :=
  smoothStep_of_ge (by norm_num) (by linarith)

theorem crossOffset_low {z : ℝ} (h : z ≤ 3 / 4) : crossOffset z = 0 := by
  rw [crossOffset, smoothStep_of_le (by norm_num) (by linarith),
    smoothStep_of_le (by norm_num) (by linarith)]
  norm_num

theorem crossOffset_high {z : ℝ} (h : 31 / 36 ≤ z) : crossOffset z = 0 := by
  rw [crossOffset, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_ge (by norm_num) (by linarith)]
  norm_num

theorem crossSide_low {z : ℝ} (h : z ≤ 3 / 4) : crossSide z = -1 / 4 := by
  rw [crossSide, crossStep_low h]
  norm_num

theorem crossSide_high {z : ℝ} (h : 31 / 36 ≤ z) : crossSide z = 1 / 4 := by
  rw [crossSide, crossStep_high h]
  norm_num

theorem twistStep_low {z : ℝ} (h : z ≤ 5 / 8) : twistStep z = 0 :=
  smoothStep_of_le (by norm_num) (by linarith)

theorem twistStep_high {z : ℝ} (h : 3 / 4 ≤ z) : twistStep z = 1 :=
  smoothStep_of_ge (by norm_num) (by linarith)

theorem crossOffset_mem (z : ℝ) : crossOffset z ∈ Icc (0 : ℝ) (1 / 4) := by
  have h1 := smoothStep_le_one (1 / 9) (2 / 9) (8 * z - 6)
  have h2 := smoothStep_nonneg (7 / 9) (8 / 9) (8 * z - 6)
  refine ⟨?_, by rw [crossOffset]; linarith⟩
  rw [crossOffset]
  rcases le_total (8 * z - 6) (7 / 9) with h | h
  · have := smoothStep_nonneg (1 / 9) (2 / 9) (8 * z - 6)
    rw [smoothStep_of_le (a := 7 / 9) (by norm_num) h]
    linarith
  · have := smoothStep_le_one (7 / 9) (8 / 9) (8 * z - 6)
    rw [smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith)]
    linarith

theorem crossSide_mem (z : ℝ) : crossSide z ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by
  have h1 := smoothStep_nonneg (4 / 9) (5 / 9) (8 * z - 6)
  have h2 := smoothStep_le_one (4 / 9) (5 / 9) (8 * z - 6)
  rw [crossSide, crossStep]
  constructor <;> linarith

theorem sixteenth_le_normSq (z : ℝ) : 1 / 16 ≤ crossOffset z ^ 2 + crossSide z ^ 2 := by
  rcases le_total (8 * z - 6) (4 / 9) with h | h
  · rw [show crossSide z = -1 / 4 by
      rw [crossSide, crossStep, smoothStep_of_le (by norm_num) h]; norm_num]
    nlinarith [sq_nonneg (crossOffset z)]
  · rcases le_total (8 * z - 6) (5 / 9) with h' | h'
    · rw [show crossOffset z = 1 / 4 by
        rw [crossOffset, smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith),
          smoothStep_of_le (a := 7 / 9) (by norm_num) (by linarith)]
        norm_num]
      nlinarith [sq_nonneg (crossSide z)]
    · rw [show crossSide z = 1 / 4 by
        rw [crossSide, crossStep, smoothStep_of_ge (by norm_num) h']; norm_num]
      nlinarith [sq_nonneg (crossOffset z)]

/-! ### Straightening -/

/-- The real part of the multiplier that straightens the crossing in the proportion `c`. -/
def mulRe (c z : ℝ) : ℝ :=
  (1 - c) + c * (crossOffset z / (8 * (crossOffset z ^ 2 + crossSide z ^ 2)))

/-- The imaginary part of the multiplier that straightens the crossing in the proportion `c`. -/
def mulIm (c z : ℝ) : ℝ :=
  c * (-crossSide z / (8 * (crossOffset z ^ 2 + crossSide z ^ 2)))

/-- The first horizontal coordinate from the axis, straightened in the proportion `c`. -/
def flatX (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  mulRe c p.2.2 * (p.1 - 1 / 2) - mulIm c p.2.2 * (p.2.1 - 1 / 2)

/-- The second horizontal coordinate from the axis, straightened in the proportion `c`. -/
def flatY (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  mulRe c p.2.2 * (p.2.1 - 1 / 2) + mulIm c p.2.2 * (p.1 - 1 / 2)

theorem mulRe_low {z : ℝ} (c : ℝ) (h : z ≤ 3 / 4) : mulRe c z = 1 - c := by
  simp [mulRe, crossOffset_low h]

theorem mulRe_high {z : ℝ} (c : ℝ) (h : 31 / 36 ≤ z) : mulRe c z = 1 - c := by
  simp [mulRe, crossOffset_high h]

theorem mulIm_low {z : ℝ} (c : ℝ) (h : z ≤ 3 / 4) : mulIm c z = c / 2 := by
  rw [mulIm, crossOffset_low h, crossSide_low h]
  ring

theorem mulIm_high {z : ℝ} (c : ℝ) (h : 31 / 36 ≤ z) : mulIm c z = -(c / 2) := by
  rw [mulIm, crossOffset_high h, crossSide_high h]
  ring

theorem mul_sq_pos {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    0 < mulRe c z ^ 2 + mulIm c z ^ 2 := by
  have hn := sixteenth_le_normSq z
  rcases hc.2.eq_or_lt with rfl | h
  · have e : mulRe 1 z ^ 2 + mulIm 1 z ^ 2 =
        1 / (64 * (crossOffset z ^ 2 + crossSide z ^ 2)) := by
      simp only [mulRe, mulIm]
      field_simp
      ring
    rw [e]
    positivity
  · have : 0 ≤ c * (crossOffset z / (8 * (crossOffset z ^ 2 + crossSide z ^ 2))) :=
      mul_nonneg hc.1 (div_nonneg (crossOffset_mem z).1 (by linarith))
    have h' : 0 < mulRe c z := by rw [mulRe]; linarith
    positivity

/-- The straightening is injective. -/
theorem eq_of_flat_eq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {p q : ℝ × ℝ × ℝ}
    (hX : flatX c p = flatX c q) (hY : flatY c p = flatY c q) (hz : p.2.2 = q.2.2) : p = q := by
  have hn := mul_sq_pos hc p.2.2
  simp only [flatX, flatY, ← hz] at hX hY
  refine Prod.ext ?_ (Prod.ext ?_ hz)
  · refine mul_left_cancel₀ hn.ne' ?_
    linear_combination mulRe c p.2.2 * hX + mulIm c p.2.2 * hY
  · refine mul_left_cancel₀ hn.ne' ?_
    linear_combination mulRe c p.2.2 * hY - mulIm c p.2.2 * hX

/-! ### The loop -/

/-- The point of parameter `s` of the lower arc of the loop. -/
def lowPoint (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2, (1 - arcHeight s) / 2)

/-- The point of parameter `s` of the upper arc of the loop. -/
def highPoint (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2, 7 / 8 + arcHeight s / 8)

/-- The point of height `z` of the strand of sign `ε`: upwards for `1`, downwards for `-1`. -/
def midPoint (ε z : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ε * crossOffset z, 1 / 2 + ε * crossSide z, z)

/-- The point `p` is a point of the closure of a vertical strand. -/
def OnLoop (p : ℝ × ℝ × ℝ) : Prop :=
  (∃ s ∈ Icc (0 : ℝ) 1, p = lowPoint s) ∨ (∃ s ∈ Icc (0 : ℝ) 1, p = highPoint s) ∨
    ∃ z ∈ Icc (1 / 2 : ℝ) (7 / 8), ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ p = midPoint ε z

theorem lowPoint_height {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (lowPoint s).2.2 ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  have h1 := arcHeight_nonneg hs
  have h2 := arcHeight_le_half s
  simp only [lowPoint, mem_Icc]
  constructor <;> linarith

theorem highPoint_height {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (highPoint s).2.2 ∈ Icc (7 / 8 : ℝ) (15 / 16) := by
  have h1 := arcHeight_nonneg hs
  have h2 := arcHeight_le_half s
  simp only [highPoint, mem_Icc]
  constructor <;> linarith

theorem OnLoop.mem_box {p : ℝ × ℝ × ℝ} (h : OnLoop p) :
    p.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ p.2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
      p.2.2 ∈ Icc (1 / 4 : ℝ) (15 / 16) := by
  rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, ⟨hz1, hz2⟩, ε, hε, rfl⟩
  · have := lowPoint_height hs
    have h1 := smoothStep_nonneg (1 / 3) (2 / 3) s
    have h2 := smoothStep_le_one (1 / 3) (2 / 3) s
    refine ⟨by norm_num [lowPoint], ?_, this.1, by linarith [this.2]⟩
    simp only [lowPoint, mem_Icc]
    constructor <;> linarith
  · have := highPoint_height hs
    have h1 := smoothStep_nonneg (1 / 3) (2 / 3) s
    have h2 := smoothStep_le_one (1 / 3) (2 / 3) s
    refine ⟨by norm_num [highPoint], ?_, by linarith [this.1], this.2⟩
    simp only [highPoint, mem_Icc]
    constructor <;> linarith
  · obtain ⟨hb1, hb2⟩ := crossOffset_mem z
    obtain ⟨he1, he2⟩ := crossSide_mem z
    simp only [midPoint, mem_Icc]
    rcases hε with rfl | rfl <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem flat_lowPoint {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    flatX 1 (lowPoint s) = (1 - 2 * smoothStep (1 / 3) (2 / 3) s) / 8 ∧
      flatY 1 (lowPoint s) = 0 := by
  have h : (lowPoint s).2.2 ≤ 3 / 4 := by linarith [(lowPoint_height hs).2]
  simp only [flatX, flatY, mulRe_low 1 h, mulIm_low 1 h]
  constructor <;> simp only [lowPoint] <;> ring

theorem flat_highPoint {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    flatX 1 (highPoint s) = -(1 - 2 * smoothStep (1 / 3) (2 / 3) s) / 8 ∧
      flatY 1 (highPoint s) = 0 := by
  have h : (31 : ℝ) / 36 ≤ (highPoint s).2.2 := by linarith [(highPoint_height hs).1]
  simp only [flatX, flatY, mulRe_high 1 h, mulIm_high 1 h]
  constructor <;> simp only [highPoint] <;> ring

theorem flat_midPoint (ε z : ℝ) :
    flatX 1 (midPoint ε z) = ε / 8 ∧ flatY 1 (midPoint ε z) = 0 := by
  have hn := sixteenth_le_normSq z
  simp only [flatX, flatY, mulRe, mulIm, midPoint]
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem OnLoop.flatY_one {p : ℝ × ℝ × ℝ} (h : OnLoop p) : flatY 1 p = 0 := by
  rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, -, ε, -, rfl⟩
  · exact (flat_lowPoint hs).2
  · exact (flat_highPoint hs).2
  · exact (flat_midPoint ε z).2

theorem OnLoop.abs_flatX_le {p : ℝ × ℝ × ℝ} (h : OnLoop p) : |flatX 1 p| ≤ 1 / 8 := by
  rw [abs_le]
  rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, -, ε, hε, rfl⟩
  · have h1 := smoothStep_nonneg (1 / 3) (2 / 3) s
    have h2 := smoothStep_le_one (1 / 3) (2 / 3) s
    rw [(flat_lowPoint hs).1]
    constructor <;> linarith
  · have h1 := smoothStep_nonneg (1 / 3) (2 / 3) s
    have h2 := smoothStep_le_one (1 / 3) (2 / 3) s
    rw [(flat_highPoint hs).1]
    constructor <;> linarith
  · rw [(flat_midPoint ε z).1]
    rcases hε with rfl | rfl <;> norm_num

/-- A point of the loop is at distance at least `1 / 8` from the axis of the rays. -/
theorem OnLoop.le_radius_sq {p : ℝ × ℝ × ℝ} (h : OnLoop p) :
    1 / 64 ≤ flatX 1 p ^ 2 + (p.2.2 - 5 / 8) ^ 2 := by
  rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, -, ε, hε, rfl⟩
  · have := (lowPoint_height hs).2
    nlinarith [sq_nonneg (flatX 1 (lowPoint s))]
  · have := (highPoint_height hs).1
    nlinarith [sq_nonneg (flatX 1 (highPoint s))]
  · rw [(flat_midPoint ε z).1]
    have := sq_nonneg (z - 5 / 8)
    rcases hε with rfl | rfl <;> simp only [midPoint] <;> nlinarith

/-- Along the lower half of an arc the width decreases with the depth. -/
theorem abs_le_of_arcHeight_le {s t : ℝ} (h : arcHeight s ≤ arcHeight t) :
    |1 - 2 * smoothStep (1 / 3) (2 / 3) t| ≤ |1 - 2 * smoothStep (1 / 3) (2 / 3) s| := by
  have hsym : ∀ u : ℝ, |1 - 2 * smoothStep (1 / 3) (2 / 3) (1 - u)| =
      |1 - 2 * smoothStep (1 / 3) (2 / 3) u| := by
    intro u
    rw [smoothStep_third_one_sub, ← abs_neg]
    congr 1
    ring
  wlog hs : s ≤ 1 / 2 generalizing s
  · have := this (s := 1 - s) (by rwa [arcHeight_one_sub]) (by linarith)
    rwa [hsym] at this
  wlog ht : t ≤ 1 / 2 generalizing t
  · have := this (t := 1 - t) (by rwa [arcHeight_one_sub]) (by linarith)
    rwa [hsym] at this
  have hst : s ≤ t := by
    by_contra hlt
    linarith [arcHeight_lt (lt_of_not_ge hlt) hs]
  have hm := monotone_smoothStep (show (1 : ℝ) / 3 < 2 / 3 by norm_num) hst
  have htt : smoothStep (1 / 3) (2 / 3) t ≤ 1 / 2 := by
    rcases ht.eq_or_lt with rfl | ht'
    · rw [smoothStep_half (by norm_num) (by norm_num)]
    · exact (smoothStep_third_lt_half ht').le
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

theorem width_endpoint {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : arcHeight s = 0) :
    |1 - 2 * smoothStep (1 / 3) (2 / 3) s| = 1 := by
  rcases hs.1.eq_or_lt with rfl | h1
  · rw [smoothStep_of_le (by norm_num) (by norm_num)]
    norm_num
  · rcases hs.2.eq_or_lt with rfl | h2
    · rw [smoothStep_of_ge (by norm_num) (by norm_num)]
      norm_num
    · exact absurd h (arcHeight_pos ⟨h1, h2⟩).ne'

theorem OnLoop.cases_low {p : ℝ × ℝ × ℝ} (h : OnLoop p) (hz : p.2.2 ≤ 5 / 8) :
    |flatX 1 p| = 1 / 8 ∧ 1 / 2 ≤ p.2.2 ∨
      ∃ s ∈ Icc (0 : ℝ) 1, p = lowPoint s := by
  rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, hz', ε, hε, rfl⟩
  · exact Or.inr ⟨s, hs, rfl⟩
  · linarith [(highPoint_height hs).1]
  · refine Or.inl ⟨?_, hz'.1⟩
    rw [(flat_midPoint ε z).1]
    rcases hε with rfl | rfl <;> norm_num

theorem OnLoop.cases_high {p : ℝ × ℝ × ℝ} (h : OnLoop p) (hz : 5 / 8 ≤ p.2.2) :
    |flatX 1 p| = 1 / 8 ∧ p.2.2 ≤ 7 / 8 ∨
      ∃ s ∈ Icc (0 : ℝ) 1, p = highPoint s := by
  rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, hz', ε, hε, rfl⟩
  · linarith [(lowPoint_height hs).2]
  · exact Or.inr ⟨s, hs, rfl⟩
  · refine Or.inl ⟨?_, hz'.2⟩
    rw [(flat_midPoint ε z).1]
    rcases hε with rfl | rfl <;> norm_num

/-- Below the height `5 / 8` the width of the loop does not decrease upwards. -/
theorem OnLoop.abs_flatX_le_of_le {p q : ℝ × ℝ × ℝ} (hp : OnLoop p) (hq : OnLoop q)
    (h : p.2.2 ≤ q.2.2) (hq' : q.2.2 ≤ 5 / 8) : |flatX 1 p| ≤ |flatX 1 q| := by
  rcases hq.cases_low hq' with ⟨e, -⟩ | ⟨t, ht, rfl⟩
  · rw [e]
    exact hp.abs_flatX_le
  rcases hp.cases_low (h.trans hq') with ⟨e, hz⟩ | ⟨s, hs, rfl⟩
  · have h0 : arcHeight t = 0 := by
      have := arcHeight_nonneg ht
      simp only [lowPoint] at h
      linarith
    rw [e, (flat_lowPoint ht).1, abs_div, width_endpoint ht h0]
    norm_num
  · rw [(flat_lowPoint hs).1, (flat_lowPoint ht).1, abs_div, abs_div]
    refine div_le_div_of_nonneg_right (abs_le_of_arcHeight_le ?_) (abs_nonneg _)
    simp only [lowPoint] at h
    linarith

/-- Above the height `5 / 8` the width of the loop does not increase upwards. -/
theorem OnLoop.abs_flatX_le_of_ge {p q : ℝ × ℝ × ℝ} (hp : OnLoop p) (hq : OnLoop q)
    (h : q.2.2 ≤ p.2.2) (hq' : 5 / 8 ≤ q.2.2) : |flatX 1 p| ≤ |flatX 1 q| := by
  rcases hq.cases_high hq' with ⟨e, -⟩ | ⟨t, ht, rfl⟩
  · rw [e]
    exact hp.abs_flatX_le
  rcases hp.cases_high (hq'.trans h) with ⟨e, hz⟩ | ⟨s, hs, rfl⟩
  · have h0 : arcHeight t = 0 := by
      have := arcHeight_nonneg ht
      simp only [highPoint] at h
      linarith
    rw [e, (flat_highPoint ht).1, abs_div, abs_neg, width_endpoint ht h0]
    norm_num
  · rw [(flat_highPoint hs).1, (flat_highPoint ht).1, abs_div, abs_div, abs_neg, abs_neg]
    refine div_le_div_of_nonneg_right (abs_le_of_arcHeight_le ?_) (abs_nonneg _)
    simp only [highPoint] at h
    linarith

/-- A point of the loop on the axis is the lowest or the highest point. -/
theorem OnLoop.height_of_flatX_eq_zero {p : ℝ × ℝ × ℝ} (h : OnLoop p) (h0 : flatX 1 p = 0) :
    p.2.2 = 1 / 4 ∨ p.2.2 = 15 / 16 := by
  have key : ∀ s : ℝ, smoothStep (1 / 3) (2 / 3) s = 1 / 2 → arcHeight s = 1 / 2 := by
    intro s hs
    rcases lt_trichotomy s (1 / 2) with h | h | h
    · exact absurd hs (smoothStep_third_lt_half h).ne
    · rw [h, arcHeight_half]
    · exact absurd hs (half_lt_smoothStep_third h).ne'
  rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, -, ε, hε, rfl⟩
  · rw [(flat_lowPoint hs).1] at h0
    exact Or.inl (by simp only [lowPoint]; rw [key s (by linarith)]; norm_num)
  · rw [(flat_highPoint hs).1] at h0
    exact Or.inr (by simp only [highPoint]; rw [key s (by linarith)]; norm_num)
  · rw [(flat_midPoint ε z).1] at h0
    rcases hε with rfl | rfl <;> norm_num at h0

/-- **Every ray meets the straightened loop once.** -/
theorem eq_of_flat_smul_eq {p q : ℝ × ℝ × ℝ} (hp : OnLoop p) (hq : OnLoop q) {k l : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hX : k * flatX 1 p = l * flatX 1 q)
    (hZ : k * (p.2.2 - 5 / 8) = l * (q.2.2 - 5 / 8)) : p = q := by
  suffices hz : p.2.2 = q.2.2 by
    refine eq_of_flat_eq (by simp) ?_ (hp.flatY_one.trans hq.flatY_one.symm) hz
    have habs : k * |flatX 1 p| = l * |flatX 1 q| := by
      rw [← abs_of_pos hk, ← abs_of_pos hl, ← abs_mul, ← abs_mul, hX]
    rcases eq_or_ne (p.2.2 - 5 / 8) 0 with h0 | h0
    · have h1 : |flatX 1 p| = 1 / 8 := by
        rcases hp.cases_low (by linarith) with ⟨e, -⟩ | ⟨s, hs, rfl⟩
        · exact e
        · linarith [(lowPoint_height hs).2]
      have h2 : |flatX 1 q| = 1 / 8 := by
        rcases hq.cases_low (by linarith) with ⟨e, -⟩ | ⟨s, hs, rfl⟩
        · exact e
        · linarith [(lowPoint_height hs).2]
      rw [h1, h2] at habs
      have hkl : k = l := by linarith
      rw [hkl] at hX
      exact mul_left_cancel₀ hl.ne' hX
    · have hkl : k = l := mul_right_cancel₀ h0 (by rw [hZ, ← hz])
      rw [hkl] at hX
      exact mul_left_cancel₀ hl.ne' hX
  have habs : k * |flatX 1 p| = l * |flatX 1 q| := by
    rw [← abs_of_pos hk, ← abs_of_pos hl, ← abs_mul, ← abs_mul, hX]
  rcases lt_trichotomy (p.2.2 - 5 / 8) 0 with hp' | hp' | hp'
  · have hq' : q.2.2 - 5 / 8 < 0 := by nlinarith
    wlog hle : k ≤ l generalizing p q k l
    · exact (this hq hp hl hk hX.symm hZ.symm habs.symm hq' hp' (le_of_not_ge hle)).symm
    have hpq : p.2.2 ≤ q.2.2 := by nlinarith
    have hle' := hp.abs_flatX_le_of_le hq hpq (by linarith)
    rcases (abs_nonneg (flatX 1 q)).eq_or_lt with hzero | hpos
    · have hq0 : flatX 1 q = 0 := abs_eq_zero.1 hzero.symm
      have hp0 : flatX 1 p = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      rcases hp.height_of_flatX_eq_zero hp0 with e | e <;>
        rcases hq.height_of_flatX_eq_zero hq0 with e' | e' <;> linarith
    · have : k = l := by nlinarith
      subst this
      linarith [mul_left_cancel₀ hk.ne' hZ]
  · have hq' : l * (q.2.2 - 5 / 8) = 0 := by rw [← hZ, hp', mul_zero]
    linarith [(mul_eq_zero.1 hq').resolve_left hl.ne']
  · have hq' : 0 < q.2.2 - 5 / 8 := by nlinarith
    wlog hle : k ≤ l generalizing p q k l
    · exact (this hq hp hl hk hX.symm hZ.symm habs.symm hq' hp' (le_of_not_ge hle)).symm
    have hpq : q.2.2 ≤ p.2.2 := by nlinarith
    have hle' := hp.abs_flatX_le_of_ge hq hpq (by linarith)
    rcases (abs_nonneg (flatX 1 q)).eq_or_lt with hzero | hpos
    · have hq0 : flatX 1 q = 0 := abs_eq_zero.1 hzero.symm
      have hp0 : flatX 1 p = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      rcases hp.height_of_flatX_eq_zero hp0 with e | e <;>
        rcases hq.height_of_flatX_eq_zero hq0 with e' | e' <;> linarith
    · have : k = l := by nlinarith
      subst this
      linarith [mul_left_cancel₀ hk.ne' hZ]

end RibbonDiagramB.UnknotLoop

end
