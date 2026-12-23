/-
The lifts of the two generating curves of the punctured torus in the plumbing of two bands.
-/
import Canon.Lemmas.Skein.Punctured.CrossSqueeze
import Canon.Lemmas.Skein.Punctured.Line
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingSmooth

/-!
# The two loops of the plumbing

The plumbing of the band and the strip in the plane contains lifts of the two simple closed
curves of the punctured torus which generate its fundamental group with the core of the band:
the curve of slope `(0, 1)`, which runs along the strip, and the curve of slope `(1, 1)`, which
runs along the strip and once across the band.  This file defines one lift of each,
`Skein.TwicePuncturedDisc.Plumbing.loopY` and `Skein.TwicePuncturedDisc.Plumbing.loopX`, and
computes the coordinates of the band and of the strip along them.

Both lifts are graphs over the second coordinate of the plane.  They are slanted: along the
strip their first coordinate decreases, respectively increases, at the rate `1/(16π)`, so that
the angle of the band is strictly monotone along the part of the lift which crosses the band.

## Main definitions

* `Skein.TwicePuncturedDisc.Plumbing.loopY`, `Skein.TwicePuncturedDisc.Plumbing.loopX`: the two
  lifts.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.bandAngle_loopY`,
  `Skein.TwicePuncturedDisc.Plumbing.stripBase_loopY`: the coordinates along the first lift.
* `Skein.TwicePuncturedDisc.Plumbing.bandAngle_loopX`,
  `Skein.TwicePuncturedDisc.Plumbing.stripBase_loopX`: the coordinates along the second lift.
* `Skein.TwicePuncturedDisc.Plumbing.isPLoop_loopY`,
  `Skein.TwicePuncturedDisc.Plumbing.isPLoop_loopX`: the two lifts are lifts of simple closed
  curves of the punctured torus, of slopes `(0, 1)` and `(1, 1)`.
* `Skein.TwicePuncturedDisc.Plumbing.squeeze_loopY`,
  `Skein.TwicePuncturedDisc.Plumbing.squeeze_loopX`: the squeeze of the plane onto the cross fixes
  the two lifts.
* `Skein.TwicePuncturedDisc.Plumbing.planeMap_loopX`: the image of the second lift is the mirror
  image of the image of the first.
* `Skein.TwicePuncturedDisc.Plumbing.planeHeight_loopY`,
  `Skein.TwicePuncturedDisc.Plumbing.planeHeight_loopX_nonneg`: the heights along the two lifts.
-/

open Real
open scoped ContDiff Real Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

open Skein.Punctured

/-! ### The signed distances of opposite numbers -/

/-- The signed distance to the nearest integer is odd, away from the half-integers. -/
theorem offInt_neg {x : ℝ} (h : |offInt x| < 1 / 2) : offInt (-x) = -offInt x := by
  have h' := abs_lt.1 h
  unfold offInt at h'
  have h1 : |-x - ((-round x : ℤ) : ℝ)| < 1 / 2 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith [h'.1, h'.2]
  rw [offInt_of_abs_lt h1, offInt]
  push_cast
  ring

/-- The signed distance to the nearest half-integer is odd, away from the integers. -/
theorem offHalf_neg {x : ℝ} (h : |offHalf x| < 1 / 2) : offHalf (-x) = -offHalf x := by
  have h' := abs_lt.1 h
  unfold offHalf offInt at h'
  have h1 : |-x - (((-round (x - 1 / 2) - 1 : ℤ) : ℝ) + 1 / 2)| < 1 / 2 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith [h'.1, h'.2]
  rw [offHalf_of_abs_lt h1, offHalf, offInt]
  push_cast
  ring

/-- Away from the core of the band, the number `1/2 - shear ν - ν`, where `ν` is the signed
distance of `s` to the nearest half-integer, is the opposite of the signed distance of `s` to the
nearest integer. -/
theorem half_sub_shear_sub_offHalf {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    1 / 2 - shear (offHalf s) - offHalf s = -offInt s := by
  have h2 := abs_le.1 (abs_offHalf_le s)
  rcases le_abs.1 h with hν | hν
  · rw [shear_of_ge hν, offInt_of_offHalf_pos (by linarith)]
    ring
  · rw [shear_of_le (by linarith)]
    rcases h2.1.lt_or_eq with h' | h'
    · rw [offInt_of_offHalf_neg (by linarith) h']
      ring
    · have h3 := abs_offInt_add_abs_offHalf s
      rw [← h', abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
      have h4 : offInt s = 0 := abs_eq_zero.1 (by linarith)
      rw [h4, ← h']
      ring

/-- The same with the opposite sign of `ν`: away from the core of the band, the number
`1/2 - shear (-ν) + ν` is the signed distance of `s` to the nearest integer. -/
theorem half_sub_shear_neg_add_offHalf {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    1 / 2 - shear (-offHalf s) + offHalf s = offInt s := by
  have h2 := abs_le.1 (abs_offHalf_le s)
  rcases le_abs.1 h with hν | hν
  · rw [shear_of_le (by linarith), offInt_of_offHalf_pos (by linarith)]
    ring
  · rw [shear_of_ge (by linarith)]
    rcases h2.1.lt_or_eq with h' | h'
    · rw [offInt_of_offHalf_neg (by linarith) h']
      ring
    · have h3 := abs_offInt_add_abs_offHalf s
      rw [← h', abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
      have h4 : offInt s = 0 := abs_eq_zero.1 (by linarith)
      rw [h4, ← h']
      ring

/-- The number `1/2 - shear ν - ν` is at most `51/100` in absolute value. -/
theorem abs_half_sub_shear_sub_offHalf_le (s : ℝ) :
    |1 / 2 - shear (offHalf s) - offHalf s| ≤ 51 / 100 := by
  by_cases h : 1 / 100 ≤ |offHalf s|
  · rw [half_sub_shear_sub_offHalf h, abs_neg]
    exact (abs_offInt_le s).trans (by norm_num)
  · have h1 := abs_lt.1 (not_le.1 h)
    have h2 := shear_nonneg (offHalf s)
    have h3 := shear_le_one (offHalf s)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]

/-- The number `1/2 - shear (-ν) + ν` is at most `51/100` in absolute value. -/
theorem abs_half_sub_shear_neg_add_offHalf_le (s : ℝ) :
    |1 / 2 - shear (-offHalf s) + offHalf s| ≤ 51 / 100 := by
  by_cases h : 1 / 100 ≤ |offHalf s|
  · rw [half_sub_shear_neg_add_offHalf h]
    exact (abs_offInt_le s).trans (by norm_num)
  · have h1 := abs_lt.1 (not_le.1 h)
    have h2 := shear_nonneg (-offHalf s)
    have h3 := shear_le_one (-offHalf s)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]

/-- A number of absolute value at most `51/100`, divided by `16π`, has absolute value less than
`1/90`. -/
theorem abs_div_sixteen_pi_lt {x : ℝ} (h : |x| ≤ 51 / 100) : |1 / (16 * π) * x| < 1 / 90 := by
  have h1 : (0 : ℝ) < 1 / (16 * π) := by positivity
  have h2 : 1 / (16 * π) < 1 / 48 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [pi_gt_three]
  rw [abs_mul, abs_of_pos h1]
  nlinarith [abs_nonneg x]

/-! ### The lift of the curve of slope `(0, 1)` -/

/-- The lift of the curve of slope `(0, 1)` of the punctured torus in the plumbing: the graph
`u = 1/2 + (1/2 - shear ν - ν)/(16π)` over the second coordinate `v = s`, where `ν` is the signed
distance of `s` to the nearest half-integer.  It runs along the strip about `u = 1/2`, slanted to
the left. -/
def loopY (s : ℝ) : ℝ × ℝ :=
  (1 / 2 + 1 / (16 * π) * (1 / 2 - shear (offHalf s) - offHalf s), s)

@[simp]
theorem loopY_snd (s : ℝ) : (loopY s).2 = s := rfl

theorem loopY_fst (s : ℝ) :
    (loopY s).1 = 1 / 2 + 1 / (16 * π) * (1 / 2 - shear (offHalf s) - offHalf s) := rfl

/-- Away from the core of the band, the first lift is the line
`u = 1/2 - w/(16π)`, where `w` is the signed distance of `v` to the nearest integer. -/
theorem loopY_fst_of_le {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    (loopY s).1 = 1 / 2 - 1 / (16 * π) * offInt s := by
  rw [loopY_fst, half_sub_shear_sub_offHalf h]
  ring

/-- The first lift stays at distance less than `1/90` from the line `u = 1/2`. -/
theorem abs_loopY_fst_sub_lt (s : ℝ) : |(loopY s).1 - 1 / 2| < 1 / 90 := by
  rw [loopY_fst, add_sub_cancel_left]
  exact abs_div_sixteen_pi_lt (abs_half_sub_shear_sub_offHalf_le s)

/-- The signed distance of the first coordinate of the first lift to the nearest
half-integer. -/
theorem offHalf_loopY_fst (s : ℝ) :
    offHalf (loopY s).1 = 1 / (16 * π) * (1 / 2 - shear (offHalf s) - offHalf s) := by
  have h := abs_loopY_fst_sub_lt s
  rw [offHalf_of_abs_lt (k := 0) (by rw [Int.cast_zero, zero_add]; linarith), loopY_fst]
  simp

/-- The first lift is a lift of a curve of slope `(0, 1)`. -/
theorem loopY_add_one (s : ℝ) : loopY (s + 1) = loopY s + (0, 1) := by
  have h : offHalf (s + 1) = offHalf s := by
    simpa using offHalf_add_intCast s 1
  ext
  · simp [loopY, h]
  · simp [loopY]

/-- The first lift lies in the strip. -/
theorem loopY_mem_strip (s : ℝ) : loopY s ∈ strip := by
  rw [mem_strip, offHalf_loopY_fst]
  exact (abs_div_sixteen_pi_lt (abs_half_sub_shear_sub_offHalf_le s)).trans (by norm_num)

/-- The first lift is on the band exactly at the parameters at distance less than `1/4` from a
half-integer. -/
theorem loopY_mem_band_iff {s : ℝ} : loopY s ∈ band ↔ |offHalf s| < 1 / 4 := Iff.rfl

/-- **The angle of the band along the first lift**: `2/5 + 1/16 - ν/8 + (π - 1/8) shear ν`, where
`ν` is the signed distance of the parameter to the nearest half-integer. -/
theorem bandAngle_loopY (s : ℝ) :
    bandAngle (loopY s) =
      2 / 5 + 1 / 16 - offHalf s / 8 + (π - 1 / 8) * shear (offHalf s) := by
  rw [bandAngle, loopY_fst, loopY_snd]
  field_simp
  ring

/-- The transverse coordinate of the band along the first lift. -/
theorem bandMu_loopY (s : ℝ) :
    bandMu (loopY s) =
      sin (2 / 5 + 1 / 16 - offHalf s / 8 + (π - 1 / 8) * shear (offHalf s)) +
        1 / 40 * sin (π * offHalf s) := by
  rw [bandMu, bandAngle_loopY, loopY_snd]

/-- **The angle at which the strip leaves the band, along the first lift**: `2/5 - w/8`, where
`w` is the signed distance of the parameter to the nearest integer. -/
theorem stripBase_loopY {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    stripBase (loopY s) = 2 / 5 - offInt s / 8 := by
  rw [stripBase, offHalf_loopY_fst, half_sub_shear_sub_offHalf h]
  field_simp
  ring

/-- The angle of the strip along the first lift. -/
theorem stripAngle_loopY {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    stripAngle (loopY s) = -((2 / 5 - offInt s / 8) * turn (sin (π * offInt s))) := by
  rw [stripAngle, stripBase_loopY h, loopY_snd]

/-- The transverse coordinate of the strip along the first lift. -/
theorem stripMu_loopY {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    stripMu (loopY s) = sin (2 / 5 - offInt s / 8) + 1 / 40 * cos (π * offInt s) := by
  rw [stripMu, stripBase_loopY h, loopY_snd]

/-! ### The lift of the curve of slope `(1, 1)` -/

/-- The lift of the curve of slope `(1, 1)` of the punctured torus in the plumbing: a graph over
the second coordinate `v = s` which runs along the strips, slanted to the right, and steps from
one strip to the next across the band.  Here `ν` is the signed distance of `s` to the nearest
half-integer, so that `s + 1/2 - ν` is an integer. -/
def loopX (s : ℝ) : ℝ × ℝ :=
  (s + 1 / 2 - offHalf s + 1 / (16 * π) * (1 / 2 - shear (-offHalf s) + offHalf s) +
    (shear (-offHalf s) - shear (offHalf s)) / 2, s)

@[simp]
theorem loopX_snd (s : ℝ) : (loopX s).2 = s := rfl

theorem loopX_fst (s : ℝ) :
    (loopX s).1 = s + 1 / 2 - offHalf s +
      1 / (16 * π) * (1 / 2 - shear (-offHalf s) + offHalf s) +
        (shear (-offHalf s) - shear (offHalf s)) / 2 := rfl

/-- Away from the core of the band, the second lift is the line `u = k + 1/2 + w/(16π)`, where
`k` is the integer nearest to `v` and `w` is the signed distance of `v` to it. -/
theorem loopX_fst_of_le {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    (loopX s).1 = s - offInt s + 1 / 2 + 1 / (16 * π) * offInt s := by
  have h2 := abs_le.1 (abs_offHalf_le s)
  rw [loopX_fst, half_sub_shear_neg_add_offHalf h]
  rcases le_abs.1 h with hν | hν
  · rw [shear_of_le (by linarith), shear_of_ge hν, offInt_of_offHalf_pos (by linarith)]
    ring
  · rw [shear_of_ge (by linarith), shear_of_le (by linarith)]
    rcases h2.1.lt_or_eq with h' | h'
    · rw [offInt_of_offHalf_neg (by linarith) h']
      ring
    · have h3 := abs_offInt_add_abs_offHalf s
      rw [← h', abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
      have h4 : offInt s = 0 := abs_eq_zero.1 (by linarith)
      rw [h4, ← h']
      ring

/-- The signed distance of the first coordinate of the second lift to the nearest half-integer,
away from the core of the band. -/
theorem offHalf_loopX_fst {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    offHalf (loopX s).1 = 1 / (16 * π) * offInt s := by
  have h1 := abs_div_sixteen_pi_lt ((abs_offInt_le s).trans (by norm_num))
  rw [loopX_fst_of_le h, offHalf_of_abs_lt (k := round s)]
  · rw [offInt]
    ring
  · rw [offInt] at h1 ⊢
    have e : s - (s - round s) + 1 / 2 + 1 / (16 * π) * (s - round s) - ((round s : ℝ) + 1 / 2) =
        1 / (16 * π) * (s - round s) := by ring
    rw [e]
    exact h1.trans (by norm_num)

/-- The second lift is a lift of a curve of slope `(1, 1)`. -/
theorem loopX_add_one (s : ℝ) : loopX (s + 1) = loopX s + (1, 1) := by
  have h : offHalf (s + 1) = offHalf s := by
    simpa using offHalf_add_intCast s 1
  ext
  · simp only [loopX, h, Prod.fst_add]
    ring
  · simp [loopX]

/-- The second lift is on the band exactly at the parameters at distance less than `1/4` from a
half-integer. -/
theorem loopX_mem_band_iff {s : ℝ} : loopX s ∈ band ↔ |offHalf s| < 1 / 4 := Iff.rfl

/-- Off the band, the second lift lies in the strip. -/
theorem loopX_mem_strip {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) : loopX s ∈ strip := by
  rw [mem_strip, offHalf_loopX_fst h]
  exact (abs_div_sixteen_pi_lt ((abs_offInt_le s).trans (by norm_num))).trans (by norm_num)

/-- **The angle of the band along the second lift**: the angle
`2/5 + 1/16 + ν/8 + (π - 1/8) shear (-ν)` of the first lift at the opposite parameter, plus half
a turn and a whole number of turns. -/
theorem bandAngle_loopX (s : ℝ) :
    bandAngle (loopX s) =
      2 / 5 + 1 / 16 + offHalf s / 8 + (π - 1 / 8) * shear (-offHalf s) + π +
        round (s - 1 / 2) * (2 * π) := by
  have e : s + 1 / 2 - offHalf s = round (s - 1 / 2) + 1 := by
    rw [offHalf, offInt]
    ring
  rw [bandAngle, loopX_fst, loopX_snd, e]
  field_simp
  ring

/-- The transverse coordinate of the band along the second lift is the opposite of that of the
first lift at the opposite parameter. -/
theorem bandMu_loopX (s : ℝ) :
    bandMu (loopX s) =
      -(sin (2 / 5 + 1 / 16 + offHalf s / 8 + (π - 1 / 8) * shear (-offHalf s)) +
        1 / 40 * sin (π * -offHalf s)) := by
  rw [bandMu, bandAngle_loopX, loopX_snd, sin_add_int_mul_two_pi, sin_add_pi, mul_neg, sin_neg]
  ring

/-- **The angle at which the strip leaves the band, along the second lift**: `2/5 + w/8`, where
`w` is the signed distance of the parameter to the nearest integer. -/
theorem stripBase_loopX {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    stripBase (loopX s) = 2 / 5 + offInt s / 8 := by
  rw [stripBase, offHalf_loopX_fst h]
  field_simp
  ring

/-- The angle of the strip along the second lift. -/
theorem stripAngle_loopX {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    stripAngle (loopX s) = -((2 / 5 + offInt s / 8) * turn (sin (π * offInt s))) := by
  rw [stripAngle, stripBase_loopX h, loopX_snd]

/-- The transverse coordinate of the strip along the second lift. -/
theorem stripMu_loopX {s : ℝ} (h : 1 / 100 ≤ |offHalf s|) :
    stripMu (loopX s) = sin (2 / 5 + offInt s / 8) + 1 / 40 * cos (π * offInt s) := by
  rw [stripMu, stripBase_loopX h, loopX_snd]

/-! ### Smoothness -/

/-- Near a parameter at distance at least `1/4` from the half-integers, the parameters are at
distance at least `1/100` from the half-integers. -/
theorem eventually_le_abs_offHalf_of_le {s : ℝ} (h : 1 / 4 ≤ |offHalf s|) :
    ∀ᶠ t in 𝓝 s, 1 / 100 ≤ |offHalf t| := by
  have h0 := abs_offInt_add_abs_offHalf s
  have h1 : |offInt s| < 49 / 100 := by linarith
  have h2 : ∀ᶠ t in 𝓝 s, |offInt t| < 49 / 100 :=
    ((contDiffAt_offInt (h1.trans (by norm_num))).continuousAt.abs).eventually_lt
      continuousAt_const h1
  filter_upwards [h2] with t ht
  have h3 := abs_offInt_add_abs_offHalf t
  linarith

/-- The first lift is smooth. -/
theorem contDiff_loopY : ContDiff ℝ ∞ loopY := by
  have h : ContDiff ℝ ∞ fun s : ℝ => 1 / 2 - shear (offHalf s) - offHalf s := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : |offHalf s| < 1 / 4
    · have h1 := contDiffAt_offHalf (hs.trans (by norm_num))
      exact (contDiffAt_const.sub (contDiff_shear.contDiffAt.comp s h1)).sub h1
    · have h0 := abs_offInt_add_abs_offHalf s
      have h1 : |offInt s| < 1 / 2 := by linarith [not_lt.1 hs]
      refine (contDiffAt_offInt h1).neg.congr_of_eventuallyEq ?_
      filter_upwards [eventually_le_abs_offHalf_of_le (not_lt.1 hs)] with t ht
      exact half_sub_shear_sub_offHalf ht
  exact (contDiff_const.add (contDiff_const.mul h)).prodMk contDiff_id

/-- The second lift is smooth. -/
theorem contDiff_loopX : ContDiff ℝ ∞ loopX := by
  have h : ContDiff ℝ ∞ fun s : ℝ => (loopX s).1 := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : |offHalf s| < 1 / 4
    · have h1 := contDiffAt_offHalf (hs.trans (by norm_num))
      have h2 : ContDiffAt ℝ ∞ (fun s => shear (-offHalf s)) s :=
        contDiff_shear.contDiffAt.comp s h1.neg
      have h3 : ContDiffAt ℝ ∞ (fun s => shear (offHalf s)) s :=
        contDiff_shear.contDiffAt.comp s h1
      exact (((contDiffAt_id.add contDiffAt_const).sub h1).add
        (contDiffAt_const.mul ((contDiffAt_const.sub h2).add h1))).add
          ((h2.sub h3).div_const 2)
    · have h0 := abs_offInt_add_abs_offHalf s
      have h1 : |offInt s| < 1 / 2 := by linarith [not_lt.1 hs]
      have h2 := contDiffAt_offInt h1
      have h3 : ContDiffAt ℝ ∞ (fun t => t - offInt t + 1 / 2 + 1 / (16 * π) * offInt t) s :=
        ((contDiffAt_id.sub h2).add contDiffAt_const).add (contDiffAt_const.mul h2)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [eventually_le_abs_offHalf_of_le (not_lt.1 hs)] with t ht
      exact loopX_fst_of_le ht
  exact h.prodMk contDiff_id

/-! ### The two lifts in the cross, the band and the strip -/

/-- The first lift lies in the cross of half-width `1/76`. -/
theorem loopY_mem_cross (s : ℝ) : loopY s ∈ cross (1 / 76) := by
  refine mem_cross_iff_exists.2 (Or.inl ⟨0, ?_⟩)
  have h := abs_loopY_fst_sub_lt s
  rw [Int.cast_zero, zero_add]
  exact h.trans (by norm_num)

/-- The second lift lies in the cross of half-width `1/76`. -/
theorem loopX_mem_cross (s : ℝ) : loopX s ∈ cross (1 / 76) := by
  by_cases h : 1 / 100 ≤ |offHalf s|
  · refine mem_cross_iff_exists.2 (Or.inl ⟨round s, ?_⟩)
    have h1 := abs_div_sixteen_pi_lt ((abs_offInt_le s).trans (by norm_num))
    rw [loopX_fst_of_le h]
    have e : s - offInt s + 1 / 2 + 1 / (16 * π) * offInt s - ((round s : ℝ) + 1 / 2) =
        1 / (16 * π) * offInt s := by
      rw [offInt]
      ring
    rw [e]
    exact h1.trans (by norm_num)
  · refine mem_cross_iff_exists.2 (Or.inr ⟨round (s - 1 / 2), ?_⟩)
    have e : (loopX s).2 - ((round (s - 1 / 2) : ℝ) + 1 / 2) = offHalf s := by
      rw [loopX_snd, offHalf, offInt]
      ring
    rw [e]
    exact (not_le.1 h).trans (by norm_num)

/-- The squeeze of the plane onto the cross fixes the first lift. -/
theorem squeeze_loopY (s : ℝ) : squeeze (5 / 76) (loopY s) = loopY s :=
  squeeze_eq_self (by norm_num) (by norm_num) (by
    have h := loopY_mem_cross s
    norm_num at h ⊢
    exact h)

/-- The squeeze of the plane onto the cross fixes the second lift. -/
theorem squeeze_loopX (s : ℝ) : squeeze (5 / 76) (loopX s) = loopX s :=
  squeeze_eq_self (by norm_num) (by norm_num) (by
    have h := loopX_mem_cross s
    norm_num at h ⊢
    exact h)

/-- The first lift lies in the union of the band and the strip. -/
theorem loopY_mem (s : ℝ) : loopY s ∈ band ∪ strip :=
  Or.inr (loopY_mem_strip s)

/-- The second lift lies in the union of the band and the strip. -/
theorem loopX_mem (s : ℝ) : loopX s ∈ band ∪ strip := by
  by_cases h : |offHalf s| < 1 / 4
  · exact Or.inl h
  · exact Or.inr (loopX_mem_strip (le_trans (by norm_num) (not_lt.1 h)))

/-! ### The two lifts are lifts of simple closed curves -/

/-- A smooth graph over the second coordinate which advances by an integer vector in one turn
and avoids the lattice is the lift of a simple closed curve of the punctured torus. -/
theorem isPLoop_of_snd {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : ContDiff ℝ ∞ c)
    (hper : ∀ s, c (s + 1) = c s + ((w.1 : ℝ), (w.2 : ℝ))) (hsnd : ∀ s, (c s).2 = s)
    (hoff : ∀ s, c s ∉ Skein.Punctured.lattice) : IsPLoop c w := by
  refine ⟨hc, hper, fun s h0 => ?_, hoff, fun s s' h => ?_⟩
  · have h1 : HasDerivAt c (deriv c s) s := (hc.differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun t => (c t).2) (deriv c s).2 s := h1.snd
    have h3 : HasDerivAt (fun t => (c t).2) 1 s := by
      simp only [hsnd]
      exact hasDerivAt_id s
    have h4 := h2.unique h3
    rw [h0] at h4
    simp at h4
  · obtain ⟨m, n, hmn⟩ := mem_lattice_iff_exists_eq_mk.1 h
    have e : s - s' = n := by simpa [hsnd] using congrArg Prod.snd hmn
    refine ⟨-n, ?_⟩
    push_cast
    linarith

/-- The first lift is the lift of a simple closed curve of slope `(0, 1)`. -/
theorem isPLoop_loopY : IsPLoop loopY (0, 1) :=
  isPLoop_of_snd contDiff_loopY (fun s => by simpa using loopY_add_one s) loopY_snd
    fun s => not_mem_lattice_of_mem_cross (by norm_num) (loopY_mem_cross s)

/-- The second lift is the lift of a simple closed curve of slope `(1, 1)`. -/
theorem isPLoop_loopX : IsPLoop loopX (1, 1) :=
  isPLoop_of_snd contDiff_loopX (fun s => by simpa using loopX_add_one s) loopX_snd
    fun s => not_mem_lattice_of_mem_cross (by norm_num) (loopX_mem_cross s)

/-! ### The mirror -/

/-- The first coordinate of the fold is odd in the angle. -/
theorem foldX_neg_angle (μ ϑ : ℝ) : foldX μ (-ϑ) = -foldX μ ϑ := by
  simp [foldX, nrm]
  ring

/-- The second coordinate of the fold is even in the angle. -/
theorem foldY_neg_angle (μ ϑ : ℝ) : foldY μ (-ϑ) = foldY μ ϑ := by
  simp [foldY, nrm]

/-- The distance to the nearest half-integer is even. -/
theorem abs_offHalf_neg (x : ℝ) : |offHalf (-x)| = |offHalf x| := by
  by_cases h : |offHalf x| < 1 / 2
  · rw [offHalf_neg h, abs_neg]
  · have h1 : |offHalf x| = 1 / 2 := le_antisymm (abs_offHalf_le x) (not_lt.1 h)
    have h2 := abs_offInt_add_abs_offHalf x
    have h3 : offInt x = 0 := abs_eq_zero.1 (by linarith)
    have h4 : offInt (-x) = 0 := by
      rw [offInt_neg (by rw [h3]; norm_num), h3, neg_zero]
    have h5 := abs_offInt_add_abs_offHalf (-x)
    rw [h4, abs_zero] at h5
    linarith

/-- **The second lift is the mirror image of the first.**  The image of the second lift under
the map of the plane is the image of the first lift, run backwards and reflected in the vertical
axis. -/
theorem planeMap_loopX (s : ℝ) :
    planeMap (loopX s) = !₂[-planeMap (loopY (-s)) 0, planeMap (loopY (-s)) 1] := by
  by_cases hs : |offHalf s| < 1 / 4
  · have hX : loopX s ∈ band := hs
    have hY : loopY (-s) ∈ band := by
      rw [loopY_mem_band_iff, abs_offHalf_neg]
      exact hs
    have hn : offHalf (-s) = -offHalf s := offHalf_neg (hs.trans (by norm_num))
    have hμ : bandMu (loopX s) = -bandMu (loopY (-s)) := by
      rw [bandMu_loopX, bandMu_loopY, hn]
      congr 3
      ring
    have hϑ : bandAngle (loopX s) =
        bandAngle (loopY (-s)) + π + round (s - 1 / 2) * (2 * π) := by
      rw [bandAngle_loopX, bandAngle_loopY, hn]
      ring
    rw [planeMap_of_mem_band hX, planeMap_of_mem_band hY, hμ, hϑ, foldX_add_int_mul_two_pi,
      foldY_add_int_mul_two_pi, foldX_add_pi_neg, foldY_add_pi_neg]
    rfl
  · have hX : loopX s ∉ band := hs
    have hY : loopY (-s) ∉ band := by
      rw [loopY_mem_band_iff, abs_offHalf_neg]
      exact hs
    have h1 : 1 / 100 ≤ |offHalf s| := le_trans (by norm_num) (not_lt.1 hs)
    have h2 : 1 / 100 ≤ |offHalf (-s)| := by rwa [abs_offHalf_neg]
    have h0 := abs_offInt_add_abs_offHalf s
    have hn : offInt (-s) = -offInt s := offInt_neg (by linarith [not_lt.1 hs])
    have hμ : stripMu (loopX s) = stripMu (loopY (-s)) := by
      rw [stripMu_loopX h1, stripMu_loopY h2, hn, mul_neg, cos_neg]
      congr 3
      ring
    have hϑ : stripAngle (loopX s) = -stripAngle (loopY (-s)) := by
      rw [stripAngle_loopX h1, stripAngle_loopY h2, hn, mul_neg, sin_neg, turn_neg]
      ring
    rw [planeMap_of_notMem_band hX, planeMap_of_notMem_band hY, hμ, hϑ, foldX_neg_angle,
      foldY_neg_angle]
    rfl

/-! ### The heights -/

/-- The angle of the band along the first lift lies between `43/100` and `π + 37/100`. -/
theorem bandAngle_loopY_mem {s : ℝ} (hs : |offHalf s| < 1 / 4) :
    43 / 100 ≤ bandAngle (loopY s) ∧ bandAngle (loopY s) ≤ π + 37 / 100 := by
  have h := abs_lt.1 hs
  have h1 := shear_nonneg (offHalf s)
  have h2 := shear_le_one (offHalf s)
  have h3 : 0 < π - 1 / 8 := by linarith [pi_gt_three]
  rw [bandAngle_loopY]
  constructor <;> nlinarith [h.1, h.2]

/-- **The height vanishes along the first lift.** -/
theorem planeHeight_loopY (s : ℝ) : planeHeight (loopY s) = 0 := by
  by_cases hs : |offHalf s| < 1 / 4
  · rw [planeHeight_of_mem_band hs]
    refine lift_of_cos_le ?_
    obtain ⟨h1, h2⟩ := bandAngle_loopY_mem hs
    rcases le_total (bandAngle (loopY s)) π with h | h
    · have h3 : cos (bandAngle (loopY s)) ≤ cos (43 / 100) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) h h1
      have h4 := abs_le.1 (Real.cos_bound (x := 43 / 100) (by rw [abs_of_pos] <;> norm_num))
      have h5 : |(43 / 100 : ℝ)| = 43 / 100 := abs_of_pos (by norm_num)
      rw [h5] at h4
      norm_num at h4
      linarith [h4.2]
    · have h3 : cos (bandAngle (loopY s)) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [pi_pos])
          (by linarith [pi_gt_three])
      linarith
  · exact planeHeight_of_notMem_band hs

/-- The height is nonnegative along the second lift. -/
theorem planeHeight_loopX_nonneg (s : ℝ) : 0 ≤ planeHeight (loopX s) := by
  by_cases hs : loopX s ∈ band
  · rw [planeHeight_of_mem_band hs]
    exact lift_nonneg _
  · rw [planeHeight_of_notMem_band hs]

/-! ### The images of the two lifts -/

/-- The image of the first lift under the map of the plane is a smooth curve. -/
theorem contDiff_planeMap_loopY : ContDiff ℝ ∞ fun s => planeMap (loopY s) :=
  contDiff_iff_contDiffAt.2 fun s =>
    (contDiffAt_planeMap (loopY_mem s)).comp s contDiff_loopY.contDiffAt

/-- The image of the second lift under the map of the plane is a smooth curve. -/
theorem contDiff_planeMap_loopX : ContDiff ℝ ∞ fun s => planeMap (loopX s) :=
  contDiff_iff_contDiffAt.2 fun s =>
    (contDiffAt_planeMap (loopX_mem s)).comp s contDiff_loopX.contDiffAt

/-- The image of the first lift under the map of the plane is a closed curve. -/
theorem planeMap_loopY_add_one (s : ℝ) : planeMap (loopY (s + 1)) = planeMap (loopY s) := by
  rw [loopY_add_one]
  simpa using planeMap_add (loopY s) 0 1

/-- The image of the second lift under the map of the plane is a closed curve. -/
theorem planeMap_loopX_add_one (s : ℝ) : planeMap (loopX (s + 1)) = planeMap (loopX s) := by
  rw [loopX_add_one]
  simpa using planeMap_add (loopX s) 1 1

/-- The height along the second lift is smooth. -/
theorem contDiff_planeHeight_loopX : ContDiff ℝ ∞ fun s => planeHeight (loopX s) :=
  contDiff_iff_contDiffAt.2 fun s =>
    (contDiffAt_planeHeight (loopX_mem s)).comp s contDiff_loopX.contDiffAt

/-- The height along the second lift has period `1`. -/
theorem planeHeight_loopX_add_one (s : ℝ) :
    planeHeight (loopX (s + 1)) = planeHeight (loopX s) := by
  rw [loopX_add_one]
  simpa using planeHeight_add (loopX s) 1 1

end Skein.TwicePuncturedDisc.Plumbing
