/-
The zones of the two strands of the curl of the corner model, the clocks of the cells and the
flat ends of their four strands.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlModel
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerStrandTwo
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcWindow

/-!
# The zones of the two strands of the curl of the corner model

The two strands `Skein.KCF.cornerZeroOne` and `Skein.KCF.cornerZeroTwo` of the `0`-smoothing of
the new crossing of the corner model are glued (`Skein.KCF.glueSeq`) from three and from five
pieces: halves of the finger and of the sag, bands of the smoothing in the chart of the new
crossing, and bands of the smoothing of the old crossing.  Consecutive pieces agree on windows
of the lengthwise parameter, for `|s| < 2`.  This file shows that the two strands are smooth and
that each of them is, near every point of a zone, one of its pieces.

## Main statements

* `Skein.KCF.contDiff_cornerZeroOne`, `Skein.KCF.contDiff_cornerZeroTwo`: the strands are smooth.
* `Skein.KCF.cornerZeroOne_eventuallyEq_finger`, `Skein.KCF.cornerZeroOne_eventuallyEq_cross`,
  `Skein.KCF.cornerZeroOne_eventuallyEq_sag`: the three zones of the first strand.
* `Skein.KCF.cornerZeroTwo_eventuallyEq_east`, `Skein.KCF.cornerZeroTwo_eventuallyEq_sag`,
  `Skein.KCF.cornerZeroTwo_eventuallyEq_cross`, `Skein.KCF.cornerZeroTwo_eventuallyEq_finger`,
  `Skein.KCF.cornerZeroTwo_eventuallyEq_north`: the five zones of the second strand.
* `Skein.KCF.cornerZeroOne_eq_finger`, …, `Skein.KCF.cornerZeroTwo_eq_north`: the same zones,
  pointwise.
* `Skein.KCF.contDiff_cornerClock`, `Skein.KCF.cornerClock_of_le`, `Skein.KCF.cornerClock_of_ge`,
  `Skein.KCF.le_deriv_cornerClock`, `Skein.KCF.strictMono_cornerClock`,
  `Skein.KCF.cornerClock_image`: the change of clock `Skein.KCF.cornerClock lam ρ` of a strand
  of a cell is smooth, affine of slope `lam` on the two collars `t ≤ -2` and `2 ≤ t`, runs
  forward at least at the speed `lam`, and carries `[-3, 3]` onto `[-ρ, ρ]`.
* `Skein.KCF.curlArcOne_of_le`, `Skein.KCF.curlArcOne_of_ge`, `Skein.KCF.curlArcTwo_of_le`,
  `Skein.KCF.curlArcTwo_of_ge`, `Skein.KCF.curlStrandOne_of_le`, `Skein.KCF.curlStrandOne_of_ge`,
  `Skein.KCF.curlStrandTwo_of_le`, `Skein.KCF.curlStrandTwo_of_ge`: with the clocks of the cells,
  the ends of the two bands of the `∞`-smoothing and of the two strands of the `0`-smoothing of
  the corner model are the collars of the two cells.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-- The flat strip along the direction `axis 0` is `(r, t) ↦ (r, t / 4, 0)`. -/
private theorem flatEnd_axis_zero (r t : ℝ) : flatEnd (axis 0) r t = !₂[r, t / 4, 0] := by
  ext i
  fin_cases i <;> simp [flatEnd, axis]

/-! ### The pieces agree on the windows -/

/-- The bottom of the finger is the entry end of the band of the smoothing of the new crossing
which turns south. -/
private theorem finger_eq_arc_one_two {m s : ℝ} (h1 : -(23 / 4) < m) (h2 : m < -(7 / 4))
    (hs : |s| < 2) : cornerFinger ((m - 1 / 4) / 4, s) = cornerArc 1 2 (m, s) := by
  have hs' := abs_lt.1 hs
  rw [cornerFinger_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    cornerArc_of_le (Or.inl (by decide)) (by linarith), flatEnd_axis_one,
    cornerCross_of_one_le_abs_one (abs_le.2 ⟨by linarith, by linarith⟩)
      (by rw [abs_of_pos (by linarith)]; linarith)]
  ext i
  fin_cases i
  · show -(14 / 5) + (m - 1 / 4) / 4 / 20 = -(14 / 5) - (1 / 4 - m) / 80
    ring
  · show -(14 / 5) + s / 320 = -(14 / 5) + -(-s / 4) / 80
    ring
  · rfl

/-- The exit end of the band of the smoothing of the new crossing which turns south is the
bottom of the sag, run through backwards. -/
private theorem arc_one_two_eq_sag {m s : ℝ} (h1 : 7 / 4 < m) (h2 : m < 23 / 4) (hs : |s| < 2) :
    cornerArc 1 2 (m, s) = cornerSag (-(m + 1 / 4) / 4, -s) := by
  have hs' := abs_lt.1 hs
  rw [cornerSag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    cornerArc_of_ge (Or.inl (by decide)) (by linarith), flatEnd_axis_two,
    cornerCross_of_one_le_abs_zero (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)]
  ext i
  fin_cases i
  · show -(14 / 5) - -(s / 4) / 80 = -(14 / 5) - -s / 320
    ring
  · show -(14 / 5) + -(m + 1 / 4) / 80 = -(14 / 5) + -(m + 1 / 4) / 4 / 20
    ring
  · rfl

/-- The exit end of the band of the smoothing of the old crossing which turns south is the flat
end of the sag, run through backwards. -/
private theorem east_eq_sag {m s : ℝ} (h1 : -(255 / 4) < m) (h2 : m < -(31 / 4)) (hs : |s| < 2) :
    smoothingStrip (axis 0) (axis 3) ((m + 815 / 4) / 80, s) =
      cornerSag ((1 / 4 - m) / 4, -s) := by
  have hs' := abs_lt.1 hs
  have h4 : |s| / 4 < 1 / 2 := by linarith
  rw [cornerSag_of_le_abs (by rw [abs_of_pos (by linarith)]; linarith),
    smoothingStrip_of_ge_wide (Or.inr (by decide)) (by linarith), flatEnd_axis_three]
  ext i
  fin_cases i
  · show s / 4 = -(-s / 4)
    ring
  · show -((m + 815 / 4) / 80 + 1 / 4) = -(14 / 5) + (1 / 4 - m) / 4 / 20
    ring
  · rfl

/-- The bottom of the sag, run through backwards, is the entry end of the band of the smoothing
of the new crossing which turns from the east to the south. -/
private theorem sag_eq_arc_zero_three {m s : ℝ} (h1 : -(23 / 4) < m) (h2 : m < -(7 / 4))
    (hs : |s| < 2) : cornerSag ((1 / 4 - m) / 4, -s) = cornerArc 0 3 (m, s) := by
  have hs' := abs_lt.1 hs
  rw [cornerSag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    cornerArc_of_le (Or.inr (by decide)) (by linarith), flatEnd_axis_zero,
    cornerCross_of_one_le_abs_zero (by rw [abs_of_pos (by linarith)]; linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)]
  ext i
  fin_cases i
  · show -(14 / 5) - -s / 320 = -(14 / 5) - -s / 4 / 80
    ring
  · show -(14 / 5) + (1 / 4 - m) / 4 / 20 = -(14 / 5) + (1 / 4 - m) / 80
    ring
  · rfl

/-- The exit end of the band of the smoothing of the new crossing which turns from the east to
the south is the bottom of the finger. -/
private theorem arc_zero_three_eq_finger {m s : ℝ} (h1 : 7 / 4 < m) (h2 : m < 23 / 4)
    (hs : |s| < 2) : cornerArc 0 3 (m, s) = cornerFinger ((m + 1 / 4) / 4, s) := by
  have hs' := abs_lt.1 hs
  rw [cornerFinger_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    cornerArc_of_ge (Or.inr (by decide)) (by linarith), flatEnd_axis_three,
    cornerCross_of_one_le_abs_one (abs_le.2 ⟨by linarith, by linarith⟩)
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)]
  ext i
  fin_cases i
  · show -(14 / 5) - -(m + 1 / 4) / 80 = -(14 / 5) + (m + 1 / 4) / 4 / 20
    ring
  · show -(14 / 5) + s / 4 / 80 = -(14 / 5) + s / 320
    ring
  · rfl

/-- The flat end of the finger is the entry end of the band of the smoothing of the old crossing
which turns north. -/
private theorem finger_eq_north {m s : ℝ} (h1 : 31 / 4 < m) (h2 : m < 255 / 4) (hs : |s| < 2) :
    cornerFinger ((m + 1 / 4) / 4, s) =
      smoothingStrip (axis 2) (axis 1) ((m - 815 / 4) / 80, s) := by
  have hs' := abs_lt.1 hs
  have h4 : |s| / 4 < 1 / 2 := by linarith
  rw [cornerFinger_of_le_abs (by rw [abs_of_pos (by linarith)]; linarith),
    smoothingStrip_of_le_wide (Or.inr (by decide)) (by linarith), flatEnd_axis_two]
  ext i
  fin_cases i
  · show -(14 / 5) + (m + 1 / 4) / 4 / 20 = -(1 / 4 - (m - 815 / 4) / 80)
    ring
  · show s / 4 = -(-s / 4)
    ring
  · rfl

/-! ### The first strand -/

/-- Consecutive pieces of the first strand agree on the windows `(-23/4, -7/4)` and
`(7/4, 23/4)`, for `|s| < 2`. -/
private theorem isGlueData_cornerZeroOne :
    IsGlueData (fun j => [(-4 : ℝ), 3].getD j 0) (fun j => [(-3 : ℝ), 4].getD j 0)
      (fun j => [(-(23 / 4) : ℝ), 7 / 4].getD j 0) (fun j => [(-(7 / 4) : ℝ), 23 / 4].getD j 0) 2
      cornerZeroOnePiece 2 where
  lt_a j hj := by interval_cases j <;> norm_num
  a_lt_b j hj := by interval_cases j <;> norm_num
  b_lt j hj := by interval_cases j <;> norm_num
  le_succ j hj := by
    have hj' : j < 1 := by omega
    interval_cases j
    norm_num
  eqOn j hj := by
    interval_cases j
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3⟩
      exact finger_eq_arc_one_two (by simpa using h1) (by simpa using h2) (abs_lt.2 h3)
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3⟩
      exact arc_one_two_eq_sag (by simpa using h1) (by simpa using h2) (abs_lt.2 h3)

/-- The first strand `cornerZeroOne` of the `0`-smoothing of the corner model is smooth. -/
theorem contDiff_cornerZeroOne : ContDiff ℝ ∞ cornerZeroOne := by
  refine contDiff_glueSeq (n := ⊤) _ _ fun j hj => ?_
  interval_cases j
  · exact contDiff_cornerFinger.comp
      (((contDiff_fst.sub contDiff_const).div_const 4).prodMk contDiff_snd)
  · exact contDiff_cornerArc 1 2
  · exact contDiff_cornerSag.comp
      (((contDiff_fst.add contDiff_const).neg.div_const 4).prodMk contDiff_snd.neg)

/-- Before the end of the first window, the first strand is the finger. -/
theorem cornerZeroOne_eventuallyEq_finger {q : ℝ × ℝ} (hs : |q.2| < 2) (h : q.1 < -(7 / 4)) :
    cornerZeroOne =ᶠ[𝓝 q] fun p => cornerFinger ((p.1 - 1 / 4) / 4, p.2) :=
  isGlueData_cornerZeroOne.glueSeq_eventuallyEq (j := 0) (by norm_num) hs
    (fun i hi => absurd hi (by omega)) fun _ => by simpa using h

/-- Between the beginning of the first window and the end of the second one, the first strand
is the band of the smoothing of the new crossing. -/
theorem cornerZeroOne_eventuallyEq_cross {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : -(23 / 4) < q.1)
    (h2 : q.1 < 23 / 4) : cornerZeroOne =ᶠ[𝓝 q] cornerArc 1 2 :=
  isGlueData_cornerZeroOne.glueSeq_eventuallyEq (j := 1) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using h1) fun _ => by simpa using h2

/-- After the beginning of the second window, the first strand is the sag, run through
backwards. -/
theorem cornerZeroOne_eventuallyEq_sag {q : ℝ × ℝ} (hs : |q.2| < 2) (h : 7 / 4 < q.1) :
    cornerZeroOne =ᶠ[𝓝 q] fun p => cornerSag (-(p.1 + 1 / 4) / 4, -p.2) :=
  isGlueData_cornerZeroOne.glueSeq_eventuallyEq (j := 2) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 1 := by omega
      simpa using h) fun hlt => absurd hlt (by norm_num)

/-- On the open strip `|s| < 2`, at the parameters `m < -7/4` the strand `cornerZeroOne` is the
finger `cornerFinger ((m - 1/4) / 4, s)`. -/
theorem cornerZeroOne_eq_finger {q : ℝ × ℝ} (hs : |q.2| < 2) (h : q.1 < -(7 / 4)) :
    cornerZeroOne q = cornerFinger ((q.1 - 1 / 4) / 4, q.2) :=
  (cornerZeroOne_eventuallyEq_finger hs h).self_of_nhds

/-- On the open strip `|s| < 2`, at the parameters `-23/4 < m < 23/4` the strand `cornerZeroOne` is
the band `cornerArc 1 2`. -/
theorem cornerZeroOne_eq_cross {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : -(23 / 4) < q.1)
    (h2 : q.1 < 23 / 4) : cornerZeroOne q = cornerArc 1 2 q :=
  (cornerZeroOne_eventuallyEq_cross hs h1 h2).self_of_nhds

/-- On the open strip `|s| < 2`, at the parameters `7/4 < m` the strand `cornerZeroOne` is the sag
run backwards, `cornerSag (-(m + 1/4) / 4, -s)`. -/
theorem cornerZeroOne_eq_sag {q : ℝ × ℝ} (hs : |q.2| < 2) (h : 7 / 4 < q.1) :
    cornerZeroOne q = cornerSag (-(q.1 + 1 / 4) / 4, -q.2) :=
  (cornerZeroOne_eventuallyEq_sag hs h).self_of_nhds

/-! ### The second strand -/

/-- Consecutive pieces of the second strand agree on the windows `(-255/4, -31/4)`,
`(-23/4, -7/4)`, `(7/4, 23/4)` and `(31/4, 255/4)`, for `|s| < 2`. -/
private theorem isGlueData_cornerZeroTwo :
    IsGlueData (fun j => [(-60 : ℝ), -4, 3, 20].getD j 0)
      (fun j => [(-20 : ℝ), -3, 4, 60].getD j 0)
      (fun j => [(-(255 / 4) : ℝ), -(23 / 4), 7 / 4, 31 / 4].getD j 0)
      (fun j => [(-(31 / 4) : ℝ), -(7 / 4), 23 / 4, 255 / 4].getD j 0) 2
      cornerZeroTwoPiece 4 where
  lt_a j hj := by interval_cases j <;> norm_num
  a_lt_b j hj := by interval_cases j <;> norm_num
  b_lt j hj := by interval_cases j <;> norm_num
  le_succ j hj := by
    have hj' : j < 3 := by omega
    interval_cases j <;> norm_num
  eqOn j hj := by
    interval_cases j
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3⟩
      exact east_eq_sag (by simpa using h1) (by simpa using h2) (abs_lt.2 h3)
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3⟩
      exact sag_eq_arc_zero_three (by simpa using h1) (by simpa using h2) (abs_lt.2 h3)
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3⟩
      exact arc_zero_three_eq_finger (by simpa using h1) (by simpa using h2) (abs_lt.2 h3)
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3⟩
      exact finger_eq_north (by simpa using h1) (by simpa using h2) (abs_lt.2 h3)

/-- The second strand `cornerZeroTwo` of the `0`-smoothing of the corner model is smooth. -/
theorem contDiff_cornerZeroTwo : ContDiff ℝ ∞ cornerZeroTwo := by
  refine contDiff_glueSeq (n := ⊤) _ _ fun j hj => ?_
  interval_cases j
  · exact (contDiff_smoothingStrip _ _).comp
      (((contDiff_fst.add contDiff_const).div_const 80).prodMk contDiff_snd)
  · exact contDiff_cornerSag.comp
      (((contDiff_const.sub contDiff_fst).div_const 4).prodMk contDiff_snd.neg)
  · exact contDiff_cornerArc 0 3
  · exact contDiff_cornerFinger.comp
      (((contDiff_fst.add contDiff_const).div_const 4).prodMk contDiff_snd)
  · exact (contDiff_smoothingStrip _ _).comp
      (((contDiff_fst.sub contDiff_const).div_const 80).prodMk contDiff_snd)

/-- Before the end of the first window, the second strand is the band of the smoothing of the
old crossing which turns from the east to the south. -/
theorem cornerZeroTwo_eventuallyEq_east {q : ℝ × ℝ} (hs : |q.2| < 2) (h : q.1 < -(31 / 4)) :
    cornerZeroTwo =ᶠ[𝓝 q]
      fun p => smoothingStrip (axis 0) (axis 3) ((p.1 + 815 / 4) / 80, p.2) :=
  isGlueData_cornerZeroTwo.glueSeq_eventuallyEq (j := 0) (by norm_num) hs
    (fun i hi => absurd hi (by omega)) fun _ => by simpa using h

/-- Between the beginning of the first window and the end of the second one, the second strand
is the sag, run through backwards. -/
theorem cornerZeroTwo_eventuallyEq_sag {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : -(255 / 4) < q.1)
    (h2 : q.1 < -(7 / 4)) :
    cornerZeroTwo =ᶠ[𝓝 q] fun p => cornerSag ((1 / 4 - p.1) / 4, -p.2) :=
  isGlueData_cornerZeroTwo.glueSeq_eventuallyEq (j := 1) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using h1) fun _ => by simpa using h2

/-- Between the beginning of the second window and the end of the third one, the second strand
is the band of the smoothing of the new crossing. -/
theorem cornerZeroTwo_eventuallyEq_cross {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : -(23 / 4) < q.1)
    (h2 : q.1 < 23 / 4) : cornerZeroTwo =ᶠ[𝓝 q] cornerArc 0 3 :=
  isGlueData_cornerZeroTwo.glueSeq_eventuallyEq (j := 2) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 1 := by omega
      simpa using h1) fun _ => by simpa using h2

/-- Between the beginning of the third window and the end of the fourth one, the second strand
is the finger. -/
theorem cornerZeroTwo_eventuallyEq_finger {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : 7 / 4 < q.1)
    (h2 : q.1 < 255 / 4) :
    cornerZeroTwo =ᶠ[𝓝 q] fun p => cornerFinger ((p.1 + 1 / 4) / 4, p.2) :=
  isGlueData_cornerZeroTwo.glueSeq_eventuallyEq (j := 3) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 2 := by omega
      simpa using h1) fun _ => by simpa using h2

/-- After the beginning of the fourth window, the second strand is the band of the smoothing of
the old crossing which turns north. -/
theorem cornerZeroTwo_eventuallyEq_north {q : ℝ × ℝ} (hs : |q.2| < 2) (h : 31 / 4 < q.1) :
    cornerZeroTwo =ᶠ[𝓝 q]
      fun p => smoothingStrip (axis 2) (axis 1) ((p.1 - 815 / 4) / 80, p.2) :=
  isGlueData_cornerZeroTwo.glueSeq_eventuallyEq (j := 4) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 3 := by omega
      simpa using h) fun hlt => absurd hlt (by norm_num)

/-- On the open strip `|s| < 2`, at the parameters `m < -31/4` the strand `cornerZeroTwo` is the
band `smoothingStrip (axis 0) (axis 3) ((m + 815/4) / 80, s)`. -/
theorem cornerZeroTwo_eq_east {q : ℝ × ℝ} (hs : |q.2| < 2) (h : q.1 < -(31 / 4)) :
    cornerZeroTwo q = smoothingStrip (axis 0) (axis 3) ((q.1 + 815 / 4) / 80, q.2) :=
  (cornerZeroTwo_eventuallyEq_east hs h).self_of_nhds

/-- On the open strip `|s| < 2`, at the parameters `-255/4 < m < -7/4` the strand `cornerZeroTwo` is
the sag run backwards, `cornerSag ((1/4 - m) / 4, -s)`. -/
theorem cornerZeroTwo_eq_sag {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : -(255 / 4) < q.1)
    (h2 : q.1 < -(7 / 4)) : cornerZeroTwo q = cornerSag ((1 / 4 - q.1) / 4, -q.2) :=
  (cornerZeroTwo_eventuallyEq_sag hs h1 h2).self_of_nhds

/-- On the open strip `|s| < 2`, at the parameters `-23/4 < m < 23/4` the strand `cornerZeroTwo` is
the band `cornerArc 0 3`. -/
theorem cornerZeroTwo_eq_cross {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : -(23 / 4) < q.1)
    (h2 : q.1 < 23 / 4) : cornerZeroTwo q = cornerArc 0 3 q :=
  (cornerZeroTwo_eventuallyEq_cross hs h1 h2).self_of_nhds

/-- On the open strip `|s| < 2`, at the parameters `7/4 < m < 255/4` the strand `cornerZeroTwo` is
the finger `cornerFinger ((m + 1/4) / 4, s)`. -/
theorem cornerZeroTwo_eq_finger {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : 7 / 4 < q.1)
    (h2 : q.1 < 255 / 4) : cornerZeroTwo q = cornerFinger ((q.1 + 1 / 4) / 4, q.2) :=
  (cornerZeroTwo_eventuallyEq_finger hs h1 h2).self_of_nhds

/-- On the open strip `|s| < 2`, at the parameters `31/4 < m` the strand `cornerZeroTwo` is the band
`smoothingStrip (axis 2) (axis 1) ((m - 815/4) / 80, s)`. -/
theorem cornerZeroTwo_eq_north {q : ℝ × ℝ} (hs : |q.2| < 2) (h : 31 / 4 < q.1) :
    cornerZeroTwo q = smoothingStrip (axis 2) (axis 1) ((q.1 - 815 / 4) / 80, q.2) :=
  (cornerZeroTwo_eventuallyEq_north hs h).self_of_nhds

/-! ### The change of clock -/

/-- The clock `cornerClock lam ρ` is smooth. -/
theorem contDiff_cornerClock (lam ρ : ℝ) : ContDiff ℝ ∞ (cornerClock lam ρ) := by
  unfold cornerClock turnStep
  exact (contDiff_const.mul contDiff_id).add (((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (((contDiff_id.div_const 2).add contDiff_const).div_const
      2))).sub contDiff_const).mul contDiff_const)

/-- For `t ≤ -2` the clock `cornerClock lam ρ` is the affine function `-ρ + lam * (t + 3)`. -/
theorem cornerClock_of_le {lam ρ t : ℝ} (ht : t ≤ -2) :
    cornerClock lam ρ t = -ρ + lam * (t + 3) := by
  rw [cornerClock, turnStep_of_le_neg_one (by linarith)]
  ring

/-- For `2 ≤ t` the clock `cornerClock lam ρ` is the affine function `ρ - lam * (3 - t)`. -/
theorem cornerClock_of_ge {lam ρ t : ℝ} (ht : 2 ≤ t) :
    cornerClock lam ρ t = ρ - lam * (3 - t) := by
  rw [cornerClock, turnStep_of_one_le (by linarith)]
  ring

/-- The derivative of the clock. -/
private theorem hasDerivAt_cornerClock (lam ρ t : ℝ) :
    HasDerivAt (cornerClock lam ρ) (lam + deriv turnStep (t / 2) * (1 / 2) * (ρ - 3 * lam)) t := by
  have h1 : HasDerivAt (fun t : ℝ => lam * t) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have h2 : HasDerivAt (fun t : ℝ => turnStep (t / 2)) (deriv turnStep (t / 2) * (1 / 2)) t := by
    have h3 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    exact (hasDerivAt_turnStep (t / 2)).1.comp t h3
  exact h1.add (h2.mul_const (ρ - 3 * lam))

/-- The clock runs forward, at least at the speed `lam`. -/
theorem le_deriv_cornerClock {lam ρ : ℝ} (hρ : 3 * lam ≤ ρ) (t : ℝ) :
    lam ≤ deriv (cornerClock lam ρ) t := by
  rw [(hasDerivAt_cornerClock lam ρ t).deriv]
  have h := (hasDerivAt_turnStep (t / 2)).2
  have : 0 ≤ deriv turnStep (t / 2) * (1 / 2) * (ρ - 3 * lam) :=
    mul_nonneg (mul_nonneg h (by norm_num)) (by linarith)
  linarith

/-- For `0 < lam` and `3 * lam ≤ ρ` the clock `cornerClock lam ρ` is strictly increasing. -/
theorem strictMono_cornerClock {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 3 * lam ≤ ρ) :
    StrictMono (cornerClock lam ρ) :=
  strictMono_of_deriv_pos fun t => lt_of_lt_of_le hlam (le_deriv_cornerClock hρ t)

/-- For `0 < lam` and `3 * lam ≤ ρ` the clock `cornerClock lam ρ` maps `[-3, 3]` onto `[-ρ, ρ]`. -/
theorem cornerClock_image {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 3 * lam ≤ ρ) :
    cornerClock lam ρ '' Icc (-3) 3 = Icc (-ρ) ρ := by
  rw [((contDiff_cornerClock lam ρ).continuous.continuousOn).image_Icc_of_monotoneOn
    (by norm_num) ((strictMono_cornerClock hlam hρ).monotone.monotoneOn _),
    cornerClock_of_le (by norm_num), cornerClock_of_ge (by norm_num)]
  norm_num

/-! ### The flat ends of the four strands of the cells -/

/-- The ends of the four strands of the cells are the collars of the cells (`flat`). -/
theorem curlArcOne_of_le {t s : ℝ} (ht : t ≤ -2) (hs : |s| < 2) :
    curlArcOne (t, s) = !₂[-3 + (t + 3) / 20, s / 4, 0] := by
  have hs2 : |s| / 4 < 1 / 2 := by linarith
  rw [curlArcOne, cornerClock_of_le ht,
    smoothingStrip_of_le_wide (Or.inl (by decide)) (by linarith), flatEnd_axis_two]
  ext i
  fin_cases i
  · show -(1 / 4 - (-(11 / 4) + 1 / 20 * (t + 3))) = -3 + (t + 3) / 20
    ring
  · show -(-s / 4) = s / 4
    ring
  · rfl

/-- For `2 ≤ t` and `|s| < 2` the point `curlArcOne (t, s)` is `(s / 4, -3 + (3 - t) / 20, 0)`. -/
theorem curlArcOne_of_ge {t s : ℝ} (ht : 2 ≤ t) (hs : |s| < 2) :
    curlArcOne (t, s) = !₂[s / 4, -3 + (3 - t) / 20, 0] := by
  have hs2 : |s| / 4 < 1 / 2 := by linarith
  rw [curlArcOne, cornerClock_of_ge ht,
    smoothingStrip_of_ge_wide (Or.inl (by decide)) (by linarith), flatEnd_axis_three]
  ext i
  fin_cases i
  · rfl
  · show -(11 / 4 - 1 / 20 * (3 - t) + 1 / 4) = -3 + (3 - t) / 20
    ring
  · rfl

/-- If `t ≤ -2` and `|s| < 2`, then `curlArcTwo (t, s) = (3 - (t + 3) / 20, -(s / 4), 0)`. -/
theorem curlArcTwo_of_le {t s : ℝ} (ht : t ≤ -2) (hs : |s| < 2) :
    curlArcTwo (t, s) = !₂[3 - (t + 3) / 20, -(s / 4), 0] := by
  have hs2 : |s| / 4 < 1 / 2 := by linarith
  rw [curlArcTwo, cornerClock_of_le ht,
    smoothingStrip_of_le_wide (Or.inl (by decide)) (by linarith), flatEnd_axis_zero]
  ext i
  fin_cases i
  · show 1 / 4 - (-(11 / 4) + 1 / 20 * (t + 3)) = 3 - (t + 3) / 20
    ring
  · show -s / 4 = -(s / 4)
    ring
  · rfl

/-- For `2 ≤ t` and `|s| < 2` the point `curlArcTwo (t, s)` is `(-(s / 4), 3 - (3 - t) / 20, 0)`. -/
theorem curlArcTwo_of_ge {t s : ℝ} (ht : 2 ≤ t) (hs : |s| < 2) :
    curlArcTwo (t, s) = !₂[-(s / 4), 3 - (3 - t) / 20, 0] := by
  have hs2 : |s| / 4 < 1 / 2 := by linarith
  rw [curlArcTwo, cornerClock_of_ge ht,
    smoothingStrip_of_ge_wide (Or.inl (by decide)) (by linarith), flatEnd_axis_one]
  ext i
  fin_cases i
  · rfl
  · show 11 / 4 - 1 / 20 * (3 - t) + 1 / 4 = 3 - (3 - t) / 20
    ring
  · rfl

/-- If `t ≤ -2` and `|s| < 2`, then `curlStrandOne (t, s) = (-3 + (t + 3) / 20, s / 4, 0)`. -/
theorem curlStrandOne_of_le {t s : ℝ} (ht : t ≤ -2) (hs : |s| < 2) :
    curlStrandOne (t, s) = !₂[-3 + (t + 3) / 20, s / 4, 0] := by
  rw [curlStrandOne, cornerClock_of_le ht,
    cornerZeroOne_eq_finger (q := (-(63 / 4) + 4 * (t + 3), s)) hs
      (show -(63 / 4) + 4 * (t + 3) < -(7 / 4) by linarith),
    cornerFinger_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)]
  ext i
  fin_cases i
  · show -(14 / 5) + (-(63 / 4) + 4 * (t + 3) - 1 / 4) / 4 / 20 = -3 + (t + 3) / 20
    ring
  · rfl
  · rfl

/-- If `2 ≤ t` and `|s| < 2`, then `curlStrandOne (t, s) = (s / 4, -3 + (3 - t) / 20, 0)`. -/
theorem curlStrandOne_of_ge {t s : ℝ} (ht : 2 ≤ t) (hs : |s| < 2) :
    curlStrandOne (t, s) = !₂[s / 4, -3 + (3 - t) / 20, 0] := by
  rw [curlStrandOne, cornerClock_of_ge ht,
    cornerZeroOne_eq_sag (q := (63 / 4 - 4 * (3 - t), s)) hs
      (show 7 / 4 < 63 / 4 - 4 * (3 - t) by linarith),
    cornerSag_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)]
  ext i
  fin_cases i
  · show -(-s / 4) = s / 4
    ring
  · show -(14 / 5) + -(63 / 4 - 4 * (3 - t) + 1 / 4) / 4 / 20 = -3 + (3 - t) / 20
    ring
  · rfl

/-- If `t ≤ -2` and `|s| < 2`, then `curlStrandTwo (t, s) = (3 - (t + 3) / 20, -(s / 4), 0)`. -/
theorem curlStrandTwo_of_le {t s : ℝ} (ht : t ≤ -2) (hs : |s| < 2) :
    curlStrandTwo (t, s) = !₂[3 - (t + 3) / 20, -(s / 4), 0] := by
  have hs2 : |s| / 4 < 1 / 2 := by linarith
  rw [curlStrandTwo, cornerClock_of_le ht,
    cornerZeroTwo_eq_east (q := (-(1695 / 4) + 4 * (t + 3), s)) hs
      (show -(1695 / 4) + 4 * (t + 3) < -(31 / 4) by linarith),
    smoothingStrip_of_le_wide (Or.inr (by decide)) (by linarith), flatEnd_axis_zero]
  ext i
  fin_cases i
  · show 1 / 4 - (-(1695 / 4) + 4 * (t + 3) + 815 / 4) / 80 = 3 - (t + 3) / 20
    ring
  · show -s / 4 = -(s / 4)
    ring
  · rfl

/-- If `2 ≤ t` and `|s| < 2`, then `curlStrandTwo (t, s) = (-(s / 4), 3 - (3 - t) / 20, 0)`. -/
theorem curlStrandTwo_of_ge {t s : ℝ} (ht : 2 ≤ t) (hs : |s| < 2) :
    curlStrandTwo (t, s) = !₂[-(s / 4), 3 - (3 - t) / 20, 0] := by
  have hs2 : |s| / 4 < 1 / 2 := by linarith
  rw [curlStrandTwo, cornerClock_of_ge ht,
    cornerZeroTwo_eq_north (q := (1695 / 4 - 4 * (3 - t), s)) hs
      (show 31 / 4 < 1695 / 4 - 4 * (3 - t) by linarith),
    smoothingStrip_of_ge_wide (Or.inr (by decide)) (by linarith), flatEnd_axis_one]
  ext i
  fin_cases i
  · rfl
  · show (1695 / 4 - 4 * (3 - t) - 815 / 4) / 80 + 1 / 4 = 3 - (3 - t) / 20
    ring
  · rfl

end Skein.KCF
