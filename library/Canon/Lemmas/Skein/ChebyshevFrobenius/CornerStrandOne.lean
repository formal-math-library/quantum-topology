/-
The first strand of the infinity-smoothing of the corner model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerPieces
import Canon.Lemmas.Skein.ChebyshevFrobenius.GlueStrip

/-!
# The first strand of the `∞`-smoothing of the corner model

The `∞`-smoothing of the new crossing of the corner model of the finger move
(`Skein.KCF.cornerSmoothing inftySmoothing`) consists of two strands.  This file describes the
one which enters the cube on the western arm of the flat cross and leaves it on the eastern arm,
as a single smooth strip `Skein.KCF.cornerStrandOne` of the plane of the parameters `(m, s)`:

* first the western arm and the first half of the finger, down to the first half of its bottom:
  `cornerFinger ((m - 1/4) / 4, s)`;
* then the corner of the `∞`-smoothing in the chart of the new crossing, which turns from the
  bottom of the finger to the bottom of the sag: `cornerCross (smoothingStrip (axis 1) (axis 0)
  (m, s))`;
* then the second half of the bottom of the sag and the second half of the sag, up to the
  southern arm: `cornerSag ((m + 1/4) / 4, s)`;
* at last the southern arm, the corner of the flat cross which turns to the eastern arm, and the
  eastern arm: `smoothingStrip (axis 3) (axis 0) ((m + 1/4) / 80 - 51/20, s)`.

The clock `m` is the parameter of the corner in the chart of the new crossing.  Consecutive
pieces agree on windows (for `|s| < 2`), and the strand is their glue `Skein.KCF.glueSeq`.

## Main definitions and statements

* `Skein.KCF.cornerStrandOne`: the strand.
* `Skein.KCF.contDiff_cornerStrandOne`: it is smooth.
* `Skein.KCF.cornerStrandOne_eq_finger`, `Skein.KCF.cornerStrandOne_eq_cross`,
  `Skein.KCF.cornerStrandOne_eq_sag`, `Skein.KCF.cornerStrandOne_eq_arc`: the four zones on
  which the strand is one of its pieces.
* `Skein.KCF.cornerStrandOne_of_le`, `Skein.KCF.cornerStrandOne_of_ge`: its two flat ends, on
  the western and on the eastern arm.
* `Skein.KCF.planDet_cornerStrandOne_pos`, `Skein.KCF.cornerStrandOne_vel`: along its core the
  strand is seen from above, and its core never heads west.
* `Skein.KCF.injective_fderiv_cornerStrandOne`: the strand is an immersion on the closed strip
  `|s| ≤ 1`.
* `Skein.KCF.cornerStrandOne_plan_inj`, `Skein.KCF.cornerStrandOne_inj`: its plan is injective
  on the closed strip `|s| ≤ 1`, and so is the strand.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The pieces and their windows -/

/-- The four pieces of the first strand of the `∞`-smoothing of the corner model, run through
with the clock of the second one: the finger down to its bottom, the corner in the chart of the
new crossing, the sag up from its bottom, and the corner of the flat cross between the southern
and the eastern arm. -/
def cornerStrandOnePiece : ℕ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  | 0 => fun q => cornerFinger ((q.1 - 1 / 4) / 4, q.2)
  | 1 => fun q => cornerCross (smoothingStrip (axis 1) (axis 0) q)
  | 2 => fun q => cornerSag ((q.1 + 1 / 4) / 4, q.2)
  | _ => fun q => smoothingStrip (axis 3) (axis 0) ((q.1 + 1 / 4) / 80 - 51 / 20, q.2)

/-- The sequence `x, y, z, z, …`: three steps or three windows. -/
private def seqThree (x y z : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => y
  | _ => z

/-- **The first strand of the `∞`-smoothing of the corner model**, from the western to the
eastern arm of the flat cross: the glue of its four pieces, with steps on `[-4, -3]`, `[3, 4]`
and `[10, 20]`. -/
def cornerStrandOne : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  glueSeq (seqThree (-4) 3 10) (seqThree (-3) 4 20) cornerStrandOnePiece 3

/-- The flat strip along the direction `axis 0` is `(r, t) ↦ (r, t / 4, 0)`. -/
private theorem flatEnd_axis_zero (r t : ℝ) : flatEnd (axis 0) r t = !₂[r, t / 4, 0] := by
  simp [flatEnd, axis]

/-- The flat strip along the direction `axis 1` is `(r, t) ↦ (-(t / 4), r, 0)`. -/
private theorem flatEnd_axis_one (r t : ℝ) : flatEnd (axis 1) r t = !₂[-(t / 4), r, 0] := by
  simp [flatEnd, axis]

/-- The flat strip along the direction `axis 3` is `(r, t) ↦ (t / 4, -r, 0)`. -/
private theorem flatEnd_axis_three (r t : ℝ) : flatEnd (axis 3) r t = !₂[t / 4, -r, 0] := by
  simp [flatEnd, axis]

/-- The bottom of the finger is the entry end of the corner in the chart of the new crossing. -/
private theorem piece_zero_eq_one {m s : ℝ} (h1 : -(23 / 4) < m) (h2 : m < -(7 / 4))
    (hs : |s| < 2) :
    cornerFinger ((m - 1 / 4) / 4, s) = cornerCross (smoothingStrip (axis 1) (axis 0) (m, s)) := by
  have hs' := abs_lt.1 hs
  rw [cornerFinger_of_abs_le (by rw [abs_le]; constructor <;> linarith),
    smoothingStrip_of_le_wide (Or.inr (by decide)) (by linarith), flatEnd_axis_one]
  have hh : cornerHeight !₂[-(-s / 4), 1 / 4 - m, 0] = -(1 / 20) := by
    apply cornerHeight_of_one_le_abs_one rfl
    · show 1 ≤ |1 / 4 - m|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · show |(-(-s / 4) : ℝ)| ≤ 1 / 2
      rw [abs_le]
      constructor <;> linarith
  ext i
  fin_cases i
  · show -(14 / 5) + (m - 1 / 4) / 4 / 20 = -(14 / 5) - (1 / 4 - m) / 80
    ring
  · show -(14 / 5) + s / 320 = -(14 / 5) + -(-s / 4) / 80
    ring
  · exact hh.symm

/-- The exit end of the corner in the chart of the new crossing is the bottom of the sag. -/
private theorem piece_one_eq_two {m s : ℝ} (h1 : 7 / 4 < m) (h2 : m < 23 / 4) (hs : |s| < 2) :
    cornerCross (smoothingStrip (axis 1) (axis 0) (m, s)) = cornerSag ((m + 1 / 4) / 4, s) := by
  have hs' := abs_lt.1 hs
  rw [cornerSag_of_abs_le (by rw [abs_le]; constructor <;> linarith),
    smoothingStrip_of_ge_wide (Or.inr (by decide)) (by linarith), flatEnd_axis_zero]
  have hh : cornerHeight !₂[m + 1 / 4, s / 4, 0] = -(1 / 48) := by
    apply cornerHeight_of_one_le_abs_zero rfl
    · show 1 ≤ |m + 1 / 4|
      rw [abs_of_nonneg (by linarith)]
      linarith
    · show |s / 4| ≤ 1 / 2
      rw [abs_le]
      constructor <;> linarith
  ext i
  fin_cases i
  · show -(14 / 5) - s / 4 / 80 = -(14 / 5) - s / 320
    ring
  · show -(14 / 5) + (m + 1 / 4) / 80 = -(14 / 5) + (m + 1 / 4) / 4 / 20
    ring
  · exact hh

/-- The flat end of the sag is the entry end of the corner of the flat cross. -/
private theorem piece_two_eq_three {m s : ℝ} (h1 : 31 / 4 < m) (h2 : m < 255 / 4)
    (hs : |s| < 2) :
    cornerSag ((m + 1 / 4) / 4, s) =
      smoothingStrip (axis 3) (axis 0) ((m + 1 / 4) / 80 - 51 / 20, s) := by
  have hs' := abs_lt.1 hs
  rw [cornerSag_of_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith),
    smoothingStrip_of_le_wide (Or.inl (by decide)) (by linarith), flatEnd_axis_three]
  ext i
  fin_cases i
  · show -(s / 4) = -s / 4
    ring
  · show -(14 / 5) + (m + 1 / 4) / 4 / 20 = -(1 / 4 - ((m + 1 / 4) / 80 - 51 / 20))
    ring
  · rfl

/-- The term of index `0` of the sequence `x, y, z, z, …` is `x`. -/
private theorem seqThree_zero (x y z : ℝ) : seqThree x y z 0 = x := rfl

/-- The term of index `1` of the sequence `x, y, z, z, …` is `y`. -/
private theorem seqThree_one (x y z : ℝ) : seqThree x y z 1 = y := rfl

/-- The term of index `2` of the sequence `x, y, z, z, …` is `z`. -/
private theorem seqThree_two (x y z : ℝ) : seqThree x y z 2 = z := rfl

/-- Consecutive pieces of the strand agree on the windows `(-23/4, -7/4)`, `(7/4, 23/4)` and
`(31/4, 255/4)`, for `|s| < 2`. -/
private theorem isGlueData_cornerStrandOne :
    IsGlueData (seqThree (-4) 3 10) (seqThree (-3) 4 20) (seqThree (-(23 / 4)) (7 / 4) (31 / 4))
      (seqThree (-(7 / 4)) (23 / 4) (255 / 4)) 2 cornerStrandOnePiece 3 where
  lt_a j hj := by
    interval_cases j <;> norm_num [seqThree_zero, seqThree_one, seqThree_two]
  a_lt_b j hj := by
    interval_cases j <;> norm_num [seqThree_zero, seqThree_one, seqThree_two]
  b_lt j hj := by
    interval_cases j <;> norm_num [seqThree_zero, seqThree_one, seqThree_two]
  le_succ j hj := by
    have hj' : j < 2 := by omega
    interval_cases j <;> norm_num [seqThree_zero, seqThree_one, seqThree_two]
  eqOn j hj := by
    interval_cases j
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3⟩
      exact piece_zero_eq_one h1 h2 (abs_lt.2 h3)
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3⟩
      exact piece_one_eq_two h1 h2 (abs_lt.2 h3)
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3⟩
      exact piece_two_eq_three h1 h2 (abs_lt.2 h3)

/-! ### Smoothness and the four zones -/

/-- The first strand of the `∞`-smoothing of the corner model is smooth. -/
theorem contDiff_cornerStrandOne : ContDiff ℝ ∞ cornerStrandOne := by
  refine contDiff_glueSeq (n := ⊤) _ _ fun j hj => ?_
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1 - 1 / 4) / 4, q.2) :=
    ((contDiff_fst.sub contDiff_const).div_const 4).prodMk contDiff_snd
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1 + 1 / 4) / 4, q.2) :=
    ((contDiff_fst.add contDiff_const).div_const 4).prodMk contDiff_snd
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1 + 1 / 4) / 80 - 51 / 20, q.2) :=
    (((contDiff_fst.add contDiff_const).div_const 80).sub contDiff_const).prodMk contDiff_snd
  interval_cases j
  · exact contDiff_cornerFinger.comp hl
  · exact isOrientedBall_cornerCross.1.contDiff.comp (contDiff_smoothingStrip _ _)
  · exact contDiff_cornerSag.comp hr
  · exact (contDiff_smoothingStrip _ _).comp ha

/-- Before the end of the first window, the strand is the finger. -/
theorem cornerStrandOne_eventuallyEq_finger {q : ℝ × ℝ} (hs : |q.2| < 2) (h : q.1 < -(7 / 4)) :
    cornerStrandOne =ᶠ[𝓝 q] fun p => cornerFinger ((p.1 - 1 / 4) / 4, p.2) :=
  isGlueData_cornerStrandOne.glueSeq_eventuallyEq (j := 0) (by norm_num) hs
    (fun i hi => absurd hi (by omega)) fun _ => h

/-- Between the beginning of the first window and the end of the second one, the strand is the
corner in the chart of the new crossing. -/
theorem cornerStrandOne_eventuallyEq_cross {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : -(23 / 4) < q.1)
    (h2 : q.1 < 23 / 4) :
    cornerStrandOne =ᶠ[𝓝 q] fun p => cornerCross (smoothingStrip (axis 1) (axis 0) p) :=
  isGlueData_cornerStrandOne.glueSeq_eventuallyEq (j := 1) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact h1) fun _ => h2

/-- Between the beginning of the second window and the end of the third one, the strand is the
sag. -/
theorem cornerStrandOne_eventuallyEq_sag {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : 7 / 4 < q.1)
    (h2 : q.1 < 255 / 4) :
    cornerStrandOne =ᶠ[𝓝 q] fun p => cornerSag ((p.1 + 1 / 4) / 4, p.2) :=
  isGlueData_cornerStrandOne.glueSeq_eventuallyEq (j := 2) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 1 := by omega
      exact h1) fun _ => h2

/-- After the beginning of the third window, the strand is the corner of the flat cross. -/
theorem cornerStrandOne_eventuallyEq_arc {q : ℝ × ℝ} (hs : |q.2| < 2) (h : 31 / 4 < q.1) :
    cornerStrandOne =ᶠ[𝓝 q]
      fun p => smoothingStrip (axis 3) (axis 0) ((p.1 + 1 / 4) / 80 - 51 / 20, p.2) :=
  isGlueData_cornerStrandOne.glueSeq_eventuallyEq (j := 3) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 2 := by omega
      exact h) fun hlt => absurd hlt (by norm_num)

/-- For `|s| < 2` and `m < -7/4` the strand is the finger `cornerFinger ((m - 1/4) / 4, s)`. -/
theorem cornerStrandOne_eq_finger {q : ℝ × ℝ} (hs : |q.2| < 2) (h : q.1 < -(7 / 4)) :
    cornerStrandOne q = cornerFinger ((q.1 - 1 / 4) / 4, q.2) :=
  (cornerStrandOne_eventuallyEq_finger hs h).self_of_nhds

/-- For `|s| < 2` and `-23/4 < m < 23/4` the strand is the corner in the chart of the new crossing,
`cornerCross (smoothingStrip (axis 1) (axis 0) (m, s))`. -/
theorem cornerStrandOne_eq_cross {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : -(23 / 4) < q.1)
    (h2 : q.1 < 23 / 4) :
    cornerStrandOne q = cornerCross (smoothingStrip (axis 1) (axis 0) q) :=
  (cornerStrandOne_eventuallyEq_cross hs h1 h2).self_of_nhds

/-- For `|s| < 2` and `7/4 < m < 255/4` the strand is the sag `cornerSag ((m + 1/4) / 4, s)`. -/
theorem cornerStrandOne_eq_sag {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : 7 / 4 < q.1)
    (h2 : q.1 < 255 / 4) : cornerStrandOne q = cornerSag ((q.1 + 1 / 4) / 4, q.2) :=
  (cornerStrandOne_eventuallyEq_sag hs h1 h2).self_of_nhds

/-- For `|s| < 2` and `31/4 < m` the strand is the corner of the flat cross between the southern and
the eastern arm, `smoothingStrip (axis 3) (axis 0) ((m + 1/4) / 80 - 51/20, s)`. -/
theorem cornerStrandOne_eq_arc {q : ℝ × ℝ} (hs : |q.2| < 2) (h : 31 / 4 < q.1) :
    cornerStrandOne q = smoothingStrip (axis 3) (axis 0) ((q.1 + 1 / 4) / 80 - 51 / 20, q.2) :=
  (cornerStrandOne_eventuallyEq_arc hs h).self_of_nhds

/-! ### The two flat ends -/

/-- The western end of the strand is the western arm of the flat cross, run through with the
speed `1/80`. -/
theorem cornerStrandOne_of_le {q : ℝ × ℝ} (hs : |q.2| < 2) (h : q.1 ≤ -(31 / 4)) :
    cornerStrandOne q = !₂[-(14 / 5) + (q.1 - 1 / 4) / 80, q.2 / 4, 0] := by
  rw [cornerStrandOne_eq_finger hs (by linarith),
    cornerFinger_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)]
  ext i
  fin_cases i
  · show -(14 / 5) + (q.1 - 1 / 4) / 4 / 20 = -(14 / 5) + (q.1 - 1 / 4) / 80
    ring
  · rfl
  · rfl

/-- The eastern end of the strand is the eastern arm of the flat cross, run through with the
speed `1/80`. -/
theorem cornerStrandOne_of_ge {q : ℝ × ℝ} (hs : |q.2| < 2) (h : 1375 / 4 ≤ q.1) :
    cornerStrandOne q = !₂[(q.1 + 1 / 4) / 80 - 23 / 10, q.2 / 4, 0] := by
  have hs' := abs_lt.1 hs
  rw [cornerStrandOne_eq_arc hs (by linarith),
    smoothingStrip_of_ge_wide (Or.inl (by decide)) (by linarith), flatEnd_axis_zero]
  ext i
  fin_cases i
  · show (q.1 + 1 / 4) / 80 - 51 / 20 + 1 / 4 = (q.1 + 1 / 4) / 80 - 23 / 10
    ring
  · rfl
  · rfl

/-! ### The clocks of the pieces -/

/-- The affine change of parameter `x ↦ (x - 1/4) / 4` of the finger has derivative `1/4` at every
point. -/
private theorem hasDerivAt_clockFinger (m : ℝ) :
    HasDerivAt (fun x : ℝ => (x - 1 / 4) / 4) (1 / 4) m :=
  ((hasDerivAt_id m).sub_const (1 / 4)).div_const 4

/-- The affine change of parameter `x ↦ (x + 1/4) / 4` of the sag has derivative `1/4` at every
point. -/
private theorem hasDerivAt_clockSag (m : ℝ) :
    HasDerivAt (fun x : ℝ => (x + 1 / 4) / 4) (1 / 4) m :=
  ((hasDerivAt_id m).add_const (1 / 4)).div_const 4

/-- The affine change of parameter `x ↦ (x + 1/4) / 80 - 51/20` of the corner of the flat cross has
derivative `1/80` at every point. -/
private theorem hasDerivAt_clockArc (m : ℝ) :
    HasDerivAt (fun x : ℝ => (x + 1 / 4) / 80 - 51 / 20) (1 / 80) m :=
  (((hasDerivAt_id m).add_const (1 / 4)).div_const 80).sub_const (51 / 20)

/-! ### The strand is an immersion, seen from above along its core -/

/-- **The strand is seen from above**: along its core the Jacobian determinant of its plan is
positive. -/
theorem planDet_cornerStrandOne_pos (m : ℝ) : 0 < planDet cornerStrandOne (m, 0) := by
  have h0 : |(0 : ℝ)| < 2 := by norm_num
  rcases lt_or_ge m (-2) with h | h
  · rw [planDet_congr (cornerStrandOne_eventuallyEq_finger (q := (m, 0)) h0
        (show m < -(7 / 4) by linarith)),
      planDet_comp_clock (Q := cornerFinger) (α := fun x => (x - 1 / 4) / 4)
        (contDiff_cornerFinger.differentiable (by simp) _)
        (hasDerivAt_clockFinger m).differentiableAt, (hasDerivAt_clockFinger m).deriv]
    exact mul_pos (by norm_num) (planDet_cornerFinger_pos _)
  rcases lt_or_ge m 2 with h' | h'
  · rw [planDet_congr (Q' := cornerArc 1 0) (cornerStrandOne_eventuallyEq_cross (q := (m, 0)) h0
        (show -(23 / 4) < m by linarith) (show m < 23 / 4 by linarith)),
      planDet_cornerArc,
      planDet_eq_deriv ((contDiff_smoothingStrip _ _).differentiable (by simp) _)]
    exact div_pos (smoothingStrip_plan_det_pos (Or.inr (by decide)) m) (by norm_num)
  rcases lt_or_ge m 60 with h'' | h''
  · rw [planDet_congr (cornerStrandOne_eventuallyEq_sag (q := (m, 0)) h0
        (show 7 / 4 < m by linarith) (show m < 255 / 4 by linarith)),
      planDet_comp_clock (Q := cornerSag) (α := fun x => (x + 1 / 4) / 4)
        (contDiff_cornerSag.differentiable (by simp) _)
        (hasDerivAt_clockSag m).differentiableAt, (hasDerivAt_clockSag m).deriv]
    exact mul_pos (by norm_num) (planDet_cornerSag_pos _)
  · rw [planDet_congr (cornerStrandOne_eventuallyEq_arc (q := (m, 0)) h0
        (show 31 / 4 < m by linarith)),
      planDet_comp_clock (Q := smoothingStrip (axis 3) (axis 0))
        (α := fun x => (x + 1 / 4) / 80 - 51 / 20)
        ((contDiff_smoothingStrip _ _).differentiable (by simp) _)
        (hasDerivAt_clockArc m).differentiableAt, (hasDerivAt_clockArc m).deriv,
      planDet_eq_deriv ((contDiff_smoothingStrip _ _).differentiable (by simp) _)]
    exact mul_pos (by norm_num) (smoothingStrip_plan_det_pos (Or.inl (by decide)) _)

/-- **The strand is an immersion** on the closed strip `|s| ≤ 1`. -/
theorem injective_fderiv_cornerStrandOne {q : ℝ × ℝ} (hs : |q.2| ≤ 1) :
    Function.Injective (fderiv ℝ cornerStrandOne q) := by
  obtain ⟨m, s⟩ := q
  have hs2 : |s| < 2 := lt_of_le_of_lt hs (by norm_num)
  rcases lt_or_ge m (-2) with h | h
  · rw [(cornerStrandOne_eventuallyEq_finger (q := (m, s)) hs2
      (show m < -(7 / 4) by linarith)).fderiv_eq]
    exact injective_fderiv_clock (Q := cornerFinger) (α := fun x => (x - 1 / 4) / 4)
      (contDiff_cornerFinger.differentiable (by simp) _)
      (hasDerivAt_clockFinger m).differentiableAt
      (by rw [(hasDerivAt_clockFinger m).deriv]; norm_num) (injective_fderiv_cornerFinger _ _)
  rcases lt_or_ge m 2 with h' | h'
  · rw [(cornerStrandOne_eventuallyEq_cross (q := (m, s)) hs2
      (show -(23 / 4) < m by linarith) (show m < 23 / 4 by linarith)).fderiv_eq]
    exact injective_fderiv_cornerArc (Or.inr (by decide)) hs
  rcases lt_or_ge m 60 with h'' | h''
  · rw [(cornerStrandOne_eventuallyEq_sag (q := (m, s)) hs2
      (show 7 / 4 < m by linarith) (show m < 255 / 4 by linarith)).fderiv_eq]
    exact injective_fderiv_clock (Q := cornerSag) (α := fun x => (x + 1 / 4) / 4)
      (contDiff_cornerSag.differentiable (by simp) _)
      (hasDerivAt_clockSag m).differentiableAt
      (by rw [(hasDerivAt_clockSag m).deriv]; norm_num) (injective_fderiv_cornerSag _ _)
  · rw [(cornerStrandOne_eventuallyEq_arc (q := (m, s)) hs2
      (show 31 / 4 < m by linarith)).fderiv_eq]
    exact injective_fderiv_clock (Q := smoothingStrip (axis 3) (axis 0))
      (α := fun x => (x + 1 / 4) / 80 - 51 / 20)
      ((contDiff_smoothingStrip _ _).differentiable (by simp) _)
      (hasDerivAt_clockArc m).differentiableAt
      (by rw [(hasDerivAt_clockArc m).deriv]; norm_num)
      (injective_fderiv_smoothingStrip (Or.inl (by decide)) hs)

/-- **The core of the strand never heads west**: its velocity has a positive component along
the first axis, or a nonzero component along the second one. -/
theorem cornerStrandOne_vel (m : ℝ) :
    0 < deriv (fun τ => cornerStrandOne (τ, 0) 0) m ∨
      deriv (fun τ => cornerStrandOne (τ, 0) 1) m ≠ 0 := by
  have h0 : |(0 : ℝ)| < 2 := by norm_num
  have hσ : DifferentiableAt ℝ cornerStrandOne (m, 0) :=
    contDiff_cornerStrandOne.differentiable (by simp) _
  rcases lt_or_ge m (-2) with h | h
  · left
    rw [deriv_core_eq_of_eventuallyEq hσ (cornerStrandOne_eventuallyEq_finger (q := (m, 0)) h0
      (show m < -(7 / 4) by linarith)) 0]
    have hd : HasDerivAt (fun τ : ℝ => cornerFinger ((τ - 1 / 4) / 4, 0) 0) (1 / 20 * (1 / 4)) m :=
      ((hasDerivAt_clockFinger m).const_mul (1 / 20)).const_add (-(14 / 5))
    rw [hd.deriv]
    norm_num
  rcases lt_or_ge m 2 with h' | h'
  · have e := cornerStrandOne_eventuallyEq_cross (q := (m, 0)) h0
      (show -(23 / 4) < m by linarith) (show m < 23 / 4 by linarith)
    have e0 : (fun τ : ℝ => cornerCross (smoothingStrip (axis 1) (axis 0) (τ, 0)) 0) =
        fun τ => -(14 / 5) - smoothingStrip (axis 1) (axis 0) (τ, 0) 1 / 80 := rfl
    have e1 : (fun τ : ℝ => cornerCross (smoothingStrip (axis 1) (axis 0) (τ, 0)) 1) =
        fun τ => -(14 / 5) + smoothingStrip (axis 1) (axis 0) (τ, 0) 0 / 80 := rfl
    have hv : 0 < -deriv (fun τ => smoothingStrip (axis 1) (axis 0) (τ, 0) 1) m ∨
        deriv (fun τ => smoothingStrip (axis 1) (axis 0) (τ, 0) 0) m ≠ 0 := by
      simpa [axis] using smoothingStrip_vel_entry (d := 1) (d' := 0) (Or.inr (by decide)) m
    rw [deriv_core_eq_of_eventuallyEq hσ e 0, deriv_core_eq_of_eventuallyEq hσ e 1, e0, e1, deriv_const_sub, deriv_const_add,
      deriv_div_const, deriv_div_const]
    rcases hv with hv | hv
    · exact Or.inl (by linarith)
    · exact Or.inr fun hcon => hv (by linarith)
  rcases lt_or_ge m 60 with h'' | h''
  · right
    rw [deriv_core_eq_of_eventuallyEq hσ (cornerStrandOne_eventuallyEq_sag (q := (m, 0)) h0
      (show 7 / 4 < m by linarith) (show m < 255 / 4 by linarith)) 1]
    have e1 : (fun τ : ℝ => cornerSag ((τ + 1 / 4) / 4, 0) 1) =
        fun τ => -(14 / 5) + 1 / 20 * ((τ + 1 / 4) / 4) := by
      funext τ
      exact cornerSag_apply_one _
    have hd : HasDerivAt (fun τ : ℝ => -(14 / 5) + 1 / 20 * ((τ + 1 / 4) / 4))
        (1 / 20 * (1 / 4)) m :=
      ((hasDerivAt_clockSag m).const_mul (1 / 20)).const_add (-(14 / 5))
    rw [e1, hd.deriv]
    norm_num
  · have e := cornerStrandOne_eventuallyEq_arc (q := (m, 0)) h0 (show 31 / 4 < m by linarith)
    have hk : ∀ k : Fin 3, deriv (fun τ : ℝ =>
        smoothingStrip (axis 3) (axis 0) ((τ + 1 / 4) / 80 - 51 / 20, 0) k) m =
        deriv (fun T => smoothingStrip (axis 3) (axis 0) (T, 0) k)
          ((m + 1 / 4) / 80 - 51 / 20) * (1 / 80) := fun k => by
      have hg : DifferentiableAt ℝ (fun T : ℝ => smoothingStrip (axis 3) (axis 0) (T, 0) k)
          ((m + 1 / 4) / 80 - 51 / 20) :=
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp _
          (((contDiff_smoothingStrip (axis 3) (axis 0)).comp
            (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _)
      exact (hg.hasDerivAt.comp m (hasDerivAt_clockArc m)).deriv
    have hv : 0 < deriv (fun T => smoothingStrip (axis 3) (axis 0) (T, 0) 0)
          ((m + 1 / 4) / 80 - 51 / 20) ∨
        deriv (fun T => smoothingStrip (axis 3) (axis 0) (T, 0) 1)
          ((m + 1 / 4) / 80 - 51 / 20) ≠ 0 := by
      simpa [axis] using smoothingStrip_vel_exit (d := 3) (d' := 0) (Or.inl (by decide))
        ((m + 1 / 4) / 80 - 51 / 20)
    rw [deriv_core_eq_of_eventuallyEq hσ e 0, deriv_core_eq_of_eventuallyEq hσ e 1, hk 0, hk 1]
    rcases hv with hv | hv
    · exact Or.inl (by linarith)
    · exact Or.inr fun hcon => hv (by linarith)

/-! ### Coarse positions of the pieces -/

/-- Beyond its entry end, the corner in the chart of the new crossing stays close to the second
axis of the chart. -/
private theorem crossStrip_one_lt {m s : ℝ} (hm : -(7 / 4) ≤ m) (hs : |s| ≤ 1) :
    smoothingStrip (axis 1) (axis 0) (m, s) 1 < 5 / 2 := by
  rcases lt_or_ge m (9 / 4) with h | h
  · exact (abs_lt.1 (abs_smoothingStrip_lt (Or.inr (by decide))
      (abs_lt.2 ⟨by linarith, h⟩) hs 1)).2
  · rw [smoothingStrip_of_ge (Or.inr (by decide)) (by linarith) hs, flatEnd_axis_zero]
    show s / 4 < 5 / 2
    linarith [(abs_le.1 hs).2]

/-- Before its exit end, the corner in the chart of the new crossing stays close to the first
axis of the chart. -/
private theorem crossStrip_zero_lt {m s : ℝ} (hm : m ≤ 7 / 4) (hs : |s| ≤ 1) :
    smoothingStrip (axis 1) (axis 0) (m, s) 0 < 5 / 2 := by
  rcases lt_or_ge (-(9 / 4)) m with h | h
  · exact (abs_lt.1 (abs_smoothingStrip_lt (Or.inr (by decide))
      (abs_lt.2 ⟨h, by linarith⟩) hs 0)).2
  · rw [smoothingStrip_of_le (Or.inr (by decide)) (by linarith) hs, flatEnd_axis_one]
    show -(-s / 4) < 5 / 2
    linarith [(abs_le.1 hs).2]

/-- Beyond its entry end, the corner of the flat cross stays inside the box. -/
private theorem arcStrip_gt {T s : ℝ} (hT : -(7 / 4) ≤ T) (hs : |s| ≤ 1) (k : Fin 3) :
    -(5 / 2) < smoothingStrip (axis 3) (axis 0) (T, s) k := by
  rcases lt_or_ge T (9 / 4) with h | h
  · exact (abs_lt.1 (abs_smoothingStrip_lt (Or.inl (by decide))
      (abs_lt.2 ⟨by linarith, h⟩) hs k)).1
  · rw [smoothingStrip_of_ge (Or.inl (by decide)) (by linarith) hs, flatEnd_axis_zero]
    fin_cases k
    · show -(5 / 2) < T + 1 / 4
      linarith
    · show -(5 / 2) < s / 4
      linarith [(abs_le.1 hs).1]
    · show -(5 / 2) < (0 : ℝ)
      norm_num

/-- West of the first window the strand is west of the ball of the new crossing. -/
private theorem cornerStrandOne_zero_le {m s : ℝ} (hs : |s| < 2) (hm : m ≤ -(23 / 4)) :
    cornerStrandOne (m, s) 0 ≤ -(23 / 8) := by
  rw [cornerStrandOne_eq_finger (q := (m, s)) hs (show m < -(7 / 4) by linarith),
    cornerFinger_apply_zero]
  show -(14 / 5) + 1 / 20 * ((m - 1 / 4) / 4) ≤ -(23 / 8)
  linarith

/-- After the first window the strand is east of the western end of the ball of the new
crossing. -/
private theorem lt_cornerStrandOne_zero {m s : ℝ} (hs : |s| ≤ 1) (hm : -(7 / 4) ≤ m) :
    -(23 / 8) < cornerStrandOne (m, s) 0 := by
  have hs2 : |s| < 2 := lt_of_le_of_lt hs (by norm_num)
  rcases lt_or_ge m (23 / 4) with h | h
  · rw [cornerStrandOne_eq_cross (q := (m, s)) hs2 (show -(23 / 4) < m by linarith) h,
      cornerCross_apply_zero]
    linarith [crossStrip_one_lt hm hs]
  rcases lt_or_ge m (255 / 4) with h' | h'
  · rw [cornerStrandOne_eq_sag (q := (m, s)) hs2 (show 7 / 4 < m by linarith) h']
    linarith [(cornerSag_zero_mem (q := ((m + 1 / 4) / 4, s)) hs).1]
  · rw [cornerStrandOne_eq_arc (q := (m, s)) hs2 (show 31 / 4 < m by linarith)]
    linarith [arcStrip_gt (T := (m + 1 / 4) / 80 - 51 / 20) (by linarith) hs 0]

/-- Up to the second window the strand is south of the northern end of the ball of the new
crossing. -/
private theorem cornerStrandOne_one_lt {m s : ℝ} (hs : |s| ≤ 1) (h1 : -(23 / 4) < m)
    (h2 : m ≤ 7 / 4) : cornerStrandOne (m, s) 1 < -(14 / 5) + 1 / 32 := by
  rw [cornerStrandOne_eq_cross (q := (m, s)) (lt_of_le_of_lt hs (by norm_num)) h1
    (show m < 23 / 4 by linarith), cornerCross_apply_one]
  linarith [crossStrip_zero_lt h2 hs]

/-- After the second window the strand is north of the ball of the new crossing. -/
private theorem le_cornerStrandOne_one {m s : ℝ} (hs : |s| ≤ 1) (hm : 23 / 4 ≤ m) :
    -(14 / 5) + 3 / 40 ≤ cornerStrandOne (m, s) 1 := by
  have hs2 : |s| < 2 := lt_of_le_of_lt hs (by norm_num)
  rcases lt_or_ge m (255 / 4) with h | h
  · rw [cornerStrandOne_eq_sag (q := (m, s)) hs2 (show 7 / 4 < m by linarith) h,
      cornerSag_apply_one]
    show -(14 / 5) + 3 / 40 ≤ -(14 / 5) + 1 / 20 * ((m + 1 / 4) / 4)
    linarith
  · rw [cornerStrandOne_eq_arc (q := (m, s)) hs2 (show 31 / 4 < m by linarith)]
    linarith [arcStrip_gt (T := (m + 1 / 4) / 80 - 51 / 20) (by linarith) hs 1]

/-- Up to the third window the strand is south of the end of the sag. -/
private theorem cornerStrandOne_one_le {m s : ℝ} (hs : |s| < 2) (h1 : 7 / 4 < m)
    (h2 : m ≤ 31 / 4) : cornerStrandOne (m, s) 1 ≤ -(27 / 10) := by
  rw [cornerStrandOne_eq_sag (q := (m, s)) hs h1 (show m < 255 / 4 by linarith),
    cornerSag_apply_one]
  show -(14 / 5) + 1 / 20 * ((m + 1 / 4) / 4) ≤ -(27 / 10)
  linarith

/-- After the third window the strand is north of the sag. -/
private theorem lt_cornerStrandOne_one {m s : ℝ} (hs : |s| ≤ 1) (hm : 255 / 4 ≤ m) :
    -(5 / 2) < cornerStrandOne (m, s) 1 := by
  rw [cornerStrandOne_eq_arc (q := (m, s)) (lt_of_le_of_lt hs (by norm_num))
    (show 31 / 4 < m by linarith)]
  exact arcStrip_gt (T := (m + 1 / 4) / 80 - 51 / 20) (by linarith) hs 1

/-! ### The plan of the strand is injective -/

/-- Two points `(m, s)` and `(m', s')` of the closed strip `|s| ≤ 1` with `m ≤ m'` at which the
first two coordinates of the strand agree are equal. -/
private theorem plan_inj_of_le {m s m' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) (hle : m ≤ m')
    (h0 : cornerStrandOne (m, s) 0 = cornerStrandOne (m', s') 0)
    (h1 : cornerStrandOne (m, s) 1 = cornerStrandOne (m', s') 1) : m = m' ∧ s = s' := by
  have hs2 : |s| < 2 := lt_of_le_of_lt hs (by norm_num)
  have hs2' : |s'| < 2 := lt_of_le_of_lt hs' (by norm_num)
  rcases lt_or_ge m' (-(7 / 4)) with hA | hA
  · -- both points on the finger
    rw [cornerStrandOne_eq_finger (q := (m, s)) hs2 (show m < -(7 / 4) by linarith),
      cornerStrandOne_eq_finger (q := (m', s')) hs2' hA] at h0 h1
    have h := cornerFinger_plan_inj h0 h1
    have e1 : (m - 1 / 4) / 4 = (m' - 1 / 4) / 4 := congrArg Prod.fst h
    exact ⟨by linarith, congrArg Prod.snd h⟩
  rcases le_or_gt m (-(23 / 4)) with hB | hB
  · exfalso
    have a := cornerStrandOne_zero_le hs2 hB
    have b := lt_cornerStrandOne_zero hs' hA
    linarith
  rcases lt_or_ge m' (23 / 4) with hC | hC
  · -- both points on the corner in the chart of the new crossing
    rw [cornerStrandOne_eq_cross (q := (m, s)) hs2 hB (show m < 23 / 4 by linarith),
      cornerStrandOne_eq_cross (q := (m', s')) hs2' (show -(23 / 4) < m' by linarith) hC]
      at h0 h1
    have h := cornerArc_plan_inj (d := 1) (d' := 0) (Or.inr (by decide)) (q := (m, s))
      (q' := (m', s')) hs hs' h0 h1
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rcases le_or_gt m (7 / 4) with hD | hD
  · exfalso
    have a := cornerStrandOne_one_lt hs hB hD
    have b := le_cornerStrandOne_one hs' hC
    linarith
  rcases lt_or_ge m' (255 / 4) with hE | hE
  · -- both points on the sag
    rw [cornerStrandOne_eq_sag (q := (m, s)) hs2 hD (show m < 255 / 4 by linarith),
      cornerStrandOne_eq_sag (q := (m', s')) hs2' (show 7 / 4 < m' by linarith) hE] at h0 h1
    have h := cornerSag_plan_inj h0 h1
    have e1 : (m + 1 / 4) / 4 = (m' + 1 / 4) / 4 := congrArg Prod.fst h
    exact ⟨by linarith, congrArg Prod.snd h⟩
  rcases le_or_gt m (31 / 4) with hF | hF
  · exfalso
    have a := cornerStrandOne_one_le hs2 hD hF
    have b := lt_cornerStrandOne_one hs' hE
    linarith
  · -- both points on the corner of the flat cross
    rw [cornerStrandOne_eq_arc (q := (m, s)) hs2 hF,
      cornerStrandOne_eq_arc (q := (m', s')) hs2' (show 31 / 4 < m' by linarith)] at h0 h1
    have he : smoothingStrip (axis 3) (axis 0) ((m + 1 / 4) / 80 - 51 / 20, s) =
        smoothingStrip (axis 3) (axis 0) ((m' + 1 / 4) / 80 - 51 / 20, s') := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · rfl
    obtain ⟨e1, e2⟩ := smoothingStrip_inj (Or.inl (by decide)) hs hs' he
    exact ⟨by linarith, e2⟩

/-- **The plan of the strand is injective** on the closed strip `|s| ≤ 1`: seen from above, the
band never passes over itself. -/
theorem cornerStrandOne_plan_inj {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h0 : cornerStrandOne q 0 = cornerStrandOne q' 0)
    (h1 : cornerStrandOne q 1 = cornerStrandOne q' 1) : q = q' := by
  obtain ⟨m, s⟩ := q
  obtain ⟨m', s'⟩ := q'
  rcases le_total m m' with h | h
  · obtain ⟨e1, e2⟩ := plan_inj_of_le hq hq' h h0 h1
    exact Prod.ext e1 e2
  · obtain ⟨e1, e2⟩ := plan_inj_of_le hq' hq h h0.symm h1.symm
    exact Prod.ext e1.symm e2.symm

/-- The strand is injective on the closed strip `|s| ≤ 1`. -/
theorem cornerStrandOne_inj {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h : cornerStrandOne q = cornerStrandOne q') : q = q' :=
  cornerStrandOne_plan_inj hq hq' (by rw [h]) (by rw [h])

end Skein.KCF
