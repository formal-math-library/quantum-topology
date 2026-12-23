/-
The second strand of the picture of the smoothing of the new crossing of the corner model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerPieces
import Canon.Lemmas.Skein.ChebyshevFrobenius.GlueStrip

/-!
# The second strand of the smoothed corner model

In the corner model of the finger move (`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel`) the
`∞`-smoothing of the new crossing leaves two strands in the cube.  This file describes the one
which enters at the south and leaves at the north, as one smooth strip
`Skein.KCF.cornerStrandTwo` of the plane of the parameters `(m, s)`, lengthwise and across.

The strand is glued (`Skein.KCF.glueSeq`) from four pieces, whose lengthwise parameters are
matched to the parameter `m` of the second one:

* the sag `cornerSag ((m - 1/4) / 4, s)`, coming from the south;
* the band `cornerArc 2 3 (m, s)` of the smoothing of the new crossing, which turns east;
* the finger `cornerFinger ((m + 1/4) / 4, s)`, back to the western arm of the cross;
* the band `smoothingStrip (axis 2) (axis 1) ((m + 1/4) / 80 - 51/20, s)` of the smoothing of the
  old crossing, which turns north.

Consecutive pieces agree on the windows `-23/4 < m < -7/4`, `7/4 < m < 23/4` and
`31/4 < m < 255/4` of the strip `|s| < 2`.

## Main definitions and statements

* `Skein.KCF.cornerStrandTwo`: the strand.
* `Skein.KCF.contDiff_cornerStrandTwo`: it is smooth.
* `Skein.KCF.cornerStrandTwo_eventuallyEq_sag`, `Skein.KCF.cornerStrandTwo_eventuallyEq_arc`,
  `Skein.KCF.cornerStrandTwo_eventuallyEq_finger`, `Skein.KCF.cornerStrandTwo_eventuallyEq_exit`:
  the four zones on which the strand is one of its pieces.
* `Skein.KCF.cornerStrandTwo_of_le`, `Skein.KCF.cornerStrandTwo_of_ge`: its two ends are the
  southern and the northern arm of the cross.
* `Skein.KCF.cornerStrandTwo_zone`, `Skein.KCF.cornerStrandTwo_plan_inj`: on the closed strip
  `|s| ≤ 1` the plans of the four zones lie in four disjoint regions, and the plan of the strand
  is injective.
* `Skein.KCF.injective_fderiv_cornerStrandTwo`: the strand is an immersion there.
* `Skein.KCF.cornerStrandTwo_vel`, `Skein.KCF.cornerStrandTwo_left`: its core never runs
  southwards, and the strand is seen from above.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### Flat ends -/

/-- The flat strip along the direction `axis 1` is `(r, t) ↦ (-(t / 4), r, 0)`. -/
theorem flatEnd_axis_one (r t : ℝ) : flatEnd (axis 1) r t = !₂[-(t / 4), r, 0] := by
  ext i
  fin_cases i <;> simp [flatEnd, axis]

/-- The flat strip along the direction `axis 2` is `(r, t) ↦ (-r, -(t / 4), 0)`. -/
theorem flatEnd_axis_two (r t : ℝ) : flatEnd (axis 2) r t = !₂[-r, -(t / 4), 0] := by
  ext i
  fin_cases i <;> simp [flatEnd, axis]

/-- The flat strip along the direction `axis 3` is `(r, t) ↦ (t / 4, -r, 0)`. -/
theorem flatEnd_axis_three (r t : ℝ) : flatEnd (axis 3) r t = !₂[t / 4, -r, 0] := by
  ext i
  fin_cases i <;> simp [flatEnd, axis]

/-- The chart of the new crossing on the part of the plane `z = 0` along the first axis. -/
theorem cornerCross_of_one_le_abs_zero {x y : ℝ} (hx : 1 ≤ |x|) (hy : |y| ≤ 1 / 2) :
    cornerCross !₂[x, y, 0] = !₂[-(14 / 5) - y / 80, -(14 / 5) + x / 80, -(1 / 48)] := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact cornerHeight_of_one_le_abs_zero (p := !₂[x, y, 0]) rfl hx hy

/-- The chart of the new crossing on the part of the plane `z = 0` along the second axis. -/
theorem cornerCross_of_one_le_abs_one {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : 1 ≤ |y|) :
    cornerCross !₂[x, y, 0] = !₂[-(14 / 5) - y / 80, -(14 / 5) + x / 80, -(1 / 20)] := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact cornerHeight_of_one_le_abs_one (p := !₂[x, y, 0]) rfl hy hx

/-! ### The strand -/

/-- The pieces of the second strand, in the order in which it runs through them: the sag, the
band of the smoothing of the new crossing, the finger, and the band of the smoothing of the old
crossing.  Their lengthwise parameters are matched to that of the second piece. -/
def cornerStrandTwoPiece : ℕ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  | 0 => fun q => cornerSag ((q.1 - 1 / 4) / 4, q.2)
  | 1 => cornerArc 2 3
  | 2 => fun q => cornerFinger ((q.1 + 1 / 4) / 4, q.2)
  | _ => fun q => smoothingStrip (axis 2) (axis 1) ((q.1 + 1 / 4) / 80 - 51 / 20, q.2)

/-- The beginnings of the steps between the pieces of a strand of the corner model. -/
def cornerStepLeft : ℕ → ℝ
  | 0 => -5
  | 1 => 3
  | _ => 20

/-- The ends of the steps between the pieces of a strand of the corner model. -/
def cornerStepRight : ℕ → ℝ
  | 0 => -3
  | 1 => 5
  | _ => 40

/-- The beginnings of the windows on which consecutive pieces of a strand of the corner model
agree. -/
def cornerWindowLeft : ℕ → ℝ
  | 0 => -(23 / 4)
  | 1 => 7 / 4
  | _ => 31 / 4

/-- The ends of the windows on which consecutive pieces of a strand of the corner model
agree. -/
def cornerWindowRight : ℕ → ℝ
  | 0 => -(7 / 4)
  | 1 => 23 / 4
  | _ => 255 / 4

/-- The second strand of the picture of the `∞`-smoothing of the new crossing of the corner
model: it comes from the south along the sag, turns east in the ball of the new crossing, follows
the finger back to the western arm of the cross, and leaves to the north through the old
crossing. -/
def cornerStrandTwo : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  glueSeq cornerStepLeft cornerStepRight cornerStrandTwoPiece 3

/-- The four pieces of the second strand are glue data on the strip `|s| < 2`: consecutive pieces
agree on the windows around the three steps. -/
theorem isGlueData_cornerStrandTwo :
    IsGlueData cornerStepLeft cornerStepRight cornerWindowLeft cornerWindowRight 2
      cornerStrandTwoPiece 3 where
  lt_a j hj := by
    interval_cases j <;> norm_num [cornerStepLeft, cornerWindowLeft]
  a_lt_b j hj := by
    interval_cases j <;> norm_num [cornerStepLeft, cornerStepRight]
  b_lt j hj := by
    interval_cases j <;> norm_num [cornerStepRight, cornerWindowRight]
  le_succ j hj := by
    have hj' : j < 2 := by omega
    interval_cases j <;> norm_num [cornerWindowLeft, cornerWindowRight]
  eqOn j hj := by
    interval_cases j
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3, h4⟩
      have h1' : -(23 / 4) < m := h1
      have h2' : m < -(7 / 4) := h2
      have h3' : -2 < s := h3
      have h4' : s < 2 := h4
      have hs : |s| < 2 := abs_lt.2 ⟨h3, h4⟩
      show cornerSag ((m - 1 / 4) / 4, s) = cornerArc 2 3 (m, s)
      rw [cornerSag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
        cornerArc_of_le (Or.inl (by decide)) (by linarith), flatEnd_axis_two,
        cornerCross_of_one_le_abs_zero (by rw [neg_sub, abs_of_neg (by linarith)]; linarith)
          (abs_le.2 ⟨by linarith, by linarith⟩)]
      ext i
      fin_cases i
      · show -(14 / 5) - s / 320 = -(14 / 5) - -(-s / 4) / 80
        ring
      · show -(14 / 5) + (m - 1 / 4) / 4 / 20 = -(14 / 5) + -(1 / 4 - m) / 80
        ring
      · rfl
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3, h4⟩
      have h1' : 7 / 4 < m := h1
      have h2' : m < 23 / 4 := h2
      have h3' : -2 < s := h3
      have h4' : s < 2 := h4
      have hs : |s| < 2 := abs_lt.2 ⟨h3, h4⟩
      show cornerArc 2 3 (m, s) = cornerFinger ((m + 1 / 4) / 4, s)
      rw [cornerFinger_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
        cornerArc_of_ge (Or.inl (by decide)) (by linarith), flatEnd_axis_three,
        cornerCross_of_one_le_abs_one (abs_le.2 ⟨by linarith, by linarith⟩)
          (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)]
      ext i
      fin_cases i
      · show -(14 / 5) - -(m + 1 / 4) / 80 = -(14 / 5) + (m + 1 / 4) / 4 / 20
        ring
      · show -(14 / 5) + s / 4 / 80 = -(14 / 5) + s / 320
        ring
      · rfl
    · rintro ⟨m, s⟩ ⟨⟨h1, h2⟩, h3, h4⟩
      have h1' : 31 / 4 < m := h1
      have h2' : m < 255 / 4 := h2
      have h3' : -2 < s := h3
      have h4' : s < 2 := h4
      have hs : |s| < 2 := abs_lt.2 ⟨h3, h4⟩
      show cornerFinger ((m + 1 / 4) / 4, s) =
        smoothingStrip (axis 2) (axis 1) ((m + 1 / 4) / 80 - 51 / 20, s)
      rw [cornerFinger_of_le_abs (by rw [abs_of_pos (by linarith)]; linarith),
        smoothingStrip_of_le_wide (Or.inr (by decide)) (by linarith), flatEnd_axis_two]
      ext i
      fin_cases i
      · show -(14 / 5) + (m + 1 / 4) / 4 / 20 = -(1 / 4 - ((m + 1 / 4) / 80 - 51 / 20))
        ring
      · show s / 4 = -(-s / 4)
        ring
      · rfl

/-- Each piece of the second strand is smooth. -/
theorem contDiff_cornerStrandTwoPiece (j : ℕ) : ContDiff ℝ ∞ (cornerStrandTwoPiece j) := by
  match j with
  | 0 =>
    exact contDiff_cornerSag.comp
      (((contDiff_fst.sub contDiff_const).div_const 4).prodMk contDiff_snd)
  | 1 => exact contDiff_cornerArc 2 3
  | 2 =>
    exact contDiff_cornerFinger.comp
      (((contDiff_fst.add contDiff_const).div_const 4).prodMk contDiff_snd)
  | n + 3 =>
    exact (contDiff_smoothingStrip _ _).comp
      ((((contDiff_fst.add contDiff_const).div_const 80).sub contDiff_const).prodMk
        contDiff_snd)

/-- The second strand `cornerStrandTwo` is smooth. -/
theorem contDiff_cornerStrandTwo : ContDiff ℝ ∞ cornerStrandTwo :=
  contDiff_glueSeq _ _ fun j _ => contDiff_cornerStrandTwoPiece j

/-! ### The four zones of the strand -/

/-- Before the ball of the new crossing the strand is the sag. -/
theorem cornerStrandTwo_eventuallyEq_sag {q : ℝ × ℝ} (hs : |q.2| < 2) (h : q.1 < -(7 / 4)) :
    cornerStrandTwo =ᶠ[𝓝 q] fun p => cornerSag ((p.1 - 1 / 4) / 4, p.2) :=
  isGlueData_cornerStrandTwo.glueSeq_eventuallyEq (j := 0) (by norm_num) hs
    (fun i hi => absurd hi (by omega)) fun _ => h

/-- Around the ball of the new crossing the strand is the band of its smoothing. -/
theorem cornerStrandTwo_eventuallyEq_arc {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : -(23 / 4) < q.1)
    (h2 : q.1 < 23 / 4) : cornerStrandTwo =ᶠ[𝓝 q] cornerArc 2 3 :=
  isGlueData_cornerStrandTwo.glueSeq_eventuallyEq (j := 1) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact h1) fun _ => h2

/-- Between the ball of the new crossing and the old crossing the strand is the finger. -/
theorem cornerStrandTwo_eventuallyEq_finger {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : 7 / 4 < q.1)
    (h2 : q.1 < 255 / 4) :
    cornerStrandTwo =ᶠ[𝓝 q] fun p => cornerFinger ((p.1 + 1 / 4) / 4, p.2) :=
  isGlueData_cornerStrandTwo.glueSeq_eventuallyEq (j := 2) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 1 := by omega
      exact h1) fun _ => h2

/-- From the western arm of the cross on, the strand is the band of the smoothing of the old
crossing which turns north. -/
theorem cornerStrandTwo_eventuallyEq_exit {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : 31 / 4 < q.1) :
    cornerStrandTwo =ᶠ[𝓝 q]
      fun p => smoothingStrip (axis 2) (axis 1) ((p.1 + 1 / 4) / 80 - 51 / 20, p.2) :=
  isGlueData_cornerStrandTwo.glueSeq_eventuallyEq (j := 3) (by norm_num) hs
    (fun i hi => by
      obtain rfl : i = 2 := by omega
      exact h1) fun hlt => absurd hlt (by norm_num)

/-- On the open strip `|s| < 2`, at the parameters `m < -7/4` the second strand is the sag
`cornerSag ((m - 1/4) / 4, s)`. -/
theorem cornerStrandTwo_eq_sag {q : ℝ × ℝ} (hs : |q.2| < 2) (h : q.1 < -(7 / 4)) :
    cornerStrandTwo q = cornerSag ((q.1 - 1 / 4) / 4, q.2) :=
  (cornerStrandTwo_eventuallyEq_sag hs h).eq_of_nhds

/-- On the open strip `|s| < 2`, at the parameters `-23/4 < m < 23/4` the second strand is the band
`cornerArc 2 3` of the smoothing of the new crossing. -/
theorem cornerStrandTwo_eq_arc {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : -(23 / 4) < q.1)
    (h2 : q.1 < 23 / 4) : cornerStrandTwo q = cornerArc 2 3 q :=
  (cornerStrandTwo_eventuallyEq_arc hs h1 h2).eq_of_nhds

/-- On the open strip `|s| < 2`, at the parameters `7/4 < m < 255/4` the second strand is the finger
`cornerFinger ((m + 1/4) / 4, s)`. -/
theorem cornerStrandTwo_eq_finger {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : 7 / 4 < q.1)
    (h2 : q.1 < 255 / 4) : cornerStrandTwo q = cornerFinger ((q.1 + 1 / 4) / 4, q.2) :=
  (cornerStrandTwo_eventuallyEq_finger hs h1 h2).eq_of_nhds

/-- On the open strip `|s| < 2`, at the parameters `31/4 < m` the second strand is the band
`smoothingStrip (axis 2) (axis 1) ((m + 1/4) / 80 - 51/20, s)`. -/
theorem cornerStrandTwo_eq_exit {q : ℝ × ℝ} (hs : |q.2| < 2) (h1 : 31 / 4 < q.1) :
    cornerStrandTwo q =
      smoothingStrip (axis 2) (axis 1) ((q.1 + 1 / 4) / 80 - 51 / 20, q.2) :=
  (cornerStrandTwo_eventuallyEq_exit hs h1).eq_of_nhds

/-- The southern end of the strand is the southern arm of the cross, run through northwards. -/
theorem cornerStrandTwo_of_le {q : ℝ × ℝ} (hs : |q.2| < 2) (h : q.1 ≤ -(31 / 4)) :
    cornerStrandTwo q = !₂[-(q.2 / 4), -(14 / 5) + (q.1 - 1 / 4) / 80, 0] := by
  rw [cornerStrandTwo_eq_sag hs (by linarith),
    cornerSag_of_le_abs (by rw [abs_of_neg (by linarith)]; linarith)]
  ext i
  fin_cases i
  · rfl
  · show -(14 / 5) + (q.1 - 1 / 4) / 4 / 20 = -(14 / 5) + (q.1 - 1 / 4) / 80
    ring
  · rfl

/-- The northern end of the strand is the northern arm of the cross. -/
theorem cornerStrandTwo_of_ge {q : ℝ × ℝ} (hs : |q.2| < 2) (h : 1375 / 4 ≤ q.1) :
    cornerStrandTwo q = !₂[-(q.2 / 4), (q.1 + 1 / 4) / 80 - 23 / 10, 0] := by
  rw [cornerStrandTwo_eq_exit hs (by linarith),
    smoothingStrip_of_ge_wide (Or.inr (by decide)) (by linarith), flatEnd_axis_one]
  ext i
  fin_cases i
  · rfl
  · show (q.1 + 1 / 4) / 80 - 51 / 20 + 1 / 4 = (q.1 + 1 / 4) / 80 - 23 / 10
    ring
  · rfl

/-! ### The plan of the strand -/

/-- **The four zones of the strand, seen from above.**  On the closed strip `|s| ≤ 1` the strand
is the sag for `m ≤ -9/4`, the band of the smoothing of the new crossing for `|m| < 9/4`, the
finger for `9/4 ≤ m < 95/4` and the band of the smoothing of the old crossing for `95/4 ≤ m`;
the plans of the four zones lie in four disjoint regions of the plane. -/
theorem cornerStrandTwo_zone {q : ℝ × ℝ} (hq : |q.2| ≤ 1) :
    (q.1 ≤ -(9 / 4) ∧ cornerStrandTwo q = cornerSag ((q.1 - 1 / 4) / 4, q.2) ∧
        cornerStrandTwo q 1 ≤ -(453 / 160)) ∨
      (|q.1| < 9 / 4 ∧ cornerStrandTwo q = cornerArc 2 3 q ∧
        -(453 / 160) < cornerStrandTwo q 1 ∧ cornerStrandTwo q 1 < -(443 / 160) ∧
        cornerStrandTwo q 0 < -(443 / 160)) ∨
      (9 / 4 ≤ q.1 ∧ q.1 < 95 / 4 ∧ cornerStrandTwo q = cornerFinger ((q.1 + 1 / 4) / 4, q.2) ∧
        -(443 / 160) ≤ cornerStrandTwo q 0 ∧ cornerStrandTwo q 0 < -(5 / 2) ∧
        -(897 / 320) ≤ cornerStrandTwo q 1) ∨
      (95 / 4 ≤ q.1 ∧ cornerStrandTwo q =
          smoothingStrip (axis 2) (axis 1) ((q.1 + 1 / 4) / 80 - 51 / 20, q.2) ∧
        -(5 / 2) ≤ cornerStrandTwo q 0 ∧ -(5 / 2) ≤ cornerStrandTwo q 1) := by
  obtain ⟨m, s⟩ := q
  have hs : |s| ≤ 1 := hq
  have hs2 : |(m, s).2| < 2 := lt_of_le_of_lt hq (by norm_num)
  rcases le_or_gt m (-(9 / 4)) with h | h
  · have e := cornerStrandTwo_eq_sag hs2 (show (m, s).1 < -(7 / 4) by linarith)
    refine Or.inl ⟨h, e, ?_⟩
    rw [e, cornerSag_apply_one]
    show -(14 / 5) + 1 / 20 * ((m - 1 / 4) / 4) ≤ -(453 / 160)
    linarith
  rcases lt_or_ge m (9 / 4) with h' | h'
  · have e := cornerStrandTwo_eq_arc hs2 (show -(23 / 4) < (m, s).1 by linarith)
      (show (m, s).1 < 23 / 4 by linarith)
    have hT : |m| < 9 / 4 := abs_lt.2 ⟨h, h'⟩
    have b0 := abs_lt.1 (abs_smoothingStrip_lt (d := 2) (d' := 3) (Or.inl (by decide)) hT hs 0)
    have b1 := abs_lt.1 (abs_smoothingStrip_lt (d := 2) (d' := 3) (Or.inl (by decide)) hT hs 1)
    refine Or.inr (Or.inl ⟨hT, e, ?_, ?_, ?_⟩)
    · rw [e, cornerArc_apply_one]
      linarith [b0.1]
    · rw [e, cornerArc_apply_one]
      linarith [b0.2]
    · rw [e, cornerArc_apply_zero]
      linarith [b1.1]
  rcases lt_or_ge m (95 / 4) with h'' | h''
  · have e := cornerStrandTwo_eq_finger hs2 (show 7 / 4 < (m, s).1 by linarith)
      (show (m, s).1 < 255 / 4 by linarith)
    refine Or.inr (Or.inr (Or.inl ⟨h', h'', e, ?_, ?_, ?_⟩))
    · rw [e, cornerFinger_apply_zero]
      show -(443 / 160) ≤ -(14 / 5) + 1 / 20 * ((m + 1 / 4) / 4)
      linarith
    · rw [e, cornerFinger_apply_zero]
      show -(14 / 5) + 1 / 20 * ((m + 1 / 4) / 4) < -(5 / 2)
      linarith
    · rw [e]
      have := (cornerFinger_one_mem (q := ((m + 1 / 4) / 4, s)) hs).1
      linarith
  · have e := cornerStrandTwo_eq_exit hs2 (show 31 / 4 < (m, s).1 by linarith)
    refine Or.inr (Or.inr (Or.inr ⟨h'', e, ?_⟩))
    rw [e]
    show -(5 / 2) ≤ smoothingStrip (axis 2) (axis 1) ((m + 1 / 4) / 80 - 51 / 20, s) 0 ∧
      -(5 / 2) ≤ smoothingStrip (axis 2) (axis 1) ((m + 1 / 4) / 80 - 51 / 20, s) 1
    rcases le_or_gt ((m + 1 / 4) / 80 - 51 / 20) (9 / 4) with hT | hT
    · have hmem : smoothingStrip (axis 2) (axis 1) ((m + 1 / 4) / 80 - 51 / 20, s) ∈
          smoothingRegion (axis 2) (axis 1) ∩ crossBox := by
        rw [← image_smoothingStrip (Or.inr (by decide))]
        exact mem_image_of_mem _ ⟨⟨by linarith, hT⟩, abs_le.1 hs⟩
      exact ⟨(abs_le.1 (hmem.2 0)).1, (abs_le.1 (hmem.2 1)).1⟩
    · rw [smoothingStrip_of_ge (Or.inr (by decide)) (by linarith) hs, flatEnd_axis_one]
      have hs' := abs_le.1 hs
      constructor
      · show -(5 / 2) ≤ -(s / 4)
        linarith [hs'.2]
      · show -(5 / 2) ≤ (m + 1 / 4) / 80 - 51 / 20 + 1 / 4
        linarith

/-- **The plan of the strand is injective** on the closed strip `|s| ≤ 1`. -/
theorem cornerStrandTwo_plan_inj {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h0 : cornerStrandTwo q 0 = cornerStrandTwo q' 0)
    (h1 : cornerStrandTwo q 1 = cornerStrandTwo q' 1) : q = q' := by
  rcases cornerStrandTwo_zone hq with ⟨hm, e, b⟩ | ⟨hm, e, b1, b2, b3⟩ |
      ⟨hm1, hm2, e, b1, b2, b3⟩ | ⟨hm, e, b1, b2⟩ <;>
    rcases cornerStrandTwo_zone hq' with ⟨hm', e', b'⟩ | ⟨hm', e', b1', b2', b3'⟩ |
      ⟨hm1', hm2', e', b1', b2', b3'⟩ | ⟨hm', e', b1', b2'⟩ <;>
    first
    | (exfalso; linarith)
    | skip
  · rw [e, e'] at h0 h1
    have h2 := cornerSag_plan_inj h0 h1
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact Prod.ext (by linarith) h4
  · rw [e, e'] at h0 h1
    exact cornerArc_plan_inj (Or.inl (by decide)) hq hq' h0 h1
  · rw [e, e'] at h0 h1
    have h2 := cornerFinger_plan_inj h0 h1
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact Prod.ext (by linarith) h4
  · rw [e, e'] at h0 h1
    have he : smoothingStrip (axis 2) (axis 1) ((q.1 + 1 / 4) / 80 - 51 / 20, q.2) =
        smoothingStrip (axis 2) (axis 1) ((q'.1 + 1 / 4) / 80 - 51 / 20, q'.2) := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · rfl
    obtain ⟨e1, e2⟩ := smoothingStrip_inj (Or.inr (by decide)) hq hq' he
    exact Prod.ext (by linarith) e2

/-! ### The strand is an immersion, seen from above -/

/-- The direction `axis 1` is `(0, 1)`. -/
private theorem axis_one : axis 1 = (0, 1) := rfl

/-- The direction `axis 2` is `(-1, 0)`. -/
private theorem axis_two : axis 2 = (-1, 0) := rfl

/-- The direction `axis 3` is `(0, -1)`. -/
private theorem axis_three : axis 3 = (0, -1) := rfl

/-- The affine change of parameter `m ↦ (m - 1/4) / 4` of the sag has derivative `1/4` at every
point. -/
private theorem hasDerivAt_sagClock (m : ℝ) :
    HasDerivAt (fun m : ℝ => (m - 1 / 4) / 4) (1 / 4) m :=
  ((hasDerivAt_id' m).sub_const (1 / 4)).div_const 4

/-- The affine change of parameter `m ↦ (m + 1/4) / 4` of the finger has derivative `1/4` at every
point. -/
private theorem hasDerivAt_fingerClock (m : ℝ) :
    HasDerivAt (fun m : ℝ => (m + 1 / 4) / 4) (1 / 4) m :=
  ((hasDerivAt_id' m).add_const (1 / 4)).div_const 4

/-- The affine change of parameter `m ↦ (m + 1/4) / 80 - 51/20` of the last piece has derivative
`1/80` at every point. -/
private theorem hasDerivAt_exitClock (m : ℝ) :
    HasDerivAt (fun m : ℝ => (m + 1 / 4) / 80 - 51 / 20) (1 / 80) m :=
  (((hasDerivAt_id' m).add_const (1 / 4)).div_const 80).sub_const (51 / 20)

/-- The strand is an immersion on the closed strip `|s| ≤ 1`. -/
theorem injective_fderiv_cornerStrandTwo {q : ℝ × ℝ} (hq : |q.2| ≤ 1) :
    Function.Injective (fderiv ℝ cornerStrandTwo q) := by
  obtain ⟨m, s⟩ := q
  have hs : |s| ≤ 1 := hq
  have hs2 : |(m, s).2| < 2 := lt_of_le_of_lt hq (by norm_num)
  rcases lt_or_ge m (-2) with h | h
  · rw [(cornerStrandTwo_eventuallyEq_sag hs2 (show (m, s).1 < -(7 / 4) by linarith)).fderiv_eq]
    exact injective_fderiv_clock (Q := cornerSag) (α := fun m : ℝ => (m - 1 / 4) / 4)
      (contDiff_cornerSag.differentiable (by simp) _) (hasDerivAt_sagClock m).differentiableAt
      (by rw [(hasDerivAt_sagClock m).deriv]; norm_num) (injective_fderiv_cornerSag _ _)
  rcases lt_or_ge m 2 with h' | h'
  · rw [(cornerStrandTwo_eventuallyEq_arc hs2 (show -(23 / 4) < (m, s).1 by linarith)
      (show (m, s).1 < 23 / 4 by linarith)).fderiv_eq]
    exact injective_fderiv_cornerArc (Or.inl (by decide)) hs
  rcases lt_or_ge m 10 with h'' | h''
  · rw [(cornerStrandTwo_eventuallyEq_finger hs2 (show 7 / 4 < (m, s).1 by linarith)
      (show (m, s).1 < 255 / 4 by linarith)).fderiv_eq]
    exact injective_fderiv_clock (Q := cornerFinger) (α := fun m : ℝ => (m + 1 / 4) / 4)
      (contDiff_cornerFinger.differentiable (by simp) _)
      (hasDerivAt_fingerClock m).differentiableAt
      (by rw [(hasDerivAt_fingerClock m).deriv]; norm_num) (injective_fderiv_cornerFinger _ _)
  · rw [(cornerStrandTwo_eventuallyEq_exit hs2 (show 31 / 4 < (m, s).1 by linarith)).fderiv_eq]
    exact injective_fderiv_clock (Q := smoothingStrip (axis 2) (axis 1))
      (α := fun m : ℝ => (m + 1 / 4) / 80 - 51 / 20)
      ((contDiff_smoothingStrip _ _).differentiable (by simp) _)
      (hasDerivAt_exitClock m).differentiableAt
      (by rw [(hasDerivAt_exitClock m).deriv]; norm_num)
      (injective_fderiv_smoothingStrip (Or.inr (by decide)) hs)

/-- The velocity of the core and the transverse derivative of a strand which is, near a point of
its core, a piece run through with a clock. -/
private theorem core_of_piece {σ B : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {α : ℝ → ℝ} {c m : ℝ}
    (hσ : DifferentiableAt ℝ σ (m, 0)) (hB : ContDiff ℝ ∞ B) (hα : HasDerivAt α c m)
    (h : σ =ᶠ[𝓝 (m, 0)] fun p => B (α p.1, p.2)) (k : Fin 3) :
    deriv (fun τ => σ (τ, 0) k) m = c * deriv (fun τ => B (τ, 0) k) (α m) ∧
      fderiv ℝ σ (m, 0) (0, 1) k = fderiv ℝ B (α m, 0) (0, 1) k := by
  have hB' : DifferentiableAt ℝ B (α m, 0) := hB.differentiable (by simp) _
  constructor
  · rw [deriv_core_eq_of_eventuallyEq hσ h k, ← hα.deriv]
    exact deriv_core_comp_clock hB' hα.differentiableAt k
  · rw [h.fderiv_eq, fderiv_transverse_comp_clock hB' hα.differentiableAt]

/-- **The core of the strand never runs southwards**: its velocity has a positive northward
component, or it is not vertical. -/
theorem cornerStrandTwo_vel (m : ℝ) :
    0 < deriv (fun τ => cornerStrandTwo (τ, 0) 1) m ∨
      deriv (fun τ => cornerStrandTwo (τ, 0) 0) m ≠ 0 := by
  have hd : DifferentiableAt ℝ cornerStrandTwo (m, 0) :=
    contDiff_cornerStrandTwo.differentiable (by simp) _
  have hs2 : |((m, 0) : ℝ × ℝ).2| < 2 := by norm_num
  rcases lt_or_ge m (-2) with h | h
  · have hg := cornerStrandTwo_eventuallyEq_sag hs2 (show ((m, 0) : ℝ × ℝ).1 < -(7 / 4) by
      linarith)
    rw [(core_of_piece hd contDiff_cornerSag (hasDerivAt_sagClock m) hg 1).1,
      deriv_cornerSag_core_one]
    exact Or.inl (by norm_num)
  rcases lt_or_ge m 2 with h' | h'
  · have hg := cornerStrandTwo_eventuallyEq_arc hs2 (show -(23 / 4) < ((m, 0) : ℝ × ℝ).1 by
      linarith) (show ((m, 0) : ℝ × ℝ).1 < 23 / 4 by linarith)
    rw [deriv_core_eq_of_eventuallyEq hd hg 1, deriv_core_eq_of_eventuallyEq hd hg 0,
      deriv_cornerArc_core_one, deriv_cornerArc_core_zero]
    have hv := smoothingStrip_vel_entry (d := 2) (d' := 3) (Or.inl (by decide)) m
    generalize deriv (fun τ => smoothingStrip (axis 2) (axis 3) (τ, 0) 0) m = a at hv ⊢
    generalize deriv (fun τ => smoothingStrip (axis 2) (axis 3) (τ, 0) 1) m = b at hv ⊢
    rw [axis_two, axis_three] at hv
    rcases hv with hv | hv
    · exact Or.inl (by linarith)
    · refine Or.inr fun h0 => hv ?_
      linarith
  rcases lt_or_ge m 10 with h'' | h''
  · have hg := cornerStrandTwo_eventuallyEq_finger hs2 (show 7 / 4 < ((m, 0) : ℝ × ℝ).1 by
      linarith) (show ((m, 0) : ℝ × ℝ).1 < 255 / 4 by linarith)
    rw [(core_of_piece hd contDiff_cornerFinger (hasDerivAt_fingerClock m) hg 0).1,
      deriv_cornerFinger_core_zero]
    exact Or.inr (by norm_num)
  · have hg := cornerStrandTwo_eventuallyEq_exit hs2 (show 31 / 4 < ((m, 0) : ℝ × ℝ).1 by
      linarith)
    rw [(core_of_piece hd (contDiff_smoothingStrip _ _) (hasDerivAt_exitClock m) hg 1).1,
      (core_of_piece hd (contDiff_smoothingStrip _ _) (hasDerivAt_exitClock m) hg 0).1]
    have hv := smoothingStrip_vel_exit (d := 2) (d' := 1) (Or.inr (by decide))
      ((m + 1 / 4) / 80 - 51 / 20)
    generalize deriv (fun τ => smoothingStrip (axis 2) (axis 1) (τ, 0) 0)
      ((m + 1 / 4) / 80 - 51 / 20) = a at hv ⊢
    generalize deriv (fun τ => smoothingStrip (axis 2) (axis 1) (τ, 0) 1)
      ((m + 1 / 4) / 80 - 51 / 20) = b at hv ⊢
    rw [axis_two, axis_one] at hv
    rcases hv with hv | hv
    · exact Or.inl (by linarith)
    · refine Or.inr fun h0 => hv ?_
      linarith

/-- **The strand is seen from above**: along its core the plan of the transverse derivative is
on the left of the velocity. -/
theorem cornerStrandTwo_left (m : ℝ) :
    0 < deriv (fun τ => cornerStrandTwo (τ, 0) 0) m * fderiv ℝ cornerStrandTwo (m, 0) (0, 1) 1 -
      deriv (fun τ => cornerStrandTwo (τ, 0) 1) m *
        fderiv ℝ cornerStrandTwo (m, 0) (0, 1) 0 := by
  have hd : DifferentiableAt ℝ cornerStrandTwo (m, 0) :=
    contDiff_cornerStrandTwo.differentiable (by simp) _
  have hs2 : |((m, 0) : ℝ × ℝ).2| < 2 := by norm_num
  rcases lt_or_ge m (-2) with h | h
  · have hg := cornerStrandTwo_eventuallyEq_sag hs2 (show ((m, 0) : ℝ × ℝ).1 < -(7 / 4) by
      linarith)
    obtain ⟨e0, f0⟩ := core_of_piece hd contDiff_cornerSag (hasDerivAt_sagClock m) hg 0
    obtain ⟨e1, f1⟩ := core_of_piece hd contDiff_cornerSag (hasDerivAt_sagClock m) hg 1
    rw [e0, e1, f0, f1]
    have := cornerSag_left ((m - 1 / 4) / 4)
    linarith
  rcases lt_or_ge m 2 with h' | h'
  · have hg := cornerStrandTwo_eventuallyEq_arc hs2 (show -(23 / 4) < ((m, 0) : ℝ × ℝ).1 by
      linarith) (show ((m, 0) : ℝ × ℝ).1 < 23 / 4 by linarith)
    rw [deriv_core_eq_of_eventuallyEq hd hg 1, deriv_core_eq_of_eventuallyEq hd hg 0, hg.fderiv_eq,
      deriv_cornerArc_core_one, deriv_cornerArc_core_zero, fderiv_cornerArc_zero,
      fderiv_cornerArc_one]
    have := smoothingStrip_plan_det_pos (d := 2) (d' := 3) (Or.inl (by decide)) m
    linarith
  rcases lt_or_ge m 10 with h'' | h''
  · have hg := cornerStrandTwo_eventuallyEq_finger hs2 (show 7 / 4 < ((m, 0) : ℝ × ℝ).1 by
      linarith) (show ((m, 0) : ℝ × ℝ).1 < 255 / 4 by linarith)
    obtain ⟨e0, f0⟩ := core_of_piece hd contDiff_cornerFinger (hasDerivAt_fingerClock m) hg 0
    obtain ⟨e1, f1⟩ := core_of_piece hd contDiff_cornerFinger (hasDerivAt_fingerClock m) hg 1
    rw [e0, e1, f0, f1]
    have := cornerFinger_left ((m + 1 / 4) / 4)
    linarith
  · have hg := cornerStrandTwo_eventuallyEq_exit hs2 (show 31 / 4 < ((m, 0) : ℝ × ℝ).1 by
      linarith)
    obtain ⟨e0, f0⟩ := core_of_piece hd (contDiff_smoothingStrip _ _) (hasDerivAt_exitClock m)
      hg 0
    obtain ⟨e1, f1⟩ := core_of_piece hd (contDiff_smoothingStrip _ _) (hasDerivAt_exitClock m)
      hg 1
    rw [e0, e1, f0, f1]
    have := smoothingStrip_plan_det_pos (d := 2) (d' := 1) (Or.inr (by decide))
      ((m + 1 / 4) / 80 - 51 / 20)
    linarith

end Skein.KCF
