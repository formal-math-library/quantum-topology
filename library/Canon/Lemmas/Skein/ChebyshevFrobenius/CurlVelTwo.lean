/-
The quadrant of the velocity of the core of the second strand of the `0`-smoothing of the
corner model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcImage
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcQuadrant
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerDipHeading
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands

/-!
# The velocity of the core of the second strand of the `0`-smoothing of the corner model

In the corner model of the finger move the second strand of the `0`-smoothing of the new crossing,
`Skein.KCF.cornerZeroTwo`, runs from the eastern to the northern face of the cube and makes one
full turn on its way: its core heads west along the eastern arm, south along the southern arm and
down the sag, east through the ball of the new crossing and along the bottom of the finger,
north up the finger, east along the western arm and north along the northern arm.  This file
gives the closed quadrant of the plane into which the velocity of the core points, zone by zone,
and what such a velocity is in a cell around a corner (`Skein.KCF.cornerPlan`): whether it
points forwards or backwards along the levels of the cell, and to which side of them.

## Main statements

* `Skein.KCF.cornerHeading_of_nonpos`, `Skein.KCF.cornerHeading_of_nonneg`,
  `Skein.KCF.cornerHeading_of_nonneg_of_nonpos`, `Skein.KCF.cornerHeading_of_eq_zero`: the
  heading, in a cell around a corner, of a velocity of the plane in a given quadrant.
* `Skein.KCF.cornerZeroTwo_vel_east`, `Skein.KCF.cornerZeroTwo_vel_sag`,
  `Skein.KCF.cornerZeroTwo_vel_bottom`, `Skein.KCF.cornerZeroTwo_vel_cross`,
  `Skein.KCF.cornerZeroTwo_vel_finger`, `Skein.KCF.cornerZeroTwo_vel_north`,
  `Skein.KCF.cornerZeroTwo_vel_arm`: the quadrant of the velocity of the core of the strand, zone
  by zone.
* `Skein.KCF.cornerZeroTwo_cross_lt`: in the ball of the new crossing the core is far from the
  eastern and from the northern face of the cube.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The heading of a velocity in a cell around a corner -/

section Heading

variable {R : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ} {μ ν σ τ x' y' : ℝ}

/-- Let the derivative of a plan `R` at `q` have the normal form of a cell around a corner:
`∂R/∂X = (μ (σ - 1), μ (σ + 1))` and `∂R/∂Y = (-ν (2 + (1 - σ) τ), -ν (2 - (1 + σ) τ))` with
`μ, ν > 0` and `|σ| ≤ 1`.  A nonzero velocity `(x', y')` of the plane with `x' ≤ 0` and `y' ≤ 0`
has, in the coordinates of the cell, a nonzero component along the levels or a positive
component across them: it never points straight towards the lower levels. -/
theorem cornerHeading_of_nonpos (hμ : 0 < μ) (hν : 0 < ν) (hσ : |σ| ≤ 1)
    (h10 : fderiv ℝ R q (1, 0) = (μ * (σ - 1), μ * (σ + 1)))
    (h01 : fderiv ℝ R q (0, 1) = (-(ν * (2 + (1 - σ) * τ)), -(ν * (2 - (1 + σ) * τ))))
    (hx : x' ≤ 0) (hy : y' ≤ 0) (hxy : x' ≠ 0 ∨ y' ≠ 0) :
    x' * (fderiv ℝ R q (0, 1)).2 - y' * (fderiv ℝ R q (0, 1)).1 ≠ 0 ∨
      0 < (fderiv ℝ R q (1, 0)).1 * y' - (fderiv ℝ R q (1, 0)).2 * x' := by
  rw [h10, h01]
  simp only
  obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσ
  by_cases hU : 0 < μ * (σ - 1) * y' - μ * (σ + 1) * x'
  · exact Or.inr hU
  left
  have h1 : 0 ≤ (1 - σ) * (-y') := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 + σ) * (-x') := mul_nonneg (by linarith) (by linarith)
  have h4 : (1 - σ) * (-y') + (1 + σ) * (-x') ≤ 0 := by
    by_contra hc
    have := mul_pos hμ (not_le.1 hc)
    exact hU (by linarith)
  have h5 : (1 - σ) * y' = 0 := by linarith
  have h6 : (1 + σ) * x' = 0 := by linarith
  have e : x' * -(ν * (2 - (1 + σ) * τ)) - y' * -(ν * (2 + (1 - σ) * τ)) = 2 * ν * (y' - x') := by
    linear_combination ν * τ * h6 + ν * τ * h5
  rw [e]
  refine mul_ne_zero (mul_ne_zero two_ne_zero hν.ne') ?_
  by_cases hx0 : x' = 0
  · rw [hx0, sub_zero]
    exact hxy.resolve_left (fun h => h hx0)
  · have hs : 1 + σ = 0 := (mul_eq_zero.1 h6).resolve_right hx0
    have hy0 : y' = 0 := (mul_eq_zero.1 h5).resolve_left (by linarith)
    rw [hy0, zero_sub]
    exact neg_ne_zero.2 hx0

/-- In a cell around a corner a nonzero velocity `(x', y')` of the plane with `0 ≤ x'` and
`0 ≤ y'` has, in the coordinates of the cell, a nonzero component along the levels or a negative
component across them: it never points straight towards the higher levels. -/
theorem cornerHeading_of_nonneg (hμ : 0 < μ) (hν : 0 < ν) (hσ : |σ| ≤ 1)
    (h10 : fderiv ℝ R q (1, 0) = (μ * (σ - 1), μ * (σ + 1)))
    (h01 : fderiv ℝ R q (0, 1) = (-(ν * (2 + (1 - σ) * τ)), -(ν * (2 - (1 + σ) * τ))))
    (hx : 0 ≤ x') (hy : 0 ≤ y') (hxy : x' ≠ 0 ∨ y' ≠ 0) :
    x' * (fderiv ℝ R q (0, 1)).2 - y' * (fderiv ℝ R q (0, 1)).1 ≠ 0 ∨
      (fderiv ℝ R q (1, 0)).1 * y' - (fderiv ℝ R q (1, 0)).2 * x' < 0 := by
  rcases cornerHeading_of_nonpos hμ hν hσ h10 h01 (x' := -x') (y' := -y') (by linarith)
    (by linarith) (by simpa using hxy) with h | h
  · exact Or.inl fun h0 => h (by linarith)
  · exact Or.inr (by linarith)

/-- In a cell around a corner, where the spread of the levels is neither closed nor fully open
(`-1 < τ < 1`), a nonzero velocity `(x', y')` of the plane with `0 ≤ x'` and `y' ≤ 0` has, in
the coordinates of the cell, a negative component along the levels: it points backwards. -/
theorem cornerHeading_of_nonneg_of_nonpos (hν : 0 < ν) (hσ : |σ| ≤ 1) (hτ1 : -1 < τ)
    (hτ2 : τ < 1)
    (h01 : fderiv ℝ R q (0, 1) = (-(ν * (2 + (1 - σ) * τ)), -(ν * (2 - (1 + σ) * τ))))
    (hx : 0 ≤ x') (hy : y' ≤ 0) (hxy : x' ≠ 0 ∨ y' ≠ 0) :
    x' * (fderiv ℝ R q (0, 1)).2 - y' * (fderiv ℝ R q (0, 1)).1 < 0 := by
  rw [h01]
  simp only
  obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσ
  have hA : 0 < 2 + (1 - σ) * τ := by nlinarith
  have hB : 0 < 2 - (1 + σ) * τ := by nlinarith
  have h1 : 0 ≤ x' * (ν * (2 - (1 + σ) * τ)) := mul_nonneg hx (mul_pos hν hB).le
  have h2 : y' * (ν * (2 + (1 - σ) * τ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hy (mul_pos hν hA).le
  rcases hxy with h | h
  · have := mul_pos (lt_of_le_of_ne hx (Ne.symm h)) (mul_pos hν hB)
    linarith
  · have := mul_neg_of_neg_of_pos (lt_of_le_of_ne hy h) (mul_pos hν hA)
    linarith

/-- In a cell around a corner, beyond the rounding of the corner on the side of the second axis
(`σ = 1`), the component along the levels of a velocity `(0, y')` of the plane is `2 ν y'`, up
to the positive factor of the determinant of the plan. -/
theorem cornerHeading_of_eq_zero (hx : x' = 0) (hσ : σ = 1)
    (h01 : fderiv ℝ R q (0, 1) = (-(ν * (2 + (1 - σ) * τ)), -(ν * (2 - (1 + σ) * τ)))) :
    x' * (fderiv ℝ R q (0, 1)).2 - y' * (fderiv ℝ R q (0, 1)).1 = 2 * ν * y' := by
  rw [h01, hx, hσ]
  simp only
  ring

end Heading

/-! ### The bottom of the sag -/

/-- On its bottom the core of the sag does not move sideways. -/
theorem deriv_cornerSag_core_zero_of_abs_lt {τ : ℝ} (hτ : |τ| < 3 / 2) :
    deriv (fun τ => cornerSag (τ, 0) 0) τ = 0 := by
  have h : (fun τ : ℝ => cornerSag (τ, 0) 0) =ᶠ[𝓝 τ] fun _ => -(14 / 5) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (show τ ∈ {x : ℝ | |x| < 3 / 2} from hτ)] with x hx
    rw [cornerSag_of_abs_le (le_of_lt hx)]
    simp
  rw [h.deriv_eq]
  exact deriv_const _ _

/-! ### The velocity of the core of the strand, zone by zone -/

/-- The direction `axis 0` is `(1, 0)`. -/
private theorem axis_zero : axis 0 = (1, 0) := rfl

/-- The direction `axis 1` is `(0, 1)`. -/
private theorem axis_one : axis 1 = (0, 1) := rfl

/-- The direction `axis 2` is `(-1, 0)`. -/
private theorem axis_two : axis 2 = (-1, 0) := rfl

/-- The direction `axis 3` is `(0, -1)`. -/
private theorem axis_three : axis 3 = (0, -1) := rfl

/-- On the eastern arm and around the corner of the flat cross the core of the strand runs west
and south. -/
theorem cornerZeroTwo_vel_east {m : ℝ} (h : m < -(31 / 4)) :
    deriv (fun τ => cornerZeroTwo (τ, 0) 0) m ≤ 0 ∧
      deriv (fun τ => cornerZeroTwo (τ, 0) 1) m ≤ 0 ∧
      (deriv (fun τ => cornerZeroTwo (τ, 0) 0) m ≠ 0 ∨
        deriv (fun τ => cornerZeroTwo (τ, 0) 1) m ≠ 0) := by
  have hg : cornerZeroTwo =ᶠ[𝓝 (m, 0)]
      fun p => smoothingStrip (axis 0) (axis 3) (1 / 80 * p.1 + 815 / 320, 1 * p.2) := by
    refine (cornerZeroTwo_eventuallyEq_east (q := (m, 0)) (by norm_num) h).trans
      (Filter.Eventually.of_forall fun p => ?_)
    show smoothingStrip (axis 0) (axis 3) ((p.1 + 815 / 4) / 80, p.2) =
      smoothingStrip (axis 0) (axis 3) (1 / 80 * p.1 + 815 / 320, 1 * p.2)
    rw [one_mul]
    congr 2
    ring
  rw [deriv_core_of_eventuallyEq (contDiff_smoothingStrip _ _) hg 0,
    deriv_core_of_eventuallyEq (contDiff_smoothingStrip _ _) hg 1]
  obtain ⟨a, b, ha, hb, hab, e0, e1⟩ :=
    smoothingStrip_vel_quadrant (axis 0) (axis 3) (1 / 80 * m + 815 / 320)
  rw [e0, e1, axis_zero, axis_three]
  simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg]
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases ha0 : a = 0
  · exact Or.inr (by linarith)
  · exact Or.inl (mul_ne_zero (by norm_num) ha0)

/-- The germ of the strand on the sag, with the sag run through backwards. -/
private theorem cornerZeroTwo_germ_sag {m : ℝ} (h1 : -(255 / 4) < m) (h2 : m < -(7 / 4)) :
    cornerZeroTwo =ᶠ[𝓝 (m, 0)] fun p => cornerSag (-(1 / 4) * p.1 + 1 / 16, -1 * p.2) := by
  refine (cornerZeroTwo_eventuallyEq_sag (q := (m, 0)) (by norm_num) h1 h2).trans
    (Filter.Eventually.of_forall fun p => ?_)
  show cornerSag ((1 / 4 - p.1) / 4, -p.2) = cornerSag (-(1 / 4) * p.1 + 1 / 16, -1 * p.2)
  rw [neg_one_mul]
  congr 2
  ring

/-- Down the sag the core of the strand runs south and west. -/
theorem cornerZeroTwo_vel_sag {m : ℝ} (h1 : -(255 / 4) < m) (h2 : m < -(7 / 4)) :
    deriv (fun τ => cornerZeroTwo (τ, 0) 0) m ≤ 0 ∧
      deriv (fun τ => cornerZeroTwo (τ, 0) 1) m < 0 := by
  have hg := cornerZeroTwo_germ_sag h1 h2
  rw [deriv_core_of_eventuallyEq contDiff_cornerSag hg 0,
    deriv_core_of_eventuallyEq contDiff_cornerSag hg 1, deriv_cornerSag_core_one]
  have := deriv_cornerSag_core_zero_nonneg (t := -(1 / 4) * m + 1 / 16) (by linarith)
  exact ⟨by linarith, by norm_num⟩

/-- On the bottom of the sag the core of the strand runs south, along the line `x = -14/5`. -/
theorem cornerZeroTwo_vel_bottom {m : ℝ} (h1 : -(23 / 4) < m) (h2 : m < -(7 / 4)) :
    deriv (fun τ => cornerZeroTwo (τ, 0) 0) m = 0 ∧
      deriv (fun τ => cornerZeroTwo (τ, 0) 1) m < 0 ∧
      cornerZeroTwo (m, 0) 0 = -(14 / 5) ∧
      cornerZeroTwo (m, 0) 1 = -(14 / 5) + (1 / 4 - m) / 80 := by
  have hg := cornerZeroTwo_germ_sag (m := m) (by linarith) h2
  have hτ : |-(1 / 4) * m + 1 / 16| < 3 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [deriv_core_of_eventuallyEq contDiff_cornerSag hg 0,
    deriv_core_of_eventuallyEq contDiff_cornerSag hg 1, deriv_cornerSag_core_one,
    deriv_cornerSag_core_zero_of_abs_lt hτ, hg.eq_of_nhds, cornerSag_of_abs_le (le_of_lt hτ)]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · show -(14 / 5) - -1 * (0 : ℝ) / 320 = -(14 / 5)
    norm_num
  · show -(14 / 5) + (-(1 / 4) * m + 1 / 16) / 20 = -(14 / 5) + (1 / 4 - m) / 80
    ring

/-- In the ball of the new crossing the core of the strand runs south and east. -/
theorem cornerZeroTwo_vel_cross {m : ℝ} (h1 : -(23 / 4) < m) (h2 : m < 23 / 4) :
    0 ≤ deriv (fun τ => cornerZeroTwo (τ, 0) 0) m ∧
      deriv (fun τ => cornerZeroTwo (τ, 0) 1) m ≤ 0 ∧
      (deriv (fun τ => cornerZeroTwo (τ, 0) 0) m ≠ 0 ∨
        deriv (fun τ => cornerZeroTwo (τ, 0) 1) m ≠ 0) := by
  have hd : DifferentiableAt ℝ cornerZeroTwo (m, 0) :=
    contDiff_cornerZeroTwo.differentiable (by simp) _
  have hg := cornerZeroTwo_eventuallyEq_cross (q := (m, 0)) (by norm_num) h1 h2
  rw [deriv_core_eq_of_eventuallyEq hd hg 0, deriv_core_eq_of_eventuallyEq hd hg 1,
    deriv_cornerArc_core_zero, deriv_cornerArc_core_one]
  obtain ⟨a, b, ha, hb, hab, e0, e1⟩ := smoothingStrip_vel_quadrant (axis 0) (axis 3) m
  rw [e0, e1, axis_zero, axis_three]
  simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg]
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases ha0 : a = 0
  · exact Or.inl (by linarith)
  · exact Or.inr (mul_ne_zero (by norm_num) ha0)

/-- In the ball of the new crossing the core of the strand is far from the eastern and from the
northern face of the cube. -/
theorem cornerZeroTwo_cross_lt {m : ℝ} (h : |m| ≤ 11 / 4) :
    cornerZeroTwo (m, 0) 0 < 59 / 20 ∧ cornerZeroTwo (m, 0) 1 < 59 / 20 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hg := cornerZeroTwo_eventuallyEq_cross (q := (m, 0)) (by norm_num)
    (show -(23 / 4) < m by linarith) (show m < 23 / 4 by linarith)
  have hmem : smoothingStrip (axis 0) (axis 3) (m, 0) ∈ standardBall :=
    ((image_smoothingStrip_standardBall (d := 0) (d' := 3) (Or.inr rfl)).subset
      ⟨(m, 0), ⟨⟨h1, h2⟩, by norm_num, by norm_num⟩, rfl⟩).2
  have b0 := abs_le.1 (hmem 0)
  have b1 := abs_le.1 (hmem 1)
  rw [hg.eq_of_nhds, cornerArc_apply_zero, cornerArc_apply_one]
  exact ⟨by linarith, by linarith⟩

/-- The germ of the strand on the finger. -/
private theorem cornerZeroTwo_germ_finger {m : ℝ} (h1 : 7 / 4 < m) (h2 : m < 255 / 4) :
    cornerZeroTwo =ᶠ[𝓝 (m, 0)] fun p => cornerFinger (1 / 4 * p.1 + 1 / 16, 1 * p.2) := by
  refine (cornerZeroTwo_eventuallyEq_finger (q := (m, 0)) (by norm_num) h1 h2).trans
    (Filter.Eventually.of_forall fun p => ?_)
  show cornerFinger ((p.1 + 1 / 4) / 4, p.2) = cornerFinger (1 / 4 * p.1 + 1 / 16, 1 * p.2)
  rw [one_mul]
  congr 2
  ring

/-- Up the finger the core of the strand runs east and north. -/
theorem cornerZeroTwo_vel_finger {m : ℝ} (h1 : 7 / 4 < m) (h2 : m < 255 / 4) :
    0 < deriv (fun τ => cornerZeroTwo (τ, 0) 0) m ∧
      0 ≤ deriv (fun τ => cornerZeroTwo (τ, 0) 1) m := by
  have hg := cornerZeroTwo_germ_finger h1 h2
  rw [deriv_core_of_eventuallyEq contDiff_cornerFinger hg 0,
    deriv_core_of_eventuallyEq contDiff_cornerFinger hg 1, deriv_cornerFinger_core_zero]
  have := deriv_cornerFinger_core_one_nonneg (t := 1 / 4 * m + 1 / 16) (by linarith)
  exact ⟨by norm_num, by linarith⟩

/-- The germ of the strand on the western arm, around the corner of the flat cross and on the
northern arm. -/
private theorem cornerZeroTwo_germ_north {m : ℝ} (h : 31 / 4 < m) :
    cornerZeroTwo =ᶠ[𝓝 (m, 0)]
      fun p => smoothingStrip (axis 2) (axis 1) (1 / 80 * p.1 + -(815 / 320), 1 * p.2) := by
  refine (cornerZeroTwo_eventuallyEq_north (q := (m, 0)) (by norm_num) h).trans
    (Filter.Eventually.of_forall fun p => ?_)
  show smoothingStrip (axis 2) (axis 1) ((p.1 - 815 / 4) / 80, p.2) =
    smoothingStrip (axis 2) (axis 1) (1 / 80 * p.1 + -(815 / 320), 1 * p.2)
  rw [one_mul]
  congr 2
  ring

/-- On the western arm and around the corner of the flat cross the core of the strand runs east
and north. -/
theorem cornerZeroTwo_vel_north {m : ℝ} (h : 31 / 4 < m) :
    0 ≤ deriv (fun τ => cornerZeroTwo (τ, 0) 0) m ∧
      0 ≤ deriv (fun τ => cornerZeroTwo (τ, 0) 1) m ∧
      (deriv (fun τ => cornerZeroTwo (τ, 0) 0) m ≠ 0 ∨
        deriv (fun τ => cornerZeroTwo (τ, 0) 1) m ≠ 0) := by
  have hg := cornerZeroTwo_germ_north h
  rw [deriv_core_of_eventuallyEq (contDiff_smoothingStrip _ _) hg 0,
    deriv_core_of_eventuallyEq (contDiff_smoothingStrip _ _) hg 1]
  obtain ⟨a, b, ha, hb, hab, e0, e1⟩ :=
    smoothingStrip_vel_quadrant (axis 2) (axis 1) (1 / 80 * m + -(815 / 320))
  rw [e0, e1, axis_two, axis_one]
  simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg]
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases ha0 : a = 0
  · exact Or.inr (by linarith)
  · exact Or.inl fun h0 => ha0 (by linarith)

/-- On the northern arm the core of the strand runs north, along the line `x = 0`. -/
theorem cornerZeroTwo_vel_arm {m : ℝ} (h : 1215 / 4 < m) :
    deriv (fun τ => cornerZeroTwo (τ, 0) 0) m = 0 ∧
      0 < deriv (fun τ => cornerZeroTwo (τ, 0) 1) m ∧
      cornerZeroTwo (m, 0) 0 = 0 ∧ cornerZeroTwo (m, 0) 1 = (m - 815 / 4) / 80 + 1 / 4 := by
  have hg := cornerZeroTwo_germ_north (m := m) (by linarith)
  have hT : 5 / 4 < 1 / 80 * m + -(815 / 320) := by linarith
  have hflat : ∀ τ : ℝ, 5 / 4 < τ →
      smoothingStrip (axis 2) (axis 1) (τ, 0) = !₂[0, τ + 1 / 4, 0] := by
    intro τ hτ
    rw [smoothingStrip_of_ge_wide (d := 2) (d' := 1) (Or.inr (by decide))
      (by norm_num; linarith)]
    ext i
    fin_cases i <;> simp [flatEnd, axis]
  have h0 : (fun τ : ℝ => smoothingStrip (axis 2) (axis 1) (τ, 0) 0) =ᶠ[𝓝 (1 / 80 * m +
      -(815 / 320))] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hT] with τ hτ
    rw [hflat τ hτ]
    rfl
  have h1 : (fun τ : ℝ => smoothingStrip (axis 2) (axis 1) (τ, 0) 1) =ᶠ[𝓝 (1 / 80 * m +
      -(815 / 320))] fun τ => τ + 1 / 4 := by
    filter_upwards [Ioi_mem_nhds hT] with τ hτ
    rw [hflat τ hτ]
    rfl
  have d1 : deriv (fun τ : ℝ => τ + 1 / 4) (1 / 80 * m + -(815 / 320)) = 1 :=
    ((hasDerivAt_id' _).add_const (1 / 4 : ℝ)).deriv
  rw [deriv_core_of_eventuallyEq (contDiff_smoothingStrip _ _) hg 0,
    deriv_core_of_eventuallyEq (contDiff_smoothingStrip _ _) hg 1, h0.deriv_eq, h1.deriv_eq,
    deriv_const, d1, hg.eq_of_nhds]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · show smoothingStrip (axis 2) (axis 1) (1 / 80 * m + -(815 / 320), 1 * 0) 0 = 0
    rw [mul_zero, hflat _ hT]
    rfl
  · show smoothingStrip (axis 2) (axis 1) (1 / 80 * m + -(815 / 320), 1 * 0) 1 =
      (m - 815 / 4) / 80 + 1 / 4
    rw [mul_zero, hflat _ hT]
    show 1 / 80 * m + -(815 / 320) + 1 / 4 = (m - 815 / 4) / 80 + 1 / 4
    ring

end Skein.KCF
