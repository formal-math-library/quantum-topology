/-
Radii of the loop chart from radii of the two oval charts.
-/
import Canon.Lemmas.Skein.TwoCentre.Charts

/-!
# Radii of the loop chart from radii of the two oval charts

The loop chart about two centres `m - f` and `m + f` runs round both of them, while the two
oval charts cover the two sides of the vertical line through the midpoint `m`.  The point of
the loop chart at the angle `s` lies on the side of the sign of `cos (2πs)`
(`Skein.TwoCentre.re_loopChart_sub_pos`, `Skein.TwoCentre.re_loopChart_sub_neg`), where it is
the point of the oval chart of this side at the angle `2 s`
(`Skein.TwoCentre.ovalChart_two_mul_eq_loopChart`).

Hence radii `ρ 0`, `ρ 1` of the two oval charts which agree at the angles near the cut give one
radius of the loop chart, `Skein.TwoCentre.sideRadius ρ`: at the angle `s` it is the radius at
the angle `2 s` of the oval on the side of the points of this angle.  The main result
`Skein.TwoCentre.exists_loopRadii` states this for a pair of radii.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

open Skein.CircleBand

variable {m : ℂ} {f e R s : ℝ}

/-! ### The side of a point of the loop chart -/

/-- The real part of the difference of a point of the loop chart from the midpoint, times the
real part of the square root in the chart. -/
theorem re_loopChart_sub_mul (m : ℂ) (f s R : ℝ) :
    (loopChart m f (s, R) - m).re * (csqrt (R + (f : ℂ) ^ 2 * curve (-(2 * s)))).re =
      Real.cos (2 * Real.pi * s) * ((csqrt (R + (f : ℂ) ^ 2 * curve (-(2 * s)))).re ^ 2 +
        f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2) := by
  have hW : (loopChart m f (s, R) - m).re =
      Real.cos (2 * Real.pi * s) * (csqrt (R + (f : ℂ) ^ 2 * curve (-(2 * s)))).re -
        Real.sin (2 * Real.pi * s) * (csqrt (R + (f : ℂ) ^ 2 * curve (-(2 * s)))).im := by
    rw [loopChart, add_sub_cancel_left, Complex.mul_re, curve_re, curve_im]
  have h2 : 2 * Real.pi * -(2 * s) = -(2 * (2 * Real.pi * s)) := by ring
  have him : ((R : ℂ) + (f : ℂ) ^ 2 * curve (-(2 * s))).im =
      -(f ^ 2 * (2 * Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * s))) := by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, ← Complex.ofReal_pow,
      Complex.im_ofReal_mul, curve_im, h2, Real.sin_neg, Real.sin_two_mul, mul_neg]
  have hq := congrArg Complex.im (csqrt_sq ((R : ℂ) + (f : ℂ) ^ 2 * curve (-(2 * s))))
  rw [him, sq, Complex.mul_im] at hq
  rw [hW]
  linear_combination (-(Real.sin (2 * Real.pi * s)) / 2) * hq

/-- The square root in the loop chart has positive real part at the angles `s` with
`cos (2πs) ≠ 0`. -/
theorem re_csqrt_add_sq_mul_curve_pos (f : ℝ) (hR : 0 < R)
    (hc : Real.cos (2 * Real.pi * s) ≠ 0) :
    0 < (csqrt (R + (f : ℂ) ^ 2 * curve (-(2 * s)))).re := by
  refine re_csqrt_pos (add_sq_mul_curve_mem_slitPlane hR fun h => absurd ?_ hc)
  have h1 := congrArg Complex.re h
  have h2 : 2 * Real.pi * (2 * s) = 2 * (2 * Real.pi * s) := by ring
  rw [curve_re, h2, Real.cos_two_mul, Complex.neg_re, Complex.one_re] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- The points of the loop chart at the angles `s` with `cos (2πs) > 0` lie on the right of the
midpoint. -/
theorem re_loopChart_sub_pos (m : ℂ) (f : ℝ) (hR : 0 < R)
    (hc : 0 < Real.cos (2 * Real.pi * s)) : 0 < (loopChart m f (s, R) - m).re := by
  have hq := re_csqrt_add_sq_mul_curve_pos f hR hc.ne'
  have h := re_loopChart_sub_mul m f s R
  have h1 : 0 < Real.cos (2 * Real.pi * s) *
      ((csqrt (R + (f : ℂ) ^ 2 * curve (-(2 * s)))).re ^ 2 +
        f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2) := by positivity
  by_contra hW
  linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hW) hq.le]

/-- The points of the loop chart at the angles `s` with `cos (2πs) < 0` lie on the left of the
midpoint. -/
theorem re_loopChart_sub_neg (m : ℂ) (f : ℝ) (hR : 0 < R)
    (hc : Real.cos (2 * Real.pi * s) < 0) : (loopChart m f (s, R) - m).re < 0 := by
  have hq := re_csqrt_add_sq_mul_curve_pos f hR hc.ne
  have h := re_loopChart_sub_mul m f s R
  have h1 : 0 < (csqrt (R + (f : ℂ) ^ 2 * curve (-(2 * s)))).re ^ 2 +
      f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 := by positivity
  by_contra hW
  nlinarith [mul_nonneg (not_lt.1 hW) hq.le, mul_pos_of_neg_of_neg hc (neg_lt_zero.2 h1)]

/-- **The loop chart in the oval charts.**  A point of the loop chart on the side of the centre
`m + e f` is the point of the oval chart of this centre at the double angle. -/
theorem ovalChart_two_mul_eq_loopChart (he : e ^ 2 = 1)
    (hre : 0 < e * (loopChart m f (s, R) - m).re) :
    ovalChart m f e (2 * s, R) = loopChart m f (s, R) :=
  ovalChart_eq_of_sq_eq he (loopChart_sub_sq m f (s, R)) hre

/-! ### The radius of the side -/

/-- The radius of the loop chart made of radii `ρ 0`, `ρ 1` of the two oval charts: at the
angle `s`, the radius at the angle `2 s` of the oval on the side of the points of this angle of
the loop chart, which is the right one when `cos (2πs) > 0`. -/
def sideRadius (ρ : Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < Real.cos (2 * Real.pi * s) then ρ 1 (2 * s) else ρ 0 (2 * s)

variable {ρ : Fin 2 → ℝ → ℝ} {η : ℝ}

/-- The radius of the side is the radius of one of the two ovals. -/
theorem sideRadius_eq_ite (ρ : Fin 2 → ℝ → ℝ) (s : ℝ) :
    sideRadius ρ s = ρ (if 0 < Real.cos (2 * Real.pi * s) then 1 else 0) (2 * s) := by
  rw [sideRadius]
  split_ifs <;> rfl

/-- The radius of the side has period `1`, when the radii of the ovals have. -/
theorem sideRadius_add_one (p : ∀ i s, ρ i (s + 1) = ρ i s) (s : ℝ) :
    sideRadius ρ (s + 1) = sideRadius ρ s := by
  have h1 : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
  have h2 : 2 * (s + 1) = 2 * s + 1 + 1 := by ring
  simp only [sideRadius, h1, Real.cos_add_two_pi, h2, p]

/-- At the angles of the window, where the radii of the two ovals agree, the radius of the side
is the radius of both. -/
theorem sideRadius_eq_of_one_add_cos_lt
    (hwin : ∀ s, 1 + Real.cos (2 * Real.pi * s) < η → ρ 0 s = ρ 1 s)
    (h : 1 + Real.cos (4 * Real.pi * s) < η) (i : Fin 2) : sideRadius ρ s = ρ i (2 * s) := by
  have h1 : 2 * Real.pi * (2 * s) = 4 * Real.pi * s := by ring
  have h2 := hwin (2 * s) (by rwa [h1])
  rw [sideRadius]
  fin_cases i <;> split_ifs <;> simp [h2]

/-- The angles `s` with `cos (2πs) = 0` are angles of the window. -/
theorem one_add_cos_four_mul_lt (hη : 0 < η) (hc : Real.cos (2 * Real.pi * s) = 0) :
    1 + Real.cos (4 * Real.pi * s) < η := by
  have h1 : 4 * Real.pi * s = 2 * (2 * Real.pi * s) := by ring
  rw [h1, Real.cos_two_mul, hc]
  linarith

/-- The radius of the side is smooth, when the radii of the ovals are smooth and agree at the
angles of a window about the cut. -/
theorem contDiff_sideRadius (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (hη : 0 < η)
    (hwin : ∀ s, 1 + Real.cos (2 * Real.pi * s) < η → ρ 0 s = ρ 1 s) :
    ContDiff ℝ ∞ (sideRadius ρ) := by
  have hcos : Continuous fun s : ℝ => Real.cos (2 * Real.pi * s) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcos4 : Continuous fun s : ℝ => 1 + Real.cos (4 * Real.pi * s) :=
    continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hρ : ∀ i, ContDiff ℝ ∞ fun s : ℝ => ρ i (2 * s) := fun i =>
    (h i).comp (contDiff_const.mul contDiff_id)
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_trichotomy (Real.cos (2 * Real.pi * s)) 0 with hc | hc | hc
  · refine (hρ 0).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hcos continuous_const).mem_nhds hc] with s' hs'
    exact if_neg (not_lt.2 (le_of_lt hs'))
  · refine (hρ 0).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hcos4 continuous_const).mem_nhds
      (one_add_cos_four_mul_lt hη hc)] with s' hs'
    exact sideRadius_eq_of_one_add_cos_lt hwin hs' 0
  · refine (hρ 1).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hcos).mem_nhds hc] with s' hs'
    exact if_pos hs'

/-- **The radius of the side at a point.**  At a point of the loop chart which does not lie on
the other side than the centre `i`, the radius of the side is the radius of the oval `i` at the
double angle. -/
theorem sideRadius_eq_of_re (m : ℂ) (f : ℝ) (hη : 0 < η)
    (hwin : ∀ s, 1 + Real.cos (2 * Real.pi * s) < η → ρ 0 s = ρ 1 s) (hR : 0 < R) (i : Fin 2)
    (hre : 0 ≤ (2 * (i : ℝ) - 1) * (loopChart m f (s, R) - m).re) :
    sideRadius ρ s = ρ i (2 * s) := by
  rcases lt_trichotomy (Real.cos (2 * Real.pi * s)) 0 with hc | hc | hc
  · have hW := re_loopChart_sub_neg m f hR hc
    rw [sideRadius, if_neg (not_lt.2 hc.le)]
    fin_cases i
    · rfl
    · exfalso
      norm_num at hre
      rw [Complex.sub_re] at hW
      linarith
  · exact sideRadius_eq_of_one_add_cos_lt hwin (one_add_cos_four_mul_lt hη hc) i
  · have hW := re_loopChart_sub_pos m f hR hc
    rw [sideRadius, if_pos hc]
    fin_cases i
    · exfalso
      norm_num at hre
      rw [Complex.sub_re] at hW
      linarith
    · rfl

/-! ### Radii of the loop chart -/

/-- **Radii of the loop chart from radii of the two oval charts.**  Let `ρ₁ i`, `ρ₂ i` be smooth
radii of the oval charts about the two centres (`i = 0`: the centre `m - f`, `i = 1`: the centre
`m + f`), functions of the angle, which agree for the two ovals at the angles `2πs` with
`1 + cos (2πs) < η`.  Then there are smooth radii `o₁`, `o₂` of the loop chart which at every
angle are the radii of one of the ovals at the double angle: of both at the angles of the
window, and of the oval of the point otherwise. -/
theorem exists_loopRadii (m : ℂ) (f : ℝ) {ρ₁ ρ₂ : Fin 2 → ℝ → ℝ}
    (h₁ : ∀ i, ContDiff ℝ ∞ (ρ₁ i)) (h₂ : ∀ i, ContDiff ℝ ∞ (ρ₂ i))
    (p₁ : ∀ i s, ρ₁ i (s + 1) = ρ₁ i s) (p₂ : ∀ i s, ρ₂ i (s + 1) = ρ₂ i s) {η : ℝ}
    (hη : 0 < η)
    (hwin : ∀ s, 1 + Real.cos (2 * Real.pi * s) < η → ρ₁ 0 s = ρ₁ 1 s ∧ ρ₂ 0 s = ρ₂ 1 s) :
    ∃ o₁ o₂ : ℝ → ℝ, ContDiff ℝ ∞ o₁ ∧ ContDiff ℝ ∞ o₂ ∧ (∀ s, o₁ (s + 1) = o₁ s) ∧
      (∀ s, o₂ (s + 1) = o₂ s) ∧
      (∀ s, ∃ i : Fin 2, o₁ s = ρ₁ i (2 * s) ∧ o₂ s = ρ₂ i (2 * s)) ∧
      (∀ (s : ℝ) (i : Fin 2), 1 + Real.cos (4 * Real.pi * s) < η →
        o₁ s = ρ₁ i (2 * s) ∧ o₂ s = ρ₂ i (2 * s)) ∧
      (∀ s R : ℝ, 0 < R → (loopChart m f (s, R) - m).re ≠ 0 → ∃ i : Fin 2,
        ovalChart m f (2 * (i : ℝ) - 1) (2 * s, R) = loopChart m f (s, R) ∧
          o₁ s = ρ₁ i (2 * s) ∧ o₂ s = ρ₂ i (2 * s)) ∧
      ∀ (i : Fin 2) (σ R : ℝ), 0 < R → ∃ s : ℝ,
        loopChart m f (s, R) = ovalChart m f (2 * (i : ℝ) - 1) (σ, R) ∧
          o₁ s = ρ₁ i σ ∧ o₂ s = ρ₂ i σ := by
  have w₁ : ∀ s, 1 + Real.cos (2 * Real.pi * s) < η → ρ₁ 0 s = ρ₁ 1 s := fun s hs =>
    (hwin s hs).1
  have w₂ : ∀ s, 1 + Real.cos (2 * Real.pi * s) < η → ρ₂ 0 s = ρ₂ 1 s := fun s hs =>
    (hwin s hs).2
  have he : ∀ i : Fin 2, (2 * ((i : ℕ) : ℝ) - 1) ^ 2 = 1 := by
    intro i
    fin_cases i <;> norm_num
  refine ⟨sideRadius ρ₁, sideRadius ρ₂, contDiff_sideRadius h₁ hη w₁,
    contDiff_sideRadius h₂ hη w₂, sideRadius_add_one p₁, sideRadius_add_one p₂,
    fun s => ⟨_, sideRadius_eq_ite ρ₁ s, sideRadius_eq_ite ρ₂ s⟩,
    fun s i hs => ⟨sideRadius_eq_of_one_add_cos_lt w₁ hs i,
      sideRadius_eq_of_one_add_cos_lt w₂ hs i⟩, fun s R hR hre => ?_, fun i σ R hR => ?_⟩
  · rcases lt_or_gt_of_ne hre with hW | hW
    · have h0 : 0 < (2 * (((0 : Fin 2) : ℕ) : ℝ) - 1) * (loopChart m f (s, R) - m).re := by
        rw [Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub, neg_one_mul]
        exact neg_pos.2 hW
      exact ⟨0, ovalChart_two_mul_eq_loopChart (he 0) h0,
        sideRadius_eq_of_re m f hη w₁ hR 0 h0.le, sideRadius_eq_of_re m f hη w₂ hR 0 h0.le⟩
    · have h0 : 0 < (2 * (((1 : Fin 2) : ℕ) : ℝ) - 1) * (loopChart m f (s, R) - m).re := by
        rw [Fin.val_one, Nat.cast_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
        exact hW
      exact ⟨1, ovalChart_two_mul_eq_loopChart (he 1) h0,
        sideRadius_eq_of_re m f hη w₁ hR 1 h0.le, sideRadius_eq_of_re m f hη w₂ hR 1 h0.le⟩
  · have hsq : (ovalChart m f (2 * (i : ℝ) - 1) (σ, R) - m) ^ 2 =
        (f : ℂ) ^ 2 + R * curve (2 * (σ / 2)) := by
      rw [ovalChart_sub_sq m f (he i), mul_div_cancel₀ σ two_ne_zero]
    have hre : ∀ s, loopChart m f (s, R) = ovalChart m f (2 * (i : ℝ) - 1) (σ, R) →
        0 ≤ (2 * (i : ℝ) - 1) * (loopChart m f (s, R) - m).re := by
      intro s hs
      rw [hs, ovalChart, add_sub_cancel_left, Complex.re_ofReal_mul, ← mul_assoc, ← sq, he i,
        one_mul]
      exact re_csqrt_nonneg _
    rcases loopChart_eq_or_of_sq_eq hsq with hs | hs
    · refine ⟨σ / 2, hs, ?_, ?_⟩
      · rw [sideRadius_eq_of_re m f hη w₁ hR i (hre _ hs), mul_div_cancel₀ σ two_ne_zero]
      · rw [sideRadius_eq_of_re m f hη w₂ hR i (hre _ hs), mul_div_cancel₀ σ two_ne_zero]
    · have h2 : 2 * (σ / 2 + 1 / 2) = σ + 1 := by ring
      refine ⟨σ / 2 + 1 / 2, hs, ?_, ?_⟩
      · rw [sideRadius_eq_of_re m f hη w₁ hR i (hre _ hs), h2, p₁]
      · rw [sideRadius_eq_of_re m f hη w₂ hR i (hre _ hs), h2, p₂]

end Skein.TwoCentre
