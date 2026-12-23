/-
A periodic plane curve meets its translates by fractions of its period.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic plane curves and their translates

A continuous curve with `g (s + 1) = g s + l` meets its translate by `c • l` for real `c`.  So a
closed curve without self-intersection in a torus has a primitive class.

The difference `g s + c - g u`, for `l = 1`, turns by an odd number of half turns as `s` runs
over a long interval around `u`; at the highest point `u` it turns anticlockwise, at the lowest
clockwise, so it vanishes somewhere.

## Main results

* `PeriodicCurve.exists_eq_add`: the curve meets its translate.
-/

open Real Set

namespace PeriodicCurve

/-- A path of angles with nonpositive sine that starts on the left and ends on the right goes
forward. -/
theorem lt_of_sin_nonpos {θ : ℝ → ℝ} (hθ : Continuous θ) {a b : ℝ} (hab : a ≤ b)
    (hsin : ∀ s, sin (θ s) ≤ 0) (ha : cos (θ a) < 0) (hb : 0 < cos (θ b)) : θ a < θ b := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊(θ b + π) / (2 * π)⌋ := ⟨_, rfl⟩
  set φ : ℝ → ℝ := fun s => θ s - k * (2 * π) with hφ
  have hsinφ : ∀ s, sin (φ s) ≤ 0 := fun s => by
    simp only [hφ, Real.sin_sub_int_mul_two_pi]
    exact hsin s
  have hcosa : cos (φ a) < 0 := by simpa [hφ, Real.cos_sub_int_mul_two_pi] using ha
  have hcosb : 0 < cos (φ b) := by simpa [hφ, Real.cos_sub_int_mul_two_pi] using hb
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hb1 : -π ≤ φ b := by
    have := Int.floor_le ((θ b + π) / (2 * π))
    rw [← hk, le_div_iff₀ h2] at this
    simp only [hφ]
    linarith
  have hb2 : φ b < π := by
    have := Int.lt_floor_add_one ((θ b + π) / (2 * π))
    rw [← hk, div_lt_iff₀ h2] at this
    simp only [hφ]
    linarith
  have hb3 : φ b ≤ 0 := by
    by_contra hc
    push Not at hc
    exact absurd (Real.sin_pos_of_pos_of_lt_pi hc hb2) (not_lt.2 (hsinφ b))
  have hb4 : -(π / 2) < φ b := by
    by_contra hc
    push Not at hc
    have : cos (φ b) ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos])
    linarith
  have hle : φ b ≤ φ a := by simp only [hφ]; linarith
  have ha2 : π / 2 ≤ φ a := by
    by_contra hc
    push Not at hc
    linarith [Real.cos_pos_of_mem_Ioo (x := φ a) ⟨by linarith, hc⟩]
  have hmem : π / 2 ∈ Icc (φ b) (φ a) := ⟨by linarith [pi_pos], ha2⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hab
    ((hθ.sub continuous_const).continuousOn : ContinuousOn φ (Icc a b)) hmem
  have hs' : φ s = π / 2 := hs
  have := hsinφ s
  rw [hs', Real.sin_pi_div_two] at this
  linarith

/-- A path of angles with nonnegative sine that starts on the left and ends on the right goes
backward. -/
theorem lt_of_sin_nonneg {θ : ℝ → ℝ} (hθ : Continuous θ) {a b : ℝ} (hab : a ≤ b)
    (hsin : ∀ s, 0 ≤ sin (θ s)) (ha : cos (θ a) < 0) (hb : 0 < cos (θ b)) : θ b < θ a := by
  have := lt_of_sin_nonpos hθ.neg hab (fun s => by simpa using hsin s) (by simpa using ha)
    (by simpa using hb)
  simpa using this

/-- The curve with period `1` meets each real translate. -/
theorem exists_eq_add_real {g : ℝ → ℂ} (hg : Continuous g) (hper : ∀ s, g (s + 1) = g s + 1)
    (c : ℝ) : ∃ s u, g u = g s + c := by
  by_contra hne
  push Not at hne
  let D : C(ℝ × ℝ, ℂ) := ⟨fun p => g p.1 + c - g p.2, by fun_prop⟩
  have hD : ∀ p, D p ≠ 0 := fun p => sub_ne_zero.2 (hne p.1 p.2).symm
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts D
    (Complex.exp_log (hD (0, 0))) fun p => hD p
  have hLp : ∀ p, Complex.exp (L p) = D p := fun p => congrFun hL p
  -- the bounded periodic part
  have hf : Function.Periodic (fun s : ℝ => g s - s) 1 := fun s => by
    simp only [hper, Complex.ofReal_add, Complex.ofReal_one]
    ring
  have hfc : Continuous fun s : ℝ => g s - s := by fun_prop
  obtain ⟨R, hR⟩ := (hf.compact_of_continuous one_ne_zero hfc).isBounded.exists_norm_le
  have hre : ∀ s, |(g s).re - s| ≤ R := fun s => by
    have := (Complex.abs_re_le_norm _).trans (hR _ ⟨s, rfl⟩)
    simpa using this
  set N : ℝ := 2 * R + |c| + 1
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ ⟨0, rfl⟩)
  have hsign : ∀ p : ℝ × ℝ, Real.cos (L p).im * Real.exp (L p).re = (D p).re ∧
      Real.sin (L p).im * Real.exp (L p).re = (D p).im := fun p => by
    rw [← hLp, Complex.exp_re, Complex.exp_im]
    constructor <;> ring
  have hend : ∀ u, Real.cos (L (u - N, u)).im < 0 ∧ 0 < Real.cos (L (u + N, u)).im := fun u => by
    have h1 := abs_le.1 (hre u)
    constructor
    · have h2 := abs_le.1 (hre (u - N))
      have : (D (u - N, u)).re < 0 := by
        simp only [D, ContinuousMap.coe_mk, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
        linarith [le_abs_self c]
      rw [← (hsign _).1] at this
      exact neg_of_mul_neg_left this (Real.exp_pos _).le
    · have h2 := abs_le.1 (hre (u + N))
      have : 0 < (D (u + N, u)).re := by
        simp only [D, ContinuousMap.coe_mk, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
        linarith [neg_abs_le c]
      rw [← (hsign _).1] at this
      exact pos_of_mul_pos_left this (Real.exp_pos _).le
  -- the highest and the lowest point
  have hi : Function.Periodic (fun s => (g s).im) 1 := fun s => by simp [hper]
  have hic : Continuous fun s => (g s).im := by fun_prop
  have hcomp := hi.compact_of_continuous one_ne_zero hic
  obtain ⟨_, ⟨u₁, rfl⟩, hmax⟩ := hcomp.exists_isGreatest (range_nonempty _)
  obtain ⟨_, ⟨u₂, rfl⟩, hmin⟩ := hcomp.exists_isLeast (range_nonempty _)
  have hA₁ : (L (u₁ - N, u₁)).im < (L (u₁ + N, u₁)).im := by
    refine lt_of_sin_nonpos (θ := fun s => (L (s, u₁)).im) (by fun_prop)
      (by simp only [N]; linarith [abs_nonneg c]) (fun s => ?_) (hend u₁).1 (hend u₁).2
    have : (D (s, u₁)).im ≤ 0 := by
      simpa [D] using hmax ⟨s, rfl⟩
    rw [← (hsign _).2] at this
    exact nonpos_of_mul_nonpos_left this (Real.exp_pos _)
  have hA₂ : (L (u₂ + N, u₂)).im < (L (u₂ - N, u₂)).im := by
    refine lt_of_sin_nonneg (θ := fun s => (L (s, u₂)).im) (by fun_prop)
      (by simp only [N]; linarith [abs_nonneg c]) (fun s => ?_) (hend u₂).1 (hend u₂).2
    have : 0 ≤ (D (s, u₂)).im := by
      simpa [D] using hmin ⟨s, rfl⟩
    rw [← (hsign _).2] at this
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  let A : ℝ → ℝ := fun u => (L (u + N, u)).im - (L (u - N, u)).im
  have hA : Continuous A := by fun_prop
  obtain ⟨u, hu⟩ : ∃ u, A u = 0 :=
    mem_range_of_exists_le_of_exists_ge hA ⟨u₂, by simp only [A]; linarith⟩
      ⟨u₁, by simp only [A]; linarith⟩
  have := hend u
  rw [sub_eq_zero.1 hu] at this
  linarith

/-- **A periodic curve meets its translates by real multiples of the period.** -/
theorem exists_eq_add {g : ℝ → ℂ} (hg : Continuous g) {l : ℂ} (hl : l ≠ 0)
    (hper : ∀ s, g (s + 1) = g s + l) (c : ℝ) : ∃ s u, g u = g s + c * l := by
  obtain ⟨s, u, h⟩ := exists_eq_add_real (g := fun s => g s / l) (hg.div_const l)
    (fun s => by rw [hper, add_div, div_self hl]) c
  refine ⟨s, u, ?_⟩
  field_simp at h
  linear_combination h

end PeriodicCurve
