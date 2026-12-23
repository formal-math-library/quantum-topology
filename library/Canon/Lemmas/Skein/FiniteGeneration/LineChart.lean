/-
Charts of the real line onto open intervals, with prescribed values at two points.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Charts of the line onto open intervals

The cells and the edges of a cut system are images of the whole plane.  To cut a product of an
interval with a circle into such cells, the interval is read as the whole line: this file
provides smooth increasing maps of the line onto a given open interval which take two given
values at two given points.

## Main results

* `Manifold.exists_contDiff_deriv_pos_range_eq_Ioo`: a smooth function with positive derivative
  from the line onto the interval `(lo, hi)` with `g (-1) = a` and `g 1 = b`, for
  `lo < a < b < hi`.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace Manifold

/-- The line is mapped onto any open interval `(lo, hi)` by a smooth function with positive
derivative which takes the values `a` at `-1` and `b` at `1`, for any `lo < a < b < hi`. -/
theorem exists_contDiff_deriv_pos_range_eq_Ioo {lo a b hi : ℝ} (h₁ : lo < a) (h₂ : a < b)
    (h₃ : b < hi) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ g (-1) = a ∧ g 1 = b ∧
      range g = Ioo lo hi := by
  have hlh : 0 < hi - lo := by linarith
  -- the sigmoid, scaled onto `(lo, hi)`
  set S : ℝ → ℝ := fun x => lo + (hi - lo) * Real.sigmoid x with hS
  have hSrange : range S = Ioo lo hi := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h0 := Real.sigmoid_pos x
      have h1 := Real.sigmoid_lt_one x
      constructor
      · simp only [hS]
        nlinarith
      · simp only [hS]
        nlinarith
    · rintro ⟨hy1, hy2⟩
      have hmem : (y - lo) / (hi - lo) ∈ range Real.sigmoid := by
        rw [Real.range_sigmoid]
        exact ⟨div_pos (by linarith) hlh, (div_lt_one hlh).2 (by linarith)⟩
      obtain ⟨x, hx⟩ := hmem
      refine ⟨x, ?_⟩
      simp only [hS, hx]
      field_simp
      ring
  have hSmono : StrictMono S := fun x y hxy => by
    have := Real.sigmoid_strictMono hxy
    simp only [hS]
    nlinarith
  obtain ⟨u, hu⟩ : a ∈ range S := by rw [hSrange]; exact ⟨h₁, by linarith⟩
  obtain ⟨v, hv⟩ : b ∈ range S := by rw [hSrange]; exact ⟨by linarith, h₃⟩
  have huv : u < v := hSmono.lt_iff_lt.1 (by rw [hu, hv]; exact h₂)
  have hα : 0 < (v - u) / 2 := by linarith
  refine ⟨fun x => S ((v - u) / 2 * x + (u + v) / 2), ?_, fun t => ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
    have h2 : ContDiff ℝ ∞ S := contDiff_const.add (contDiff_const.mul h1)
    exact h2.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  · have h1 : HasDerivAt (fun x : ℝ => (v - u) / 2 * x + (u + v) / 2) ((v - u) / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul ((v - u) / 2)).add_const ((u + v) / 2)
    have h2 : HasDerivAt S ((hi - lo) * (Real.sigmoid ((v - u) / 2 * t + (u + v) / 2) *
        (1 - Real.sigmoid ((v - u) / 2 * t + (u + v) / 2)))) ((v - u) / 2 * t + (u + v) / 2) :=
      ((Real.hasDerivAt_sigmoid _).const_mul (hi - lo)).const_add lo
    have h3 := h2.comp t h1
    have h4 : deriv (fun x => S ((v - u) / 2 * x + (u + v) / 2)) t = _ := h3.deriv
    rw [h4]
    have h5 := Real.sigmoid_pos ((v - u) / 2 * t + (u + v) / 2)
    have h6 := Real.sigmoid_lt_one ((v - u) / 2 * t + (u + v) / 2)
    have h7 : 0 < 1 - Real.sigmoid ((v - u) / 2 * t + (u + v) / 2) := by linarith
    positivity
  · have : (v - u) / 2 * (-1 : ℝ) + (u + v) / 2 = u := by ring
    simp only [this, hu]
  · have : (v - u) / 2 * (1 : ℝ) + (u + v) / 2 = v := by ring
    simp only [this, hv]
  · rw [← hSrange]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨(x - (u + v) / 2) / ((v - u) / 2), ?_⟩
      have : (v - u) / 2 * ((x - (u + v) / 2) / ((v - u) / 2)) + (u + v) / 2 = x := by
        rw [mul_div_cancel₀ _ hα.ne']
        ring
      simp only [this]

end Manifold
