/-
A steep strand of the plane pushed across the origin.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# A steep strand pushed across the origin

For the third Reidemeister move a strand steeper than the two lines `v = u` and `v = -u` is
pushed from one side of their crossing to the other.  This file provides the function: a smooth
function with derivative larger than `1` which is one line of slope `m` near the origin and a
parallel line far from it.

## Main results

* `PlaneIsotopy.exists_steep_push`: the function.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace PlaneIsotopy

/-- The derivative of an affine function. -/
theorem deriv_mul_add_const (α β t : ℝ) : deriv (fun u : ℝ => α * u + β) t = α := by
  have h : HasDerivAt (fun u : ℝ => α * u + β) α t := by
    simpa using ((hasDerivAt_id t).const_mul α).add_const β
  exact h.deriv

/-- An affine function is smooth. -/
theorem contDiff_mul_add_const (α β : ℝ) : ContDiff ℝ ∞ fun u : ℝ => α * u + β :=
  (contDiff_const.mul contDiff_id).add contDiff_const

/-- **A steep strand pushed across the origin.**  For `m > 1` and `c > 0` there are `L > c` and
a smooth function `κ` with derivative everywhere larger than `1` which is the line
`u ↦ m * u - m * c` for `|u| ≤ c` and the line `u ↦ m * u + m * c` for `L ≤ |u|`. -/
theorem exists_steep_push {m c : ℝ} (hm : 1 < m) (hc : 0 < c) :
    ∃ (L : ℝ) (κ : ℝ → ℝ), c < L ∧ ContDiff ℝ ∞ κ ∧ (∀ u, 1 < deriv κ u) ∧
      (∀ u, |u| ≤ c → κ u = m * u - m * c) ∧ ∀ u, L ≤ |u| → κ u = m * u + m * c := by
  -- the three lines, with the identity subtracted: upper, lower, and a flatter one between
  set up : ℝ → ℝ := fun u => (m - 1) * u + m * c with hup
  set lo : ℝ → ℝ := fun u => (m - 1) * u + -(m * c) with hlo
  set mid : ℝ → ℝ := fun u => (m - 1) / 2 * u + ((m + 1) / 2 * (c + 1) - m * (c + 1) - m * c)
    with hmid
  set u₁ : ℝ := -c - 1 - 4 * m * c / (m - 1) with hu₁
  have hm1 : 0 < m - 1 := by linarith
  have hq : 0 ≤ 4 * m * c / (m - 1) := by positivity
  have hq' : 4 * m * c / (m - 1) * (m - 1) = 4 * m * c := div_mul_cancel₀ _ hm1.ne'
  have hdup : ∀ t ∈ (univ : Set ℝ), 0 < deriv up t := fun t _ => by
    rw [hup, deriv_mul_add_const]
    exact hm1
  have hdlo : ∀ t ∈ (univ : Set ℝ), 0 < deriv lo t := fun t _ => by
    rw [hlo, deriv_mul_add_const]
    exact hm1
  have hdmid : ∀ t ∈ (univ : Set ℝ), 0 < deriv mid t := fun t _ => by
    rw [hmid, deriv_mul_add_const]
    linarith
  -- from the upper line to the flatter line, to the left of their common point
  obtain ⟨φ₁, hφ₁, hφ₁d, hφ₁l, hφ₁r⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := u₁ - 2) (b := u₁ - 1) (by linarith) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) (contDiff_mul_add_const _ _).contDiffOn
    (contDiff_mul_add_const _ _).contDiffOn hdup hdmid
    (fun t ht => by
      show (m - 1) * t + m * c ≤
        (m - 1) / 2 * t + ((m + 1) / 2 * (c + 1) - m * (c + 1) - m * c)
      have h1 : t ≤ u₁ - 1 := ht.2
      nlinarith)
  -- from the flatter line to the lower line, to the right of their common point
  obtain ⟨φ₂, hφ₂, hφ₂d, hφ₂l, hφ₂r⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -c - 1) (b := -c) (by linarith) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) hφ₁.contDiffOn (contDiff_mul_add_const _ _).contDiffOn (fun t _ => hφ₁d t) hdlo
    (fun t ht => by
      rw [hφ₁r t (by linarith [ht.1])]
      show (m - 1) / 2 * t + ((m + 1) / 2 * (c + 1) - m * (c + 1) - m * c) ≤
        (m - 1) * t + -(m * c)
      have h1 : -c - 1 ≤ t := ht.1
      nlinarith)
  -- from the lower line back to the upper line
  obtain ⟨φ₃, hφ₃, hφ₃d, hφ₃l, hφ₃r⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := c) (b := c + 1) (by linarith) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) hφ₂.contDiffOn (contDiff_mul_add_const _ _).contDiffOn (fun t _ => hφ₂d t) hdup
    (fun t ht => by
      rw [hφ₂r t (by linarith [ht.1])]
      show (m - 1) * t + -(m * c) ≤ (m - 1) * t + m * c
      nlinarith)
  refine ⟨2 - u₁, fun u => φ₃ u + u, by linarith, hφ₃.add contDiff_id, fun u => ?_,
    fun u hu => ?_, fun u hu => ?_⟩
  · have h1 : HasDerivAt (fun u => φ₃ u + u) (deriv φ₃ u + 1) u :=
      (MonotoneInterpolation.hasDerivAt_of_contDiff hφ₃ u).add (hasDerivAt_id u)
    rw [h1.deriv]
    linarith [hφ₃d u]
  · rw [abs_le] at hu
    show φ₃ u + u = m * u - m * c
    rw [hφ₃l u hu.2, hφ₂r u (by linarith)]
    show (m - 1) * u + -(m * c) + u = m * u - m * c
    ring
  · show φ₃ u + u = m * u + m * c
    rcases le_abs'.1 hu with h | h
    · rw [hφ₃l u (by linarith), hφ₂l u (by linarith), hφ₁l u (by linarith)]
      show (m - 1) * u + m * c + u = m * u + m * c
      ring
    · rw [hφ₃r u (by linarith)]
      show (m - 1) * u + m * c + u = m * u + m * c
      ring

end PlaneIsotopy
