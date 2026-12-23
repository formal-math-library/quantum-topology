/-
The lines of the bent side at the points of its arc.
-/
import Canon.Lemmas.Walker.Sweep.Angle
import Canon.Lemmas.Walker.Sweep.BentNormal
import Canon.Lemmas.Walker.Sweep.Clean
import Canon.Lemmas.Walker.Turning.SideAngle

/-!
# The lines along the arc of the bent side

The characters of the bent side form an arc in the torus of one handle, and its normal vectors there
are a line at every point of the arc.  These are points and lines as in
`ComparisonTheorems.Walker.IsSidePoint`.  At the end of the sweep, where one of the two elements of the
handle has become central, the line has only one component.

## Main results

* `ComparisonTheorems.Walker.Sweep.isSidePoint_bend`
* `ComparisonTheorems.Walker.Sweep.bendCoefficient_one_eq_zero`
-/

open Matrix SU2Rep Real Set

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {δ e s θ : ℝ}

/-- The coefficient of `A` in terms of the angles. -/
theorem sin_bendAngle (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s θ : ℝ) :
    sin (bendAngle δ e s θ) =
      bendCoefficient δ e s (Gauge.torusSU2 (Circle.exp θ)) * sin θ := by
  rw [bendAngle, (cos_sin_slideAngle (one_add_mul_cos_pos hδ hδ' he s θ).ne').2, bendCoefficient,
    slideDet, halfTrace_torusSU2, div_mul_eq_mul_div]

/-- The angles of the bent side have the sign of the angle at the start. -/
theorem bendAngle_mul_nonneg (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s θ : ℝ) :
    0 ≤ bendAngle δ e s θ * bendAngle δ (-e) s θ := by
  have h : ∀ {e : ℝ}, |e| = 1 →
      (0 ≤ θ → 0 ≤ bendAngle δ e s θ) ∧ (θ ≤ 0 → bendAngle δ e s θ ≤ 0) := fun he =>
    ⟨fun h => bendAngle_zero δ _ s ▸ monotone_bendAngle hδ hδ' he s h,
      fun h => bendAngle_zero δ _ s ▸ monotone_bendAngle hδ hδ' he s h⟩
  have h' := h (e := -e) (by rwa [abs_neg])
  rcases le_total 0 θ with h0 | h0
  · exact mul_nonneg ((h he).1 h0) (h'.1 h0)
  · exact mul_nonneg_of_nonpos_of_nonpos ((h he).2 h0) (h'.2 h0)

/-- **The lines of the bent side** are lines of a side at every time. -/
theorem isSidePoint_bend (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ)
    (hθ : θ ∈ Icc (-(1 / 2)) (1 / 2)) :
    IsSidePoint (bendAngle δ e s (2 * π * θ) / (2 * π))
      (-(bendAngle δ (-e) s (2 * π * θ) / (2 * π)))
      (bendCoefficient δ e s (Gauge.torusSU2 (Circle.exp (2 * π * θ))))
      (-bendCoefficient δ (-e) s (Gauge.torusSU2 (Circle.exp (2 * π * θ)))) := by
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  have h2π : (2 * π) ≠ 0 := two_pi_pos.ne'
  obtain ⟨h1, h2⟩ := (movingArc_bend hδ hδ' he).mem_Icc (t := s) hθ
  refine ⟨abs_le.2 h1, (abs_neg _).trans_le (abs_le.2 h2), ?_, bendCoefficient_nonneg hδ hδ' he s _,
    neg_nonpos.2 (bendCoefficient_nonneg hδ hδ' he' s _), ?_, ?_⟩
  · rw [mul_neg, neg_nonpos, div_mul_div_comm]
    exact div_nonneg (bendAngle_mul_nonneg hδ hδ' he s _) (mul_self_nonneg _)
  · rcases lt_or_ge (-1 / 2) (e * halfTrace (Gauge.torusSU2 (Circle.exp (2 * π * θ)))) with h | h
    · exact Or.inl (bendCoefficient_pos hδ hδ' he s h).ne'
    · exact Or.inr (neg_ne_zero.2 (bendCoefficient_pos hδ hδ' he' s (by linarith)).ne')
  · rw [mul_neg, mul_div_cancel₀ _ h2π, mul_div_cancel₀ _ h2π, sin_neg, sin_bendAngle hδ hδ' he,
      sin_bendAngle hδ hδ' he']
    ring

/-- **The lines at the end of the sweep**: where the element with the angle `bendAngle δ e 1 θ` has
become `-e`, the component of this element vanishes. -/
theorem bendCoefficient_one_eq_zero (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1)
    (h : 1 + e * cos (bendAngle δ e 1 θ) = 0) :
    bendCoefficient δ e 1 (Gauge.torusSU2 (Circle.exp θ)) = 0 := by
  refine bendCoefficient_one_of_le he (not_lt.1 fun h1 => ?_)
  refine one_add_halfTrace_bendBy_ne hδ hδ' he 1 h1 ?_
  rwa [bendBy_torusSU2 hδ hδ' he, halfTrace_torusSU2]

end ComparisonTheorems.Walker.Sweep
