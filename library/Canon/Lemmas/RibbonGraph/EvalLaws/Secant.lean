/-
The secants of a smooth curve, as a smooth function of the two parameters.
-/
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Secants of a smooth curve

For a smooth curve `c` in a complete normed space, the secant between the parameters `a` and
`b` is the mean value of the velocity of `c` over the interval from `a` to `b`. It is the
difference quotient `(c b - c a) / (b - a)` for `a ≠ b` and the velocity for `a = b`, and it
is smooth in the two parameters together, also across the diagonal.

* `RibbonGraphB.secant`: the secant.
* `RibbonGraphB.contDiff_secant`: it is smooth in the two parameters.
* `RibbonGraphB.secant_self`: on the diagonal it is the velocity.
* `RibbonGraphB.sub_smul_secant`: `(b - a) • secant c a b = c b - c a`.
* `RibbonGraphB.secant_eq_of_deriv_eq`: if the velocity is constant between the two
  parameters, the secant is that constant.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The secant of the curve `c` between the parameters `a` and `b`: the mean value over
`θ ∈ [0, 1]` of the velocity of `c` at `a + θ (b - a)`. -/
def secant (c : ℝ → E) (a b : ℝ) : E :=
  ∫ θ in (0 : ℝ)..1, deriv c (a + θ * (b - a))

/-- The secant of a smooth curve is smooth in the two parameters together. -/
theorem contDiff_secant {c : ℝ → E} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => secant c p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  refine contDiff_intervalIntegral_of_contDiff
    (ψ := fun (p : ℝ × ℝ) (θ : ℝ) => deriv c (p.1 + θ * (p.2 - p.1))) ?_
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.2 * (q.1.2 - q.1.1) :=
    contDiff_fst.fst.add (contDiff_snd.mul (contDiff_fst.snd.sub contDiff_fst.fst))
  exact h1.comp h2

/-- The secant between a parameter and itself is the velocity. -/
theorem secant_self (c : ℝ → E) (a : ℝ) : secant c a a = deriv c a := by
  simp [secant]

/-- The secant is the difference quotient: `(b - a) • secant c a b = c b - c a`. -/
theorem sub_smul_secant {c : ℝ → E} (hc : ContDiff ℝ ∞ c) (a b : ℝ) :
    (b - a) • secant c a b = c b - c a := by
  have hd : ∀ x, HasDerivAt c (deriv c x) x := fun x =>
    (hc.differentiable (by simp) x).hasDerivAt
  have h1 : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ : ℝ => c (a + θ * (b - a)))
      ((b - a) • deriv c (a + θ * (b - a))) θ := by
    intro θ _
    have h2 : HasDerivAt (fun θ : ℝ => a + θ * (b - a)) (b - a) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (b - a)).const_add a
    exact (hd (a + θ * (b - a))).scomp θ h2
  have hcont : Continuous fun θ : ℝ => (b - a) • deriv c (a + θ * (b - a)) := by
    have h3 : Continuous (deriv c) := ((contDiff_infty_iff_deriv.1 hc).2).continuous
    exact continuous_const.smul (h3.comp (by fun_prop))
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at h4
  rw [secant, h4]
  simp

/-- If the velocity of the curve is the constant `v` at all parameters between `a` and `b`,
the secant between `a` and `b` is `v`. -/
theorem secant_eq_of_deriv_eq {c : ℝ → E} {a b : ℝ} {v : E}
    (h : ∀ x ∈ uIcc a b, deriv c x = v) : secant c a b = v := by
  have h1 : ∀ θ ∈ uIcc (0 : ℝ) 1, deriv c (a + θ * (b - a)) = v := by
    intro θ hθ
    refine h _ ?_
    rw [uIcc_of_le zero_le_one] at hθ
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab]
      constructor
      · nlinarith [hθ.1, hθ.2]
      · nlinarith [hθ.1, hθ.2]
    · rw [uIcc_of_ge hab]
      constructor
      · nlinarith [hθ.1, hθ.2]
      · nlinarith [hθ.1, hθ.2]
  rw [secant, intervalIntegral.integral_congr h1]
  simp

end RibbonGraphB

end
