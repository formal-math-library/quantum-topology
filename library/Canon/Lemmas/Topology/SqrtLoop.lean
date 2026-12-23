/-
Criteria for a function to have, or not to have, a continuous square root on a set.
-/
import Canon.Lemmas.Topology.SqrtSection
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Criteria for continuous square roots

A nowhere vanishing continuous complex function that changes sign after half a period of a closed
curve winds an odd number of times around the origin along the curve, so it has no continuous
square root on any set containing the curve.  More generally this holds when the function has,
along the parameter line of the curve, a continuous square root which changes sign after one
period.  In the other direction, a continuous function none of whose values is a nonnegative
real number has a continuous square root.

## Main results

* `SqrtSection.not_hasSqrtOn_of_antiperiodic`, `SqrtSection.not_hasSqrtOn_of_half_period`: the
  criteria for closed curves.
* `SqrtSection.hasSqrtOn_of_neg_mem_slitPlane`: a function without nonnegative real values has
  a continuous square root.
-/

open Set

namespace SqrtSection

/-- A complex function without zeros on a closed curve has no continuous square root along the
curve if, along the parameter line, it has a continuous square root which changes sign after one
period: if `γ (s + 1) = γ s`, `w s ^ 2 = u (γ s)` and `w (s + 1) = -w s` for all `s`, then `u`
has no continuous square root on a set containing the curve. -/
theorem not_hasSqrtOn_of_antiperiodic {X : Type*} [TopologicalSpace X] {u : X → ℂ} {Y : Set X}
    {γ : ℝ → X} {w : ℝ → ℂ} (hγ : Continuous γ) (hY : ∀ s, γ s ∈ Y) (hper : ∀ s, γ (s + 1) = γ s)
    (hw : Continuous w) (hsq : ∀ s, w s ^ 2 = u (γ s)) (hanti : ∀ s, w (s + 1) = -w s)
    (hne : ∀ s, u (γ s) ≠ 0) : ¬ HasSqrtOn u Y := by
  rintro ⟨σ, hσc, hσ2⟩
  have hcont : Continuous fun s => σ (γ s) := hσc.comp_continuous hγ hY
  have h1 : IsSqrtOn (fun s => u (γ s)) (fun s => σ (γ s)) univ :=
    ⟨hcont.continuousOn, fun s _ => hσ2 _ (hY s)⟩
  have h2 : IsSqrtOn (fun s => u (γ s)) w univ := ⟨hw.continuousOn, fun s _ => hsq s⟩
  obtain ⟨η, hη, heq⟩ := h1.exists_sign h2 isPreconnected_univ fun s _ => hne s
  have e0 : σ (γ 0) = η * w 0 := heq (mem_univ 0)
  have e1 : σ (γ (0 + 1)) = η * w (0 + 1) := heq (mem_univ (0 + 1))
  rw [hper, hanti, e0] at e1
  have hη0 : η ≠ 0 := by
    rcases hη with rfl | rfl <;> norm_num
  have hw0 : w 0 = 0 := by
    have h3 : (2 : ℂ) * (η * w 0) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 two_ne_zero
    · exact (mul_eq_zero.1 h4).resolve_left hη0
  have h5 := hsq 0
  rw [hw0] at h5
  exact hne 0 (by rw [← h5]; simp)

/-- A complex function whose opposite takes its values in the complex plane slit along the
negative real half-line, that is, a function which is nowhere a nonnegative real number, has a
continuous square root. -/
theorem hasSqrtOn_of_neg_mem_slitPlane {X : Type*} [TopologicalSpace X] {u : X → ℂ} {Y : Set X}
    (hu : ContinuousOn u Y) (h : ∀ y ∈ Y, -u y ∈ Complex.slitPlane) : HasSqrtOn u Y := by
  refine ⟨fun y => Complex.I * Complex.exp (Complex.log (-u y) / 2), ?_, fun y hy => ?_⟩
  · exact continuousOn_const.mul ((hu.neg.clog h).div_const 2).cexp
  · have e : Complex.exp (Complex.log (-u y) / 2) ^ 2 = -u y := by
      rw [← Complex.exp_nat_mul]
      have : ((2 : ℕ) : ℂ) * (Complex.log (-u y) / 2) = Complex.log (-u y) := by
        push_cast
        ring
      rw [this, Complex.exp_log (Complex.slitPlane_ne_zero (h y hy))]
    rw [mul_pow, Complex.I_sq, e]
    ring

/-- A complex function without zeros on a closed curve has no continuous square root along the
curve if it changes sign after half a period: if `γ (s + 1) = γ s` and
`u (γ (s + 1/2)) = -u (γ s)` for all `s`, then `u` has no continuous square root on a set
containing the curve. -/
theorem not_hasSqrtOn_of_half_period {X : Type*} [TopologicalSpace X] {u : X → ℂ} {Y : Set X}
    {γ : ℝ → X} (hγ : Continuous γ) (hY : ∀ s, γ s ∈ Y) (hper : ∀ s, γ (s + 1) = γ s)
    (hhalf : ∀ s, u (γ (s + 1 / 2)) = -u (γ s)) (hne : ∀ s, u (γ s) ≠ 0) :
    ¬ HasSqrtOn u Y := by
  rintro ⟨σ, hσc, hσ2⟩
  have hcont : Continuous fun s => σ (γ s) := hσc.comp_continuous hγ hY
  have h1 : IsSqrtOn (fun s => u (γ s)) (fun s => σ (γ s)) univ :=
    ⟨hcont.continuousOn, fun s _ => hσ2 _ (hY s)⟩
  have h2 : IsSqrtOn (fun s => u (γ s)) (fun s => Complex.I * σ (γ (s + 1 / 2))) univ := by
    refine ⟨(continuous_const.mul (hcont.comp (continuous_id.add continuous_const))).continuousOn,
      fun s _ => ?_⟩
    rw [mul_pow, Complex.I_sq, hσ2 _ (hY _), hhalf]
    ring
  obtain ⟨η, hη, heq⟩ := h1.exists_sign h2 isPreconnected_univ fun s _ => hne s
  have e0 : σ (γ 0) = η * (Complex.I * σ (γ (0 + 1 / 2))) := heq (mem_univ 0)
  have e1 : σ (γ (0 + 1 / 2)) = η * (Complex.I * σ (γ (0 + 1 / 2 + 1 / 2))) :=
    heq (mem_univ (0 + 1 / 2))
  have e2 : γ (0 + 1 / 2 + 1 / 2) = γ 0 := by
    rw [show (0 : ℝ) + 1 / 2 + 1 / 2 = 0 + 1 by norm_num]
    exact hper 0
  rw [e2] at e1
  rw [e1] at e0
  have hη2 : η * η = 1 := by
    rcases hη with rfl | rfl <;> norm_num
  have hzero : σ (γ 0) = 0 := by
    have h3 : σ (γ 0) = -σ (γ 0) := by
      linear_combination e0 + (Complex.I * Complex.I * σ (γ 0)) * hη2 +
        σ (γ 0) * Complex.I_mul_I
    have h4 : (2 : ℂ) * σ (γ 0) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h4).resolve_left two_ne_zero
  have h5 := hσ2 _ (hY 0)
  rw [hzero] at h5
  exact hne 0 (by rw [← h5]; simp)

end SqrtSection
