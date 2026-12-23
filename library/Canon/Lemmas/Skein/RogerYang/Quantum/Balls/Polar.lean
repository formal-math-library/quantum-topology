/-
Polar coordinates of a moving velocity in the directions of the chart balls.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Model
import Canon.Lemmas.Analysis.LineSection

/-!
# Polar coordinates of a moving velocity

A smooth nowhere vanishing velocity is a positive multiple of the direction of a smooth angle,
which is `0` at a time where the velocity has the direction of the angle `0`.

## Main statement

* `Skein.RogerYang.Quantum.exists_polar`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Quantum

variable {σ r : ℝ}

/-- **Polar coordinates of a velocity.**  A velocity which starts as a positive multiple of
`s • turnDir σ r 0` is such a multiple of `s • turnDir σ r θ` for smooth `θ` starting at `0`; when
it ends as one, the last angle is a full number of turns. -/
theorem exists_polar (hσ : |σ| = 1) (hr : 0 < r) {s : ℝ} (hs : |s| = 1) {ζ : ℝ → ℂ}
    (hζ : ContDiff ℝ ∞ ζ) (hne : ∀ u, ζ u ≠ 0) {A₀ A₁ : ℝ} (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (h₀ : ζ 0 = (s * A₀ / r : ℝ) * turnDir σ r 0) (h₁ : ζ 1 = (s * A₁ / r : ℝ) * turnDir σ r 0) :
    ∃ (θ A : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ A ∧ (∀ u, 0 < A u) ∧ θ 0 = 0 ∧
      θ 1 = k * (2 * Real.pi) ∧ A 0 = A₀ ∧ A 1 = A₁ ∧
      ∀ u, ζ u = (s * A u / r : ℝ) * turnDir σ r (θ u) := by
  have h2σ : σ * σ = 1 := by rw [← sq, ← sq_abs, hσ, one_pow]
  have h2s : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  set w : ℝ → ℂ := fun u => ((s * σ * (ζ u).re : ℝ) : ℂ) + (s * (ζ u).im : ℝ) * Complex.I with hw
  have hwd : ContDiff ℝ ∞ w :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Complex.reCLM.contDiff.comp hζ))).add
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Complex.imCLM.contDiff.comp hζ))).mul contDiff_const)
  have hwne : ∀ u, w u ≠ 0 := fun u e => hne u <| by
    have e0 := congrArg Complex.re e
    have e1 := congrArg Complex.im e
    simp [hw] at e0 e1
    have hs0 : s ≠ 0 := fun h => by simp [h] at h2s
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at h2σ
    simp [hs0, hσ0] at e0 e1
    exact Complex.ext e0 e1
  have hwx : ∀ {u A : ℝ}, ζ u = (s * A / r : ℝ) * turnDir σ r 0 → w u = (A : ℂ) := by
    intro u A e
    apply Complex.ext <;> simp [hw, e, turnDir]
    field_simp
    linear_combination A * (σ * σ) * h2s + A * h2σ
  obtain ⟨F, hF, hexp, hF0⟩ := Complex.exists_contDiff_log_of_normedSpace hwd hwne
    (y₀ := (0 : ℝ)) (c := (Real.log A₀ : ℂ))
    (by rw [← Complex.ofReal_exp, Real.exp_log hA₀, hwx h₀])
  have hF1 : Complex.exp (F 1) = Complex.exp (Real.log A₁ : ℂ) := by
    rw [hexp, hwx h₁, ← Complex.ofReal_exp, Real.exp_log hA₁]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hF1
  refine ⟨fun u => (F u).im, fun u => Real.exp (F u).re, k, Complex.imCLM.contDiff.comp hF,
    (Complex.reCLM.contDiff.comp hF).exp, fun u => Real.exp_pos _, by simp [hF0], by simp [hk],
    by simp [hF0, Real.exp_log hA₀], by simp [hk, Real.exp_log hA₁], fun u => ?_⟩
  have hre : (Complex.exp (F u)).re = s * σ * (ζ u).re := by rw [hexp]; simp [hw]
  have him : (Complex.exp (F u)).im = s * (ζ u).im := by rw [hexp]; simp [hw]
  rw [Complex.exp_re] at hre
  rw [Complex.exp_im] at him
  apply Complex.ext
  · simp [turnDir, -Complex.ofReal_exp]
    field_simp
    linear_combination (-(s * σ)) * hre - (ζ u).re * (σ * σ * h2s + h2σ)
  · simp [turnDir, -Complex.ofReal_exp]
    field_simp
    linear_combination (-s) * him - (ζ u).im * h2s

end Skein.RogerYang.Quantum
