/-
Limits of means over the terms of a theta function.
-/
import Canon.Lemmas.Checks.RiemannTheta

/-!
# Limits of theta means

In the kernels of Borot and Eynard a function of the lattice points is averaged with the terms of a
theta function.  If the function tends to a constant, then so does the mean.

## Main result

* `RefinedNotions.TopologicalRecursion.tendsto_mean_thetaTerm`: the limit of the mean.
-/

noncomputable section

open Filter
open scoped Topology Real

namespace RefinedNotions.TopologicalRecursion

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- The mean over the terms of a theta function tends to `L` if the function that is averaged tends
to `L` at each lattice point and does not grow faster than an exponential function. -/
theorem tendsto_mean_thetaTerm (hτ : (τ.map Complex.im).PosDef) (μ ν : Fin g → ℂ) {ι : Type*}
    {l : Filter ι} {w : ι → Fin g → ℂ} {w₀ : Fin g → ℂ} (hw : Tendsto w l (𝓝 w₀))
    (h0 : RiemannSurface.thetaWithCharacteristic τ μ ν w₀ ≠ 0) {F : ι → (Fin g → ℂ) → ℂ} {L : ℂ}
    (C : ℝ) (hF : ∀ q, Tendsto (fun s => F s q) l (𝓝 L))
    (hC : ∀ᶠ s in l, ∀ q, ‖F s q‖ ≤ C * Real.exp (2 * π * ∑ i, ‖q i‖)) :
    Tendsto (fun s => (∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν (w s) p *
      F s fun i => p i + μ i) / RiemannSurface.thetaWithCharacteristic τ μ ν (w s)) l (𝓝 L) := by
  obtain ⟨u, hu, h⟩ := Checks.RiemannTheta.exists_majorant hτ μ ν (‖w₀‖ + 1)
  have h1 : Tendsto (fun s => ∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν (w s) p *
      F s fun i => p i + μ i) l (𝓝 (∑' p, RiemannSurface.thetaTerm τ μ ν w₀ p * L)) := by
    refine tendsto_tsum_of_dominated_convergence (hu.mul_left |C|) (fun p => ?_) ?_
    · exact ((Checks.RiemannTheta.hasFDerivAt_thetaTerm μ ν w₀ p).continuousAt.tendsto.comp hw).mul
        (hF _)
    · filter_upwards [hC, hw.norm.eventually_le_const (lt_add_one ‖w₀‖)] with s hs hws p
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left ((hs _).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_pos _).le)) (norm_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h _ hws p) (abs_nonneg C)
  have h2 : Tendsto (fun s => RiemannSurface.thetaWithCharacteristic τ μ ν (w s)) l
      (𝓝 (RiemannSurface.thetaWithCharacteristic τ μ ν w₀)) :=
    ((Checks.RiemannTheta.differentiable_thetaWithCharacteristic hτ μ ν).continuous.tendsto
      w₀).comp hw
  have h3 := h1.div h2 h0
  rwa [tsum_mul_right, ← RiemannSurface.thetaWithCharacteristic, mul_div_cancel_left₀ _ h0] at h3

end RefinedNotions.TopologicalRecursion

end
