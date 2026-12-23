/-
The partition function as the integral of the product of the tetrahedral weights.
-/
import Canon.Lemmas.QuantumTeichmuller.ConstraintProduct
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Pushforward

/-!
# Gluing the tetrahedral weights

On an admissible triangulation the partition function is the product of the tetrahedral weights,
with their delta functions, integrated over all face variables.  The delta functions are limits of
functions, and the integral is that of the product cut off far out, in the limit of wide cut-offs.

## Main result

* `QuantumTeichmuller.OrderedTriangulation.Shape.exists_tendsto_glued`
-/

open Filter MeasureTheory OscillatoryIntegral Topology
open scoped ContDiff SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ}

/-- **The partition function is the glued product of the tetrahedral weights.**  Replace the delta
functions by `c ρ(c t)`, for a function `ρ` with integral one, and cut the product off by
`χ (x / N)`, for a function `χ` with `χ 0 = 1`.  The integrals over all face variables of its
product with a test function of the boundary variables tend, first as `c` and then as `N` tends to
infinity, to the partition function. -/
theorem Shape.exists_tendsto_glued (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hX : X.IsNondegenerate)
    (α : X.Shape) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (hρ₀ : ∀ t, 0 ≤ ρ t) (hρ₁ : ∫ t, ρ t = 1)
    {χ : (X.Face → ℝ) → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (h0 : χ 0 = 1) :
    ∃ J : ℕ → ℂ, (∀ N : ℕ, Tendsto (fun c : ℝ => ∫ x, (∏ t, c * ρ (c * X.faceForms x t) : ℝ) *
        (α.integrand b x * (φ (X.boundaryValues x) * χ ((1 / ((N : ℝ) + 1)) • x)))) atTop
          (𝓝 (J N))) ∧ Tendsto J atTop (𝓝 (α.partitionFunction b φ)) := by
  obtain ⟨T, hT, hT'⟩ := α.exists_extension hQ hb hX
  have := isFiniteMeasureOnCompacts_constraintMeasure hX.1
  have hbv : Continuous X.boundaryValues := continuous_pi fun s => continuous_apply _
  have hc (N : ℕ) : Continuous fun x =>
      α.integrand b x * (φ (X.boundaryValues x) * χ ((1 / ((N : ℝ) + 1)) • x)) :=
    (α.continuous_integrand hQ hb).mul ((φ.continuous.comp hbv).mul
      (hχ.continuous.comp (continuous_const_smul _)))
  have hs (N : ℕ) : HasCompactSupport fun x =>
      α.integrand b x * (φ (X.boundaryValues x) * χ ((1 / ((N : ℝ) + 1)) • x)) :=
    ((hχc.comp_smul (by positivity)).mul_left).mul_left
  refine ⟨_, fun N => tendsto_integral_prod_faceForms hX.1 hρ hρc hρ₀ hρ₁ (hc N) (hs N), ?_⟩
  let P : (X.Face → ℝ) →L[ℝ] X.BoundaryFace → ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp X.decayForm
  have h := hT'.tendsto_cutoff φ P (fun _ => le_rfl) (g := hχc.toSchwartzMap hχ) h0
    (ContinuousLinearMap.id ℝ _)
  rw [show T (fun x => φ (P x)) = α.partitionFunction b φ from α.eq_partitionFunction hQ hb hX
    (fun ψ => hT ψ (α.integrable_integrand_mul hQ hb hX.1 ψ)) hT' φ] at h
  exact h.congr fun N => hT _ ((hc N).integrable_of_hasCompactSupport (hs N))

end QuantumTeichmuller.OrderedTriangulation
