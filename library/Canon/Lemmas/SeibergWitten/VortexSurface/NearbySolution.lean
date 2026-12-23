/-
Solutions of the Seiberg-Witten equations on the product near approximate solutions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.SolutionDecay

/-!
# Solutions near approximate solutions

A connection and a spinor on the product of the line with a closed three-manifold that converge to
non-degenerate monopoles and nearly solve the Seiberg-Witten equations are near a solution, if the
uniform estimates for the linearised equations hold. The solution converges to the same monopoles.

## Main result

* `SeibergWitten.VortexSurface.exists_solution_of_isUniformlyOnto`: the solution.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Solutions near approximate solutions** of the Seiberg-Witten equations on the product, with
non-degenerate limits. The perturbation may depend on the time for a while. -/
theorem exists_solution_of_isUniformlyOnto : ∃ N : ℝ, 1 ≤ N ∧ ∀ τ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ,
    ∀ (ρ r r' S : ℝ) (v₀ v₁ b b' : Y → Fin 3 → ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ)
      (A φ : ℝ → Y → ℍ[ℝ]) (x y : MonopoleFloer.Field Y), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => v p.1 p.2) →
      (∀ t y, v t y ⬝ᵥ v t y = 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
      (∀ t p, t ≤ -S → w t p = r • v₀ p - b p) → (∀ t p, S ≤ t → w t p = r' • v₁ p - b' p) →
      IsTame he u (perturbation v₀ b r) → IsTame he u (perturbation v₁ b' r') →
      FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v₀ b r) x →
      FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v₁ b' r') y →
      MonopoleFloer.IsNondegenerate he u (perturbation v₀ b r) (blowUp e x) →
      MonopoleFloer.IsNondegenerate he u (perturbation v₁ b' r') (blowUp e y) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      HasEnd e (fun p => imQ (x.1 p)) (fun t => A (-t)) → HasEnd e x.2 (fun t => φ (-t)) →
      HasEnd e (fun p => imQ (y.1 p)) A → HasEnd e y.2 φ →
      IsUniformlyOnto he u v m τ ρ χ A φ → pathMean e (pathError he u w A φ) ≤ ρ ^ (τ - 1) →
      ∃ V : ℝ → Y → SpinorPair,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
        (∃ δ > 0, ∀ l, ∃ B, ∀ t y, ‖pathDerivs e V l t y‖ ≤ B * Real.exp (-(δ * |t|))) ∧
        (∀ t p, pathError he u w A φ t p + pathHessian he u 1 A φ V t p +
          pathQuadratic (direction he u p) (V t p) (V t p) = 0) ∧
        pathMean e V ≤ ρ ^ (N * τ - 1) ∧ IsSlowlySmall he u v m (N * τ) ρ χ V := by
  refine ⟨128, by norm_num, fun τ hτ hNτ => ⟨4000 ^ (1 / τ), ?_⟩⟩
  intro ρ r r' S v₀ v₁ b b' v m w χ A φ x y hρ hv hv1 hw hw0 hw1 hq hq' hx hy hxn hyn hA hφ hAx hφx
    hAy hφy h hE
  have hρ1 : 1 ≤ ρ := (Real.one_le_rpow (by norm_num) (by positivity)).trans hρ
  have hz : 1000 * 4 ≤ ρ ^ τ := by
    have h1 := Real.rpow_le_rpow (by positivity) hρ hτ.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτ.ne', Real.rpow_one] at h1
    linarith
  obtain ⟨M, hM⟩ := (hasBoundedDerivs_of_hasEnd he hA (imQCLM.contMDiff.comp hx.smooth.1)
    (imQCLM.contMDiff.comp hy.smooth.1) hAx hAy).exists_norm_le []
  obtain ⟨M', hM'⟩ := (hasBoundedDerivs_of_hasEnd he hφ hx.smooth.2 hy.smooth.2 hφx
    hφy).exists_norm_le []
  obtain ⟨δ, hδ, hB⟩ := exists_norm_pathDerivs_pathError_le (he := he) hu hu0 hA hφ hw hw0 hw1
    hx.toIsStationary hy.toIsStationary hAx hφx hAy hφy
  obtain ⟨B, hB⟩ := hB []
  obtain ⟨V, hV, hVE, hV0, hV1, hVρ, hVs⟩ := h.exists_solution hu hu0 hρ1 hz hNτ hv hv1 hA hφ
    (fun t y => ⟨(hM t y).trans (le_max_left M M'), (hM' t y).trans (le_max_right M M')⟩)
    (contMDiff_pathError hu hu0 hA hφ hw) hδ hB hE
  exact ⟨V, hV, exists_norm_pathDerivs_le_exp hu hu0 hV hV0 hV1 hw hw0 hw1 hq hq' hx hy hxn hyn hA
    hφ hAx hφx hAy hφy hVE, hVE, hVρ, hVs⟩

end SeibergWitten.VortexSurface
