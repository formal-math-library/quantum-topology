import Canon.Lemmas.Manifold.HalfLine

/-!
# The derivative of the parametrisation of the half line

## Main results

* `Manifold.hasMFDerivWithinAt_halfLineMk`: the derivative of `t ↦ halfLineMk t` within `[0, ∞)`.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Within `[0, ∞)` the parametrisation `t ↦ halfLineMk t` of the half line has the derivative
`s ↦ s • single 0 1`, also at the end point. -/
theorem hasMFDerivWithinAt_halfLineMk {t : ℝ} (ht : 0 ≤ t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfLineMk (Ici 0) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  refine ⟨continuous_halfLineMk.continuousWithinAt, ?_⟩
  have h1 : HasFDerivWithinAt (fun s : ℝ => s • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (Ici 0) t := ((hasFDerivAt_id t).smul_const _).hasFDerivWithinAt
  simp only [mfld_simps, chartAt_self_eq]
  have key : ∀ s ∈ Ici (0 : ℝ), ((𝓡∂ 1) ∘ halfLineMk) s =
      s • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    intro s hs
    change (EuclideanSpace.single (0 : Fin 1) (max s 0) : EuclideanSpace ℝ (Fin 1)) = _
    rw [max_eq_left hs]
    ext i
    rw [Subsingleton.elim i 0]
    simp
  exact h1.congr key (key t ht)

end Manifold
