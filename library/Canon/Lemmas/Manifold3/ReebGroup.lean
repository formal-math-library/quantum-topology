/-
The Reeb flow is the flow of the Reeb vector field.
-/
import Canon.Lemmas.Manifold3.ReebReturn
import Mathlib.Dynamics.Flow

/-!
# The Reeb flow as a one-parameter group

## Main results

* `Manifold3.Reeb.isReebFlow_iff_exists_flow`: the Reeb flows of a contact form are the smooth flows
  whose lines are integral curves of the Reeb vector field.
-/

universe u

open scoped Manifold ContDiff

namespace Manifold3.Reeb

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The Reeb flow is the flow of the Reeb vector field.**  For a contact form `α` and the vector
field `R` with `α(R) = 1` and `dα(R, ·) = 0` the Reeb flows are the smooth flows of the manifold
whose lines are integral curves of `R`. -/
theorem isReebFlow_iff_exists_flow (hα : IsContactForm o α)
    {R : (x : M) → TangentSpace (𝓡 3) x}
    (hR : ∀ x, α x (fun _ => R x) = 1 ∧ ∀ w, Manifold.extDeriv (𝓡 3) α x ![R x, w] = 0)
    {φ : ℝ → M → M} :
    IsReebFlow α φ ↔ ∃ Φ : Flow ℝ M, (∀ t x, Φ t x = φ t x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ∀ x, IsMIntegralCurve (fun t => Φ t x) R := by
  obtain rfl : R = field hα := funext fun x => eq_field hα (hR x)
  refine ⟨fun h => ⟨⟨φ, h.1.continuous, fun s t x => (flow_trajectory hα h (h.2.2 x) s t).symm,
    h.2.1⟩, fun _ _ => rfl, h.1, fun x => isMIntegralCurve_field hα (h.2.2 x)⟩, ?_⟩
  rintro ⟨Φ, hΦ, h1, h2⟩
  obtain rfl : (fun t x => Φ t x) = φ := funext₂ hΦ
  refine ⟨h1, Φ.map_zero_apply, fun x => ⟨fun t => (h2 x t).mdifferentiableAt, fun t => ?_⟩⟩
  rw [(h2 x t).mfderiv]
  have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (field hα (Φ t x))) (1 : ℝ) = field hα (Φ t x) := one_smul ℝ _
  exact e.symm ▸ hR (Φ t x)

end Manifold3.Reeb
