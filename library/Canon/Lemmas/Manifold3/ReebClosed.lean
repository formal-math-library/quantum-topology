/-
The Reeb flow of a closed contact manifold is smooth.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.SmoothReeb
import Canon.Lemmas.Manifold.IntegralCurve.Compact

/-!
# Reeb trajectories on closed manifolds

## Main results

* `Manifold3.Reeb.contMDiff_field_of_compactSpace`, `Manifold3.Reeb.contMDiff_trajectory`: the Reeb
  field and its trajectories are smooth.
* `Manifold3.Reeb.trajectory_add_eq`: trajectories that meet are equal up to a shift.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold3.Reeb

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- On a closed manifold the Reeb field is smooth. -/
theorem contMDiff_field_of_compactSpace (hα : IsContactForm o α) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, field hα x⟩ : TangentBundle (𝓡 3) M) := by
  obtain ⟨X, hX, h1, h2⟩ := FurtherProofs.ContactClass.exists_reebField hα
  have h : X = field hα := funext fun x => eq_field hα ⟨by
    rw [← h1 x]
    congr 1
    funext k
    fin_cases k
    rfl, h2 x⟩
  exact h ▸ hX

/-- On a closed manifold Reeb trajectories are smooth. -/
theorem contMDiff_trajectory (hα : IsContactForm o α) {γ : ℝ → M} (hγ : IsReebTrajectory α γ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
  Manifold.contMDiff_of_isMIntegralCurve (isMIntegralCurve_field hα hγ)
    (contMDiff_field_of_compactSpace hα)

/-- On a closed manifold Reeb trajectories that meet are equal up to a shift. -/
theorem trajectory_add_eq (hα : IsContactForm o α) {γ γ' : ℝ → M} (hγ : IsReebTrajectory α γ)
    (hγ' : IsReebTrajectory α γ') {t t' : ℝ} (h : γ t = γ' t') (r : ℝ) :
    γ (t + r) = γ' (t' + r) := by
  have h1 := (isMIntegralCurve_field hα hγ).comp_add t
  have h2 := (isMIntegralCurve_field hα hγ').comp_add t'
  have h3 := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    ((contMDiff_field_of_compactSpace hα).of_le (by simp)) h1 h2 (t₀ := 0) (by simpa using h)
  simpa [add_comm] using congrFun h3 r

end Manifold3.Reeb
