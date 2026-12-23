/-
Hyperbolic Reeb orbits are those whose linearised return map has real eigenvalues.
-/
import Canon.Lemmas.Manifold3.ReebReturn

/-!
# Hyperbolic orbits by eigenvalues

The definition of a hyperbolic orbit leaves out the eigenvalues `1` and `-1` of the linearised
return map.  For nondegenerate Reeb dynamics neither occurs, as the orbit and its double cover have
no fixed vector in the plane of the form, so the hyperbolic orbits are those with a real eigenvalue.

## Main results

* `Manifold3.Reeb.isHyperbolicOrbit_iff_exists_eigenvalue`: the hyperbolic orbits are those with
  real eigenvalues.
-/

open scoped Manifold ContDiff
open Set

namespace Manifold3.Reeb

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {φ : ℝ → M → M}

/-- **Hyperbolic orbits are those with real eigenvalues.**  For nondegenerate Reeb dynamics a closed
orbit is hyperbolic exactly when its linearised return map has a real eigenvalue on the plane of the
form; that plane has dimension two, so both eigenvalues are then real. -/
theorem isHyperbolicOrbit_iff_exists_eigenvalue (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hφ : IsReebFlow α φ) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) :
    IsHyperbolicOrbit α (range γ) ↔ ∃ (v : E3) (r : ℝ), v ≠ 0 ∧ α (γ 0) (fun _ => v) = 0 ∧
      flowDifferential φ T (γ 0) v = r • v := by
  rw [isHyperbolicOrbit_range_iff hα hφ hγ]
  refine ⟨fun ⟨v, r, hv, _, _, h⟩ => ⟨v, r, hv, h⟩, fun ⟨v, r, hv, hk, h⟩ => ?_⟩
  obtain ⟨ψ, hψ, hnd⟩ := hn
  obtain rfl : ψ = φ := flow_unique hα hψ hφ
  have hT : ψ T (γ 0) = γ 0 := by
    rw [flow_trajectory hα hφ hγ.2.1, add_zero, ← zero_add T, hγ.2.2.1]
  have hP : ∀ S : ℝ, S ≠ 0 → ψ S (γ 0) = γ 0 → flowDifferential ψ S (γ 0) v ≠ v :=
    fun S hS hS' he => hv (hnd _ _ hS hS' v hk he)
  refine ⟨v, r, hv, ?_, ?_, hk, h⟩
  · rintro rfl
    exact hP T hγ.1.ne' hT (h.trans (one_smul ℝ v))
  · rintro rfl
    refine hP (T + T) (by linarith [hγ.1]) ?_ ?_
    · rw [flow_trajectory hα hφ hγ.2.1, add_zero, hγ.2.2.1, ← zero_add T, hγ.2.2.1]
    · rw [flowDifferential_add hα hφ, hT, h, map_smul, h, smul_smul]
      norm_num

end Manifold3.Reeb
