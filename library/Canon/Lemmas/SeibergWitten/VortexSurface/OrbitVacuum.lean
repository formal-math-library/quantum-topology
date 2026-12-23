/-
The vacuum of a section with zeros along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VacuumForm
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSection

/-!
# The vacuum of a section with zeros along closed orbits

## Main results

* `SeibergWitten.VortexSurface.IsOrbitSection.exists_isVacuum`: off its zeros such a section, divided
  by its norm, is the spinor of a vacuum.
-/

open Complex Manifold Set
open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {ι : Type*} {T : ι → LinearTube e}

/-- **The vacuum of a section.** Off its zeros a section with zeros along closed orbits, divided by its
norm, solves the Dirac equation of some connection, as `v` has no divergence. -/
theorem IsOrbitSection.exists_isVacuum {u : (y : Y) → TangentSpace (𝓡 3) y} {m : ι → ℕ} {σ : Y → ℍ[ℝ]}
    (hσ : IsOrbitSection he u v T m σ) (hu0 : ∀ y, u y ≠ 0)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hv0 : ∀ y, Manifold.FrameHodge.codifferential he (fun k x => v x k) y = 0) :
    ∃ x : MonopoleFloer.Field Y, LargeField.IsVacuum he u v {y | σ y = 0} x ∧
      ∀ y, σ y ≠ 0 → x.2 y = ‖σ y‖⁻¹ • σ y := by
  have hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => ‖σ y‖⁻¹ • σ y) {y | σ y ≠ 0} := fun y hy =>
    (((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id).comp_contMDiffAt
      (hσ.contMDiff y) |>.contMDiffWithinAt
  have h := LargeField.isVacuum_add (he := he) (v := v) (contMDiff_direction he u hus hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) (fun y => neg_eq_zero.1 (by
      simpa only [FrameHodge.codifferential] using hv0 y))
    (isOpen_ne_fun hσ.contMDiff.continuous continuous_const)
    (x := (fun _ => 0, fun y => ‖σ y‖⁻¹ • σ y)) contMDiffOn_const hs
    (fun y hy => norm_smul_inv_norm (𝕜 := ℝ) hy)
    (fun y _ => by rw [mul_smul_comm, hσ.imQ_mul, smul_mul_assoc])
  rw [show {y | σ y ≠ 0}ᶜ = {y | σ y = 0} from ext fun y => not_not] at h
  exact ⟨_, h, fun y _ => rfl⟩

end SeibergWitten.VortexSurface
