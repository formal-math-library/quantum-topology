import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.RegularCrossing

/-!
# Critical values on a level in a manifold without boundary

The theorem on critical values on a level, read in the charts in space.

## Main results

* `Canon.volume_image_critical_onLevel_space_eq_zero`
-/

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [SecondCountableTopology N]

/-- The values of a function at the regular points of a zero level at which its differential
vanishes along the level form a null set. -/
theorem volume_image_critical_onLevel_space_eq_zero {U : Set N} {q b : N → ℝ} (hU : IsOpen U)
    (hq : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ q U) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) :
    volume (q '' {x | x ∈ U ∧ b x = 0 ∧
      (∃ z : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x z ≠ (0 : ℝ)) ∧
      ∀ z : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x z = (0 : ℝ) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x z = (0 : ℝ)}) = 0 := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have hbd : (𝓡∂ 3).boundary N = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  have hb' := hb.contMDiffOn (s := univ)
  refine measure_mono_null (image_mono ?_) (volume_image_critical_onLevel_eq_zero hU
    (contMDiffOn_spaceHalfCharts hq) isOpen_univ (contMDiffOn_spaceHalfCharts hb'))
  rintro x ⟨hxU, hx0, ⟨z, hz⟩, hker⟩
  have hi := fun v => mfderiv_spaceHalfCharts_apply isOpen_univ hb' (mem_univ x) v
  have hj := fun v => mfderiv_spaceHalfCharts_apply hU hq hxU v
  set D := (isLocalDiffeomorph_id_spaceHalfCharts N).mfderivToContinuousLinearEquiv
    (n := ∞) (by simp) x
  refine ⟨hxU, mem_univ _, hx0, by simp [hbd], ⟨_, fun h => hz ((hi z).trans h)⟩, fun v hv => ?_⟩
  obtain ⟨v, rfl⟩ := D.surjective v
  exact (hj v).symm.trans (hker v ((hi v).trans hv))

end Canon

end
