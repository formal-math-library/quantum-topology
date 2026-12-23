import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak limits of bounded families of operators along an ultrafilter

A bounded family of operators on a Hilbert space converges in the weak operator topology along
every ultrafilter, and a von Neumann algebra contains the limits of its families.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded family of operators has a weak limit along an ultrafilter. -/
theorem exists_weakLimit {ι : Type*} (l : Ultrafilter ι) (x : ι → H →L[ℂ] H) {C : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ C) :
    ∃ a : H →L[ℂ] H, ∀ u v, Tendsto (fun i => ⟪u, x i v⟫_ℂ) l (𝓝 ⟪u, a v⟫_ℂ) := by
  have hb : ∀ u v i, ‖⟪u, x i v⟫_ℂ‖ ≤ C * ‖u‖ * ‖v‖ := by
    intro u v i
    calc ‖⟪u, x i v⟫_ℂ‖ ≤ ‖u‖ * ‖x i v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (C * ‖v‖) := by gcongr; exact (x i).le_of_opNorm_le (hx i) v
      _ = C * ‖u‖ * ‖v‖ := by ring
  have hlim : ∀ u v, ∃ c, Tendsto (fun i => ⟪u, x i v⟫_ℂ) l (𝓝 c) := fun u v => by
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) (C * ‖u‖ * ‖v‖)).ultrafilter_le_nhds
      (l.map fun i => ⟪u, x i v⟫_ℂ)
      (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall fun i => by
        show dist _ (0 : ℂ) ≤ _
        rw [dist_zero_right]; exact hb u v i)))
    exact ⟨c, hc⟩
  choose c hc using hlim
  have hcb : ∀ u v, ‖c u v‖ ≤ C * ‖u‖ * ‖v‖ := fun u v =>
    le_of_tendsto (hc u v).norm (Eventually.of_forall (hb u v))
  let B : H →L⋆[ℂ] H →L[ℂ] ℂ := LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u v => star (c v u))
      (fun u u' v => tendsto_nhds_unique (hc v (u + u')).star (by
        simpa [inner_add_right, map_add, star_add] using (hc v u).star.add (hc v u').star))
      (fun s u v => tendsto_nhds_unique (hc v (s • u)).star (by
        simpa [inner_smul_right, map_smul, star_mul'] using ((hc v u).star).const_mul (star s)))
      (fun u v v' => tendsto_nhds_unique (hc (v + v') u).star (by
        simpa [inner_add_left, star_add] using (hc v u).star.add (hc v' u).star))
      (fun s u v => tendsto_nhds_unique (hc (s • v) u).star (by
        simpa [inner_smul_left, star_mul'] using ((hc v u).star).const_mul s)))
    C (fun u v => by
      simp only [LinearMap.mk₂'ₛₗ_apply, norm_star]
      exact (hcb v u).trans (le_of_eq (by ring)))
  refine ⟨InnerProductSpace.continuousLinearMapOfBilin B, fun u v => ?_⟩
  have : ⟪u, InnerProductSpace.continuousLinearMapOfBilin B v⟫_ℂ = c u v := by
    rw [← inner_conj_symm, InnerProductSpace.continuousLinearMapOfBilin_apply]
    show star (star (c u v)) = c u v
    rw [star_star]
  rw [this]
  exact hc u v

/-- A von Neumann algebra contains the weak limits of its families. -/
theorem weakLimit_mem {ι : Type*} {l : Filter ι} [l.NeBot] (M : VonNeumannAlgebra H)
    {x : ι → H →L[ℂ] H} (hx : ∀ i, x i ∈ M) {a : H →L[ℂ] H}
    (h : ∀ u v, Tendsto (fun i => ⟪u, x i v⟫_ℂ) l (𝓝 ⟪u, a v⟫_ℂ)) : a ∈ M := by
  rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  simp only [mul_apply_eq_comp]
  refine tendsto_nhds_unique ?_ (h u (g v))
  have e : ∀ i, ⟪ContinuousLinearMap.adjoint g u, x i v⟫_ℂ = ⟪u, x i (g v)⟫_ℂ := fun i => by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun T : H →L[ℂ] H => ⟪u, T v⟫_ℂ)
      (VonNeumannAlgebra.mem_commutant_iff.1 hg (x i) (hx i)).symm
  rw [← ContinuousLinearMap.adjoint_inner_left]
  simpa only [e] using h (ContinuousLinearMap.adjoint g u) v

end TomitaTakesaki
