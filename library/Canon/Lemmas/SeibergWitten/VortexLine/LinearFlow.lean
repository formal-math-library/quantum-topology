/-
The linear flow along the closed orbit of a tube.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.SeibergWitten.VortexLine.NearApproximate
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# The linear flow of a tube

## Main results

* `SeibergWitten.VortexLine.LinearTube.exists_linearFlow`: the linear flow along the orbit.
* `SeibergWitten.VortexSurface.IsFlatBelow.eq_zero_of_apply_eq`: it has no periodic vectors.
-/

open Complex Manifold Set
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten

open VortexLine VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The linear flow along the orbit of a tube. -/
theorem VortexLine.LinearTube.exists_linearFlow (T : LinearTube e) : ∃ Φ : ℝ → ℂ →L[ℝ] ℂ,
    Φ 0 = ContinuousLinearMap.id ℝ ℂ ∧ ∀ t z,
      HasDerivAt (fun s => Φ s z) (flow (T.rotation t) (T.shear t) (Φ t z)) t := by
  let A (t : ℝ) : ℂ →L[ℝ] ℂ := (I * T.rotation t) • ContinuousLinearMap.id ℝ ℂ +
    T.shear t • (conjCLE : ℂ →L[ℝ] ℂ)
  have hA : Continuous A := ((continuous_const.mul (continuous_ofReal.comp
    T.contDiff_rotation.continuous)).smul continuous_const).add
      (T.contDiff_shear.continuous.smul continuous_const)
  obtain ⟨Φ, hΦ0, hΦ⟩ := LinearEquationLine.exists_solution hA
  exact ⟨Φ, hΦ0, fun t z => (ContinuousLinearMap.apply ℝ ℂ z).hasFDerivAt.comp_hasDerivAt t (hΦ t)⟩

variable {v : Y → Fin 3 → ℝ} {L : ℝ} {ι : Type*} {T : ι → LinearTube e}

/-- The linear flow along the orbits has no periodic vectors. -/
theorem VortexSurface.IsFlatBelow.eq_zero_of_apply_eq (h : IsFlatBelow v L T) {i : ι}
    {Φ : ℝ → ℂ →L[ℝ] ℂ} (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t z,
      HasDerivAt (fun s => Φ s z) (flow ((T i).rotation t) ((T i).shear t) (Φ t z)) t) {k : ℕ}
    (hk : 0 < k) {z : ℂ} (hz : Φ (k * (T i).period) z = z) : z = 0 := by
  obtain ⟨C, hC⟩ := (T i).exists_norm_flow_le
  have hp (t : ℝ) : (T i).rotation (t + k * (T i).period) = (T i).rotation t ∧
      (T i).shear (t + k * (T i).period) = (T i).shear t :=
    ⟨Function.Periodic.nat_mul (T i).rotation_add k t,
      Function.Periodic.nat_mul (T i).shear_add k t⟩
  have hl (t : ℝ) : LipschitzWith C.toNNReal (flow ((T i).rotation t) ((T i).shear t)) := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    have h1 : flow ((T i).rotation t) ((T i).shear t) z -
        flow ((T i).rotation t) ((T i).shear t) w =
          flow ((T i).rotation t) ((T i).shear t) (z - w) := by
      simp only [flow, map_sub]
      ring
    rw [dist_eq_norm, dist_eq_norm, h1]
    exact (hC t _).2.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  have h1 : (fun t => Φ (t + k * (T i).period) z) = fun t => Φ t z :=
    ODE_solution_unique_univ (v := fun t => flow ((T i).rotation t) ((T i).shear t))
      (s := fun _ => univ) (t₀ := 0) (fun t => (hl t).lipschitzOnWith)
      (fun t => ⟨by
        have h2 := (hΦ (t + k * (T i).period) z).comp_add_const t (k * (T i).period)
        rwa [(hp t).1, (hp t).2] at h2, trivial⟩) (fun t => ⟨hΦ t z, trivial⟩) (by simp [hz, hΦ0])
  have h2 := h.isNondegenerate i k hk (fun t => Φ t z) (fun t => hΦ t z) fun t => congrFun h1 t
  simpa [hΦ0] using congrFun h2 0

end SeibergWitten
