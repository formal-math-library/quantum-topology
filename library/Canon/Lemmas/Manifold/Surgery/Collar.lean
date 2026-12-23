/-
The collar of a framed sphere: limits along rays of the disc.
-/
import Canon.Manifold.FramedSphere

/-!
# Rays of the disc in a framed sphere

For a framed sphere `S : Sᵏ × Dᵐ ↪ M`, a unit vector `u` of `ℝᵏ⁺¹` and a vector `v` of the disc,
the points `S(u, θv)` tend to the point `S(u, 0)` of the core as `θ` decreases to `0`.  Hence a
map of the real line into `M` that is continuous at `0` and takes the value `S(u, θv)` at every
`θ` in `(0, 1]` takes the value `S(u, 0)` at `0`:
`Manifold.FramedSphere.Embedding.eq_toFun_zero_of_continuousAt`.
-/

open scoped Manifold Topology ContDiff
open Module Metric Set Filter

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Orientation I M} {k m : ℕ}

/-- A map `φ` of the real line into `M`, continuous at `0`, whose value at every `θ` in `(0, 1]`
is the point `S(u, θv)` of a framed sphere `S : Sᵏ × Dᵐ ↪ M`, where `‖v‖ ≤ 1`, takes at `0` the
value `S(u, 0)`, a point of the core. -/
theorem FramedSphere.Embedding.eq_toFun_zero_of_continuousAt (S : FramedSphere.Embedding o k m)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {v : EuclideanSpace ℝ (Fin m)}
    (hv : ‖v‖ ≤ 1) {φ : ℝ → M} (hφ : ContinuousAt φ 0)
    (h : ∀ (w : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 →
      (w : EuclideanSpace ℝ (Fin m)) = θ • v → φ θ = S.toFun (u, w)) :
    φ 0 = S.toFun (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
  obtain ⟨F, hF, hFS, -⟩ := S.exists_extension'
  have hψ : ContinuousAt (fun θ : ℝ => F (u, θ • v)) 0 :=
    (hF.continuous.comp
      (continuous_const.prodMk (continuous_id.smul continuous_const))).continuousAt
  have heq : φ =ᶠ[𝓝[>] (0 : ℝ)] fun θ => F (u, θ • v) := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
    have hw : θ • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hθ.1.le]
      exact mul_le_one₀ hθ.2 (norm_nonneg _) hv
    rw [h ⟨θ • v, hw⟩ θ hθ rfl]
    exact (hFS (u, ⟨θ • v, hw⟩)).symm
  have h1 : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) := hφ.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (F (u, (0 : ℝ) • v))) :=
    (hψ.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  rw [tendsto_nhds_unique h1 h2, zero_smul]
  exact hFS (u, ⟨0, mem_closedBall_self zero_le_one⟩)

end Manifold
