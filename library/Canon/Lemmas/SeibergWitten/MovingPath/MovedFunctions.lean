/-
Functions with bounded derivatives that are moved in the time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.LineVacuum
import Canon.Lemmas.Topology.EquicontinuousSubsequence

/-!
# Limits of moved functions

A function on the product of the line with a closed three-manifold is moved in the time, further and
further. If it has bounded derivatives, a subsequence converges locally uniformly.

## Main result

* `SeibergWitten.MovingPath.exists_subseq_comp_add`
-/

open Filter Manifold Metric Set Topology
open SeibergWitten.VortexSurface (HasBoundedDerivs)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

/-- **Functions with bounded derivatives, moved in the time**, converge locally uniformly after the
choice of a subsequence. -/
theorem exists_subseq_comp_add {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {f : ℝ → Y → V}
    (hf : HasBoundedDerivs e f) (s : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ × Y → V, Continuous g ∧
      TendstoLocallyUniformly (fun n p => f (p.1 + s (φ n)) p.2) g atTop := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨M, hM⟩ := exists_derivSize_one_le hf
  obtain ⟨C, hC⟩ := hf.exists_norm_le []
  refine Equicontinuous.exists_subseq_tendstoLocallyUniformly
    (f := fun n (p : ℝ × Y) => f (p.1 + s n) p.2)
    (fun p => Metric.equicontinuousAt_iff_right.2 fun ε hε => ?_)
    fun p => ⟨closedBall 0 C, isCompact_closedBall 0 C, fun n => mem_closedBall_zero_iff.2 (hC _ _)⟩
  obtain ⟨N, hN, η, hη, h1⟩ := exists_nhds_norm_sub_le (V := V) he M p.2 (half_pos hε)
  filter_upwards [continuousAt_fst.eventually (closedBall_mem_nhds p.1 hη),
    continuousAt_snd.eventually hN] with q hq hqN n
  rw [dist_comm, dist_eq_norm]
  refine (h1 f hf.contMDiff hM _ _ ?_ _ hqN).trans_lt (half_lt_self hε)
  rw [add_sub_add_right_eq_sub]
  exact hq

end SeibergWitten.MovingPath
