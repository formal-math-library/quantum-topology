import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Locally uniform convergence along sequences of points

A sequence of functions converges locally uniformly to a continuous function if it does so along
every convergent sequence of points.
-/

open Filter Topology

namespace KashaevVolumeConjecture.TwistKnots

/-- Locally uniform convergence to a continuous function follows from the convergence along all
convergent sequences of points. -/
theorem tendstoLocallyUniformlyOn_of_forall_seq {X E : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace E] {F : ℕ → X → E} {f : X → E} {s : Set X} (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, ∀ v : ℕ → X, Tendsto v atTop (𝓝 x) →
      Tendsto (fun n => F n (v n)) atTop (𝓝 (f x))) :
    TendstoLocallyUniformlyOn F f atTop s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  by_contra! hc
  obtain ⟨φ, hφ, hy⟩ := extraction_forall_of_frequently fun j : ℕ =>
    hc (s ∩ Metric.ball x (1 / (j + 1)))
      (inter_mem_nhdsWithin s (Metric.ball_mem_nhds x Nat.one_div_pos_of_nat))
  choose y hys hyε using hy
  set v : ℕ → X := Function.extend φ y fun _ => x with hv
  have hvφ : ∀ j, v (φ j) = y j := fun j => hφ.injective.extend_apply _ _ _
  have hvx : Tendsto v atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hδ
    refine ⟨φ J, fun n hn => ?_⟩
    by_cases hn' : ∃ j, φ j = n
    · obtain ⟨j, rfl⟩ := hn'
      rw [hvφ]
      exact (Metric.mem_ball.1 (hys j).2).trans_le
        ((Nat.one_div_le_one_div (hφ.le_iff_le.1 hn)).trans hJ.le)
    · rw [hv, Function.extend_apply' _ _ _ hn', dist_self]
      exact hδ
  have hyx : Tendsto y atTop (𝓝[s] x) :=
    tendsto_nhdsWithin_iff.2 ⟨(hvx.comp hφ.tendsto_atTop).congr hvφ,
      Eventually.of_forall fun j => (hys j).1⟩
  have h2 := ((hf x hx).tendsto.comp hyx).dist ((h x hx v hvx).comp hφ.tendsto_atTop)
  rw [dist_self] at h2
  obtain ⟨j, hj⟩ := (h2.eventually_lt_const hε).exists
  simp only [Function.comp_apply, hvφ] at hj
  exact absurd hj (hyε j).not_gt

end KashaevVolumeConjecture.TwistKnots
