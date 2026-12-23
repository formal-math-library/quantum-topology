import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity

/-!
# A sign function from a two-colouring of the complement of a closed set

A function `ε` with values `±1` on the complement of a closed subset `A` of a metrizable space,
continuous there, which takes both values near every point of `A`, gives a continuous real
function whose zero set is `A` and which takes both signs near every point of `A`: multiply
`ε` by the distance to `A`.

## Main results

* `Surface.exists_continuous_sign_of_colouring`: the sign function of a two-colouring.
-/

open Set Topology

namespace Surface

/-- A two-colouring `ε` of the complement of a closed subset `A` of a metrizable space (values
`1` and `-1`, continuous off `A`) which takes both values in every neighbourhood of every point
of `A` gives a sign function of `A`: a continuous function `σ` with zero set `A` which takes a
positive and a negative value in every neighbourhood of every point of `A`. -/
theorem exists_continuous_sign_of_colouring {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] {A : Set X} (hA : IsClosed A) {ε : X → ℝ}
    (hε : ContinuousOn ε Aᶜ) (hε1 : ∀ p ∉ A, ε p = 1 ∨ ε p = -1)
    (hflip : ∀ p ∈ A, ∀ W ∈ 𝓝 p, (∃ q ∈ W \ A, ε q = 1) ∧ ∃ q ∈ W \ A, ε q = -1) :
    ∃ σ : X → ℝ, Continuous σ ∧ A = σ ⁻¹' {0} ∧
      ∀ p ∈ A, ∀ W ∈ 𝓝 p, (∃ q ∈ W, 0 < σ q) ∧ ∃ q ∈ W, σ q < 0 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · refine ⟨ε, ?_, ?_, fun p hp => (notMem_empty p hp).elim⟩
    · rw [compl_empty] at hε
      exact continuousOn_univ.1 hε
    · refine (eq_empty_of_forall_notMem fun p hp => ?_).symm
      have h0 : ε p = 0 := hp
      rcases hε1 p (notMem_empty p) with h | h <;> rw [h] at h0 <;> norm_num at h0
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hpos : ∀ q, q ∉ A → 0 < Metric.infDist q A := fun q hq =>
    (hA.notMem_iff_infDist_pos hne).1 hq
  let σ : X → ℝ := fun p => if p ∈ A then 0 else ε p * Metric.infDist p A
  have hσA : ∀ p, p ∈ A → σ p = 0 := fun p hp => if_pos hp
  have hσ : ∀ p, p ∉ A → σ p = ε p * Metric.infDist p A := fun p hp => if_neg hp
  refine ⟨σ, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p ∈ A
    · have hb : ∀ q, |σ q| ≤ Metric.infDist q A := fun q => by
        by_cases hq : q ∈ A
        · rw [hσA q hq, abs_zero]
          exact Metric.infDist_nonneg
        · rw [hσ q hq, abs_mul, abs_of_nonneg Metric.infDist_nonneg]
          rcases hε1 q hq with h | h <;> rw [h] <;> norm_num
      have ht : Filter.Tendsto (fun q => Metric.infDist q A) (𝓝 p) (𝓝 0) := by
        have h := (Metric.continuous_infDist_pt A).tendsto p
        rwa [(hA.mem_iff_infDist_zero hne).1 hp] at h
      have hn : Filter.Tendsto (fun q => -Metric.infDist q A) (𝓝 p) (𝓝 0) := by
        simpa only [neg_zero] using ht.neg
      have h0 : Filter.Tendsto σ (𝓝 p) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hn ht (fun q => neg_le_of_abs_le (hb q))
          fun q => le_of_abs_le (hb q)
      change Filter.Tendsto σ (𝓝 p) (𝓝 (σ p))
      rwa [hσA p hp]
    · have hev : (fun q => ε q * Metric.infDist q A) =ᶠ[𝓝 p] σ := by
        filter_upwards [hA.isOpen_compl.mem_nhds hp] with q hq
        exact (hσ q hq).symm
      exact ((hε.continuousAt (hA.isOpen_compl.mem_nhds hp)).mul
        (Metric.continuous_infDist_pt A).continuousAt).congr hev
  · ext p
    refine ⟨fun hp => hσA p hp, fun hp => ?_⟩
    by_contra hpA
    have h0 : σ p = 0 := hp
    rw [hσ p hpA] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · rcases hε1 p hpA with h1 | h1 <;> rw [h1] at h <;> norm_num at h
    · exact (hpos p hpA).ne' h
  · intro p hp W hW
    obtain ⟨⟨q, ⟨hqW, hqA⟩, hq1⟩, ⟨q', ⟨hqW', hqA'⟩, hq1'⟩⟩ := hflip p hp W hW
    refine ⟨⟨q, hqW, ?_⟩, ⟨q', hqW', ?_⟩⟩
    · rw [hσ q hqA, hq1, one_mul]
      exact hpos q hqA
    · rw [hσ q' hqA', hq1', neg_one_mul]
      exact neg_neg_of_pos (hpos q' hqA')

end Surface
