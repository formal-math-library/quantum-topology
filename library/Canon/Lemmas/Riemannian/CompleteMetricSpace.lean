/-
Completeness of a Riemannian metric as completeness of a metric space.
-/
import Canon.Riemannian.Complete
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Complete Riemannian metrics and complete metric spaces

## Main result

* `Riemannian.isComplete_iff_completeSpace_of_inner_eq`: on a Riemannian manifold in the sense of
  Mathlib the metric is complete exactly when the manifold is a complete metric space.
-/

open Bundle Filter
open scoped Manifold ContDiff ENNReal

namespace Riemannian

/-- **Completeness is that of the metric space.**  Let `M` be a Riemannian manifold in the sense of
Mathlib: a metric space whose distance is the infimum of the lengths of paths, for the inner
products of the tangent spaces.  Then the metric `g` that these inner products form is complete
exactly when `M` is a complete metric space. -/
theorem isComplete_iff_completeSpace_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [h : RiemannianBundle fun x : M => TangentSpace 𝓘(ℝ, E) x] [IsRiemannianManifold 𝓘(ℝ, E) M]
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x}
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), g.inner x v w = inner ℝ v w) :
    IsComplete g ↔ CompleteSpace M := by
  obtain rfl : h = ⟨g.toRiemannianMetric⟩ := by
    obtain ⟨⟨i, _⟩⟩ := h
    obtain rfl : i = g.inner := by
      ext x v w
      exact (hg x v w).symm
    rfl
  have hε {P : ℝ≥0∞ → Prop} (hP : Monotone P) :
      (∀ ε : ℝ, 0 < ε → P (ENNReal.ofReal ε)) ↔ ∀ ε > 0, P ε := by
    refine ⟨fun H ε h0 => ?_, fun H ε h0 => H _ (ENNReal.ofReal_pos.2 h0)⟩
    obtain ⟨δ, h0', hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h0
    exact hP hδ.le (by simpa using H δ (by exact_mod_cast h0'))
  have hc (u : ℕ → M) := (hε (P := fun ε => ∃ N, ∀ m ≥ N, ∀ k ≥ N, edist (u m) (u k) < ε)
    fun _ _ hab ⟨N, hN⟩ => ⟨N, fun m hm k hk => (hN m hm k hk).trans_le hab⟩).trans
      EMetric.cauchySeq_iff.symm
  have ht (u : ℕ → M) (x : M) := (hε (P := fun ε => ∃ N, ∀ m ≥ N, edist (u m) x < ε)
    fun _ _ hab ⟨N, hN⟩ => ⟨N, fun m hm => (hN m hm).trans_le hab⟩).trans
      EMetric.tendsto_atTop.symm
  simp only [IsComplete, ← IsRiemannianManifold.out, hc, ht]
  exact ⟨EMetric.complete_of_cauchySeq_tendsto, fun _ _ hu => cauchySeq_tendsto_of_complete hu⟩

end Riemannian
