/-
Completeness passes to comparable metrics.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Riemannian.Complete

/-!
# Completeness of comparable metrics

`Riemannian.IsComplete.of_inner_le`: if `g` is complete and `g'` lies between two positive
multiples of `g`, then `g'` is complete.  For a flow with bounded Ricci tensor this carries
completeness from one time to every other.
-/

open Bundle Manifold
open scoped Manifold ContDiff ENNReal

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)}

/-- A metric between two positive multiples of a complete metric is complete. -/
theorem IsComplete.of_inner_le (hg : IsComplete g) {c : ℝ} (hc : 0 < c)
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), g'.inner x v v ≤ c ^ 2 * g.inner x v v)
    (h' : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v ≤ c ^ 2 * g'.inner x v v) :
    IsComplete g' := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  intro u hu
  obtain ⟨x, hx⟩ := hg u fun ε hε => by
    obtain ⟨N, hN⟩ := hu (ε / c) (div_pos hε hc)
    refine ⟨N, fun m hm k hk => (riemannianEDist_le_mul_of_inner_le g' g hc h' _ _).trans_lt ?_⟩
    have := ENNReal.mul_lt_mul_right hc0 ENNReal.ofReal_ne_top (hN m hm k hk)
    rwa [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ ε hc.ne'] at this
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx (ε / c) (div_pos hε hc)
  refine ⟨N, fun m hm => (riemannianEDist_le_mul_of_inner_le g g' hc h _ _).trans_lt ?_⟩
  have := ENNReal.mul_lt_mul_right hc0 ENNReal.ofReal_ne_top (hN m hm)
  rwa [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ ε hc.ne'] at this

end Riemannian
