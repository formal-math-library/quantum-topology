/-
Local equations of submanifolds along local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.EquationTime
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local equations along local diffeomorphisms

Two functions on a manifold agree near a point up to a factor and a conjugation if they do so after
a local diffeomorphism.

## Main results

* `Manifold.IsConformalAt.congr`, `Manifold.IsConformalAt.eventually`,
  `Manifold.IsConformalAt.of_comp`
-/

open scoped Manifold ContDiff Topology
open Filter

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℂ}

namespace IsConformalAt

/-- The relation only depends on the functions near the point. -/
theorem congr {f' g' : M → ℂ} {x : M} (h : IsConformalAt I f g x) (hf : f' =ᶠ[𝓝 x] f)
    (hg : g' =ᶠ[𝓝 x] g) : IsConformalAt I f' g' x := by
  obtain ⟨a, ha, h0, h⟩ := h
  refine ⟨a, ha, h0, h.imp (fun h => ?_) fun h => ?_⟩
  all_goals
    filter_upwards [h, hf, hg] with y hy hy₁ hy₂
    rw [hy₁, hy₂, hy]

/-- The relation holds near the point as well. -/
theorem eventually {x : M} (h : IsConformalAt I f g x) : ∀ᶠ y in 𝓝 x, IsConformalAt I f g y := by
  obtain ⟨a, ha, h0, h1⟩ := h
  filter_upwards [ha.eventually_nhds, ha.self_of_nhds.continuousAt.eventually_ne h0,
    (h1.imp Eventually.eventually_nhds Eventually.eventually_nhds).elim
      (fun h => h.mono fun y hy => Or.inl hy) fun h => h.mono fun y hy => Or.inr hy] with y h2 h3 h4
    using ⟨a, h2, h3, h4⟩

/-- **The relation can be checked after a local diffeomorphism.** -/
theorem of_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] {φ : M' → M} {x : M'} (h : IsConformalAt I' (f ∘ φ) (g ∘ φ) x)
    (hφ : IsLocalDiffeomorphAt I' I ∞ φ x) : IsConformalAt I f g (φ x) := by
  have hx : hφ.localInverse (φ x) = x := hφ.localInverse_left_inv hφ.localInverse_mem_target
  have ho := hφ.localInverse.open_source.mem_nhds hφ.localInverse_mem_source
  rw [← hx] at h
  exact (h.comp_of_eventually (φ := hφ.localInverse) (mem_of_superset ho fun y hy =>
    hφ.localInverse.contMDiffOn.contMDiffAt (hφ.localInverse.open_source.mem_nhds hy))).congr
      (mem_of_superset ho fun y hy => congrArg f (hφ.localInverse_right_inv hy).symm)
      (mem_of_superset ho fun y hy => congrArg g (hφ.localInverse_right_inv hy).symm)

end IsConformalAt

end Manifold
