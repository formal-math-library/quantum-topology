/-
Maps of the unit interval and one-point manifolds, for tests of collar neighbourhoods.
-/
import Canon.Lemmas.Manifold.HomeomorphPullback
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maps of the unit interval, and one-point manifolds

Small facts about the manifold with boundary `[0, 1]` and about the real line that are used to
test collar neighbourhoods: a one-point subset as a manifold of dimension zero, self-maps of
`[0, 1]` given by real functions, the failure of differentiability at `0` of a one-sided inverse
of the squaring map, and the fact that an injective path in the line stays on one side of its
starting point.

## Main results

* `Manifold.singletonChartedSpace`, `Manifold.isManifold_singleton`: a one-point subset is a
  manifold of dimension zero.
* `Manifold.contMDiff_projIcc_comp_val`: a smooth real function that maps `[0, 1]` into itself
  induces a smooth self-map of the manifold `[0, 1]`.
* `Manifold.contDiffOn_val_comp_projIcc`: a smooth self-map of the manifold `[0, 1]` is a smooth
  real function on `[0, 1]`.
* `Manifold.not_differentiableWithinAt_of_comp_sq`, `Manifold.not_differentiableWithinAt_of_sq_eq`:
  a function `g` with `g (t ^ 2) = t`, or with `g t ^ 2 = t`, on `[0, 1]` is not differentiable
  at `0`.
* `Manifold.range_notMem_nhds_of_injective`: the image of an injective path `γ` in the line is
  not a neighbourhood of its starting point.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Manifold

section Singleton

variable {M : Type*} [TopologicalSpace M]

/-- The charts of a one-point subset `{x}` of a space as a manifold of dimension zero: the chart
is the unique map to the one-point space `Fin 0 → ℝ`.  Not an instance. -/
@[reducible] def singletonChartedSpace (x : M) : ChartedSpace (Fin 0 → ℝ) ({x} : Set M) :=
  (Homeomorph.homeomorphOfUnique ({x} : Set M) (Fin 0 → ℝ)).chartedSpacePullback

/-- With its chart to the one-point space, a one-point subset is a smooth manifold of dimension
zero. -/
theorem isManifold_singleton (x : M) :
    @IsManifold ℝ _ (Fin 0 → ℝ) _ _ (Fin 0 → ℝ) _ 𝓘(ℝ, Fin 0 → ℝ) ∞ ({x} : Set M) _
      (singletonChartedSpace x) :=
  Homeomorph.isManifold_pullback 𝓘(ℝ, Fin 0 → ℝ) _ ∞

end Singleton

section UnitInterval

/-- A smooth real function that maps `[0, 1]` into itself induces a smooth self-map of the
manifold with boundary `[0, 1]`. -/
theorem contMDiff_projIcc_comp_val {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun t : Icc (0 : ℝ) 1 => projIcc (0 : ℝ) 1 zero_le_one (g t)) :=
  (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
    (hg.contMDiff.comp contMDiff_subtypeVal_Icc) (fun t => hmem t t.2)

/-- A smooth self-map `f` of the manifold with boundary `[0, 1]`, read as the real function
`s ↦ f s` of the points `s` of `[0, 1]`, is smooth on `[0, 1]`. -/
theorem contDiffOn_val_comp_projIcc {f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hf : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f) :
    ContDiffOn ℝ ∞ (fun s : ℝ => (f (projIcc (0 : ℝ) 1 zero_le_one s) : ℝ)) (Icc 0 1) :=
  contMDiffOn_iff_contDiffOn.1
    ((contMDiff_subtypeVal_Icc.comp hf).comp_contMDiffOn contMDiffOn_projIcc)

end UnitInterval

section Real

/-- A function `g` with `g (t ^ 2) = t` for `t` in `[0, 1]`, a one-sided inverse of the squaring
map, is not differentiable at `0` within `[0, 1]`: the square root has no derivative at `0`. -/
theorem not_differentiableWithinAt_of_comp_sq {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, g (t ^ 2) = t) : ¬ DifferentiableWithinAt ℝ g (Icc 0 1) 0 := by
  intro hd
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : HasDerivWithinAt g (derivWithin g (Icc 0 1) 0) (Icc 0 1) ((0 : ℝ) ^ 2) := by
    simpa using hd.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ) ^ 1) (Icc 0 1) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => t ^ 2) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun t ht =>
    ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
  have h3 : HasDerivWithinAt (g ∘ fun t : ℝ => t ^ 2)
      (derivWithin g (Icc 0 1) 0 * (2 * (0 : ℝ) ^ 1)) (Icc 0 1) 0 :=
    HasDerivWithinAt.comp (h := fun t : ℝ => t ^ 2) (h₂ := g) 0 h1 h2 hmaps
  have h4 : HasDerivWithinAt (g ∘ fun t : ℝ => t ^ 2) 1 (Icc 0 1) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) _).congr (fun t ht => hg t ht) (hg 0 h0)
  have h5 := (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _ h3 h4
  simp at h5

/-- A function `g` with `g t ^ 2 = t` for `t` in `[0, 1]`, a square root, is not differentiable
at `0` within `[0, 1]`. -/
theorem not_differentiableWithinAt_of_sq_eq {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, g t ^ 2 = t) : ¬ DifferentiableWithinAt ℝ g (Icc 0 1) 0 := by
  intro hd
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hg0 : g 0 = 0 := by
    have h := hg 0 h0
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  have h2 : HasDerivWithinAt (fun t => g t ^ 2)
      (2 * g 0 * derivWithin g (Icc 0 1) 0) (Icc 0 1) 0 := by
    simpa using hd.hasDerivWithinAt.fun_pow 2
  have h4 : HasDerivWithinAt (fun t => g t ^ 2) 1 (Icc 0 1) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) _).congr (fun t ht => hg t ht) (hg 0 h0)
  have h5 := (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _ h2 h4
  simp [hg0] at h5

/-- The image of an injective continuous map `γ` of the interval `[0, ε]` to the line is not a
neighbourhood of the point `γ 0`: the map is strictly monotone, so its image lies on one side of
`γ 0`. -/
theorem range_notMem_nhds_of_injective {ε : ℝ} (hε : 0 ≤ ε) {γ : Icc (0 : ℝ) ε → ℝ}
    (hc : Continuous γ) (hi : Function.Injective γ) :
    range γ ∉ 𝓝 (γ ⟨0, left_mem_Icc.2 hε⟩) := by
  set g : ℝ → ℝ := fun s => γ (projIcc 0 ε hε s) with hgdef
  have hgc : ContinuousOn g (Icc 0 ε) := (hc.comp continuous_projIcc).continuousOn
  have hgi : InjOn g (Icc 0 ε) := by
    intro s hs t ht hst
    have h := hi hst
    rw [projIcc_of_mem hε hs, projIcc_of_mem hε ht] at h
    exact congrArg Subtype.val h
  have hval : ∀ t : Icc (0 : ℝ) ε, γ t = g t := fun t => by
    simp only [hgdef, projIcc_val]
  have h0 : γ ⟨0, left_mem_Icc.2 hε⟩ = g 0 := hval _
  rw [h0]
  intro hn
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hn
  have hlo : g 0 - δ / 2 ∈ Metric.ball (g 0) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hhi : g 0 + δ / 2 ∈ Metric.ball (g 0) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  rcases hgc.strictMonoOn_of_injOn_Icc' hε hgi with hm | ha
  · obtain ⟨t, ht⟩ := hball hlo
    have h1 : g 0 ≤ g t := hm.monotoneOn (left_mem_Icc.2 hε) t.2 t.2.1
    rw [hval] at ht
    linarith
  · obtain ⟨t, ht⟩ := hball hhi
    have h1 : g t ≤ g 0 := ha.antitoneOn (left_mem_Icc.2 hε) t.2 t.2.1
    rw [hval] at ht
    linarith

end Real

end Manifold
