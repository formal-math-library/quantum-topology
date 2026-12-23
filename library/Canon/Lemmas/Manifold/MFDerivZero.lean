/-
Functions on a manifold with vanishing derivative on an open set are locally constant there.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Functions with vanishing derivative

A function from a manifold to a normed space that is differentiable with vanishing derivative at
every point of an open set is locally constant on that set, and constant on it when the set is
connected.
-/

open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function that is differentiable with vanishing derivative on an open set is locally
constant there. -/
theorem eventually_eq_of_mfderiv_eq_zero {U : Set M} (hU : IsOpen U) {s : M → F}
    (hmd : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ, F) s y)
    (hzero : ∀ y ∈ U, mfderiv I 𝓘(ℝ, F) s y = 0) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∀ᶠ y in 𝓝 x₀, s y = s x₀ := by
  set φ := extChartAt I x₀ with hφ
  set f : E → F := s ∘ φ.symm with hf
  set z₀ : E := φ x₀ with hz₀
  have hopen : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝[Set.range I] z₀ := by
    refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x₀) ?_
    have hc : ContinuousWithinAt φ.symm (Set.range I) z₀ :=
      (continuousAt_extChartAt_symm x₀).continuousWithinAt
    refine hc.preimage_mem_nhdsWithin (hU.mem_nhds ?_)
    rw [hz₀, hφ, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
    exact hx₀
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball z₀ ε ∩ Set.range I ⊆ φ.target ∩ φ.symm ⁻¹' U :=
    Metric.mem_nhdsWithin_iff.mp hopen
  set S : Set E := Metric.ball z₀ ε ∩ Set.range I with hS
  have hSconv : Convex ℝ S := (convex_ball _ _).inter I.convex_range
  have hz₀S : z₀ ∈ S := ⟨Metric.mem_ball_self hε, Set.mem_range_self _⟩
  have hmdw : ∀ z ∈ S, MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (Set.range I) z := by
    intro z hz
    exact (hmd _ (hball hz).2).comp_mdifferentiableWithinAt z
      (mdifferentiableWithinAt_extChartAt_symm (hball hz).1)
  have hder : ∀ z ∈ S, fderivWithin ℝ f (Set.range I) z = 0 := by
    intro z hz
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (Set.range I) z :=
      (I.uniqueDiffOn z hz.2).uniqueMDiffWithinAt
    rw [← mfderivWithin_eq_fderivWithin, hf,
      mfderiv_comp_mfderivWithin z (hmd _ (hball hz).2)
        (mdifferentiableWithinAt_extChartAt_symm (hball hz).1) hu, hzero _ (hball hz).2]
    exact ContinuousLinearMap.zero_comp _
  have hdiff : DifferentiableOn ℝ f S := fun z hz =>
    (mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hmdw z hz)).mono Set.inter_subset_right
  have hder' : ∀ z ∈ S, fderivWithin ℝ f S z = 0 := by
    intro z hz
    have hu : UniqueDiffWithinAt ℝ S z := by
      rw [hS, Set.inter_comm]
      exact (I.uniqueDiffOn z hz.2).inter (Metric.isOpen_ball.mem_nhds hz.1)
    rw [fderivWithin_subset Set.inter_subset_right hu
      (mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hmdw z hz)), hder z hz]
  have hconst : ∀ z ∈ S, f z = f z₀ := fun z hz =>
    hSconv.is_const_of_fderivWithin_eq_zero hdiff hder' hz hz₀S
  have hUn : (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Metric.ball z₀ ε ∈ 𝓝 x₀ :=
    Filter.inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt' (mem_extChartAt_source x₀)).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)))
  filter_upwards [hUn] with y hy
  have hyS : φ y ∈ S := ⟨hy.2, Set.mem_range_self _⟩
  have h1 := hconst _ hyS
  simp only [hf, Function.comp_apply, hz₀] at h1
  rwa [hφ, (extChartAt I x₀).left_inv hy.1,
    (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] at h1

/-- A function that is differentiable with vanishing derivative on a connected open set is
constant there. -/
theorem eq_of_mfderiv_eq_zero_of_isPreconnected {U : Set M} (hU : IsOpen U)
    (hc : IsPreconnected U) {s : M → F} (hmd : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ, F) s y)
    (hzero : ∀ y ∈ U, mfderiv I 𝓘(ℝ, F) s y = 0) {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    s x = s y := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hc
  have hloc : IsLocallyConstant fun p : U => s p := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have h := eventually_eq_of_mfderiv_eq_zero hU hmd hzero p.2
    exact (continuous_subtype_val.tendsto p).eventually h
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end Manifold
