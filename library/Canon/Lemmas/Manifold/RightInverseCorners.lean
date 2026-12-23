/-
The inverse function theorem for maps from a manifold without boundary into a manifold with
boundary: a map with bijective differential has a smooth local right inverse.
-/
import Canon.Lemmas.Manifold.LocalRightInverse

/-!
# Local right inverses of maps into a manifold with boundary

Let `M` be a manifold without boundary, modelled on a complete normed space, and `N` a manifold
with any model with corners.  A map `M → N` with bijective differential at a point takes that
point to an interior point and has a smooth right inverse near its image; both statements of
`Canon.Lemmas.Manifold.LocalRightInverse` hold for it:

* `Manifold.exists_contMDiffAt_rightInverse_of_corners`: a map that is `C^n` at `x` with
  bijective differential there has a right inverse near `f x` which is `C^n` at `f x`;
* `Manifold.contMDiffAt_of_comp_eventuallyEq_of_corners`: if moreover `φ ∘ f` agrees near `x`
  with a map that is `C^n` at `x`, then `φ` is `C^n` at `f x`.

The proof composes `f` with a chart of `N` and applies the case without boundary.
-/

open scoped Manifold Topology ContDiff

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' 1 N] {n : WithTop ℕ∞}

/-- The inverse function theorem for a map from a manifold without boundary into a manifold with
corners, with a local right inverse: a map that is `C^n` at `x`, for some `n ≠ 0`, with
bijective differential there has a right inverse near `f x` which is `C^n` at `f x` and sends
`f x` to `x`. -/
theorem exists_contMDiffAt_rightInverse_of_corners {f : M → N} {x : M} (hn : n ≠ 0)
    (hf : ContMDiffAt 𝓘(ℝ, E) I' n f x)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, E) I' f x)) :
    ∃ g : N → M, g (f x) = x ∧ ContMDiffAt I' 𝓘(ℝ, E) n g (f x) ∧
      ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  set ψ := extChartAt I' (f x) with hψ
  have hψs : ContMDiffAt I' 𝓘(ℝ, F) n ψ (f x) := contMDiffAt_extChartAt
  have hψd : MDifferentiableAt I' 𝓘(ℝ, F) ψ (f x) :=
    mdifferentiableAt_extChartAt (mem_chart_source H' (f x))
  have hfd : MDifferentiableAt 𝓘(ℝ, E) I' f x := hf.mdifferentiableAt hn
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n (ψ ∘ f) x := hψs.comp x hf
  have hbij2 : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (ψ ∘ f) x) := by
    rw [mfderiv_comp x hψd hfd]
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I') (mem_extChartAt_source (f x))
    have h1 : Function.Bijective (mfderiv I' 𝓘(ℝ, F) ψ (f x)) := by
      rw [hψ, ← he]
      exact e.bijective
    exact h1.comp hbij
  obtain ⟨g₂, hg1, hg2, hg3⟩ := exists_contMDiffAt_rightInverse hn hcomp hbij2
  have hgc : ContMDiffAt I' 𝓘(ℝ, E) n (g₂ ∘ ψ) (f x) := hg2.comp (f x) hψs
  have hgx : (g₂ ∘ ψ) (f x) = x := hg1
  refine ⟨g₂ ∘ ψ, hgx, hgc, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 (f x), y ∈ ψ.source := extChartAt_source_mem_nhds (f x)
  have h2 : ∀ᶠ y in 𝓝 (f x), ψ (f (g₂ (ψ y))) = ψ y :=
    (continuousAt_extChartAt (f x)).eventually hg3
  have h3 : ∀ᶠ y in 𝓝 (f x), f ((g₂ ∘ ψ) y) ∈ ψ.source := by
    have hfc : ContinuousAt f ((g₂ ∘ ψ) (f x)) := by
      rw [hgx]
      exact hf.continuousAt
    have hc : ContinuousAt (f ∘ (g₂ ∘ ψ)) (f x) := hfc.comp hgc.continuousAt
    apply hc.preimage_mem_nhds
    simp only [Function.comp_apply] at hgx ⊢
    rw [hgx]
    exact extChartAt_source_mem_nhds (f x)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  exact ψ.injOn hy3 hy1 hy2

/-- Smoothness descends along a map with bijective differential from a manifold without boundary
into a manifold with corners: if `f` is `C^n` at `x`, for some `n ≠ 0`, with bijective
differential there, and `φ ∘ f` agrees near `x` with a map that is `C^n` at `x`, then `φ` is
`C^n` at `f x`. -/
theorem contMDiffAt_of_comp_eventuallyEq_of_corners {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ G H} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H P] {f : M → N} {f' : M → P} {φ : N → P} {x : M}
    (hn : n ≠ 0) (hf : ContMDiffAt 𝓘(ℝ, E) I' n f x)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, E) I' f x))
    (hf' : ContMDiffAt 𝓘(ℝ, E) J n f' x) (h : ∀ᶠ z in 𝓝 x, φ (f z) = f' z) :
    ContMDiffAt I' J n φ (f x) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_contMDiffAt_rightInverse_of_corners hn hf hbij
  have h1 : ContMDiffAt I' J n (f' ∘ g) (f x) := hf'.comp_of_eq hg2 hg1
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ y in 𝓝 (f x), φ (f (g y)) = f' (g y) := by
    have hc : Filter.Tendsto g (𝓝 (f x)) (𝓝 x) := by
      have := hg2.continuousAt
      rw [ContinuousAt, hg1] at this
      exact this
    exact hc.eventually h
  filter_upwards [h2, hg3] with y hy2 hy3
  rw [Function.comp_apply, ← hy2, hy3]

end Manifold
