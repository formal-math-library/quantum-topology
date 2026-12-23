/-
The inverse function theorem for maps between manifolds without boundary, in the form: a map with
bijective differential has a smooth local right inverse.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Local right inverses of maps with bijective differential

For manifolds modelled on complete normed spaces, without boundary:

* `Manifold.exists_contMDiffAt_rightInverse`: a map that is `C^n` at `x` with bijective
  differential there has a right inverse near `f x` which is `C^n` at `f x`;
* `Manifold.contMDiffAt_of_comp_eventuallyEq`: if moreover `φ ∘ f` agrees near `x` with a map
  that is `C^n` at `x`, then `φ` is `C^n` at `f x`.

The second statement is the tool for maps out of a manifold that is covered by the images of
such maps `f`: smoothness may be checked after composing with each of them.
-/

open scoped Manifold Topology ContDiff

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {n : WithTop ℕ∞}

/-- The inverse function theorem for manifolds without boundary, with a local right inverse: a
map that is `C^n` at `x`, for some `n ≠ 0`, with bijective differential there has a right inverse
near `f x` which is `C^n` at `f x` and sends `f x` to `x`. -/
theorem exists_contMDiffAt_rightInverse {f : M → N} {x : M} (hn : n ≠ 0)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n f x)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    ∃ g : N → M, g (f x) = x ∧ ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) n g (f x) ∧
      ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  set φ := chartAt E x with hφ
  set ψ := chartAt F (f x) with hψ
  set G : E → F := ψ ∘ f ∘ φ.symm with hG
  have hx : x ∈ φ.source := mem_chart_source E x
  have hfx : f x ∈ ψ.source := mem_chart_source F (f x)
  have hGφ : G (φ x) = ψ (f x) := by simp [hG, φ.left_inv hx]
  have hgd : ContDiffAt ℝ n G (φ x) := by
    have h := (contMDiffAt_iff.1 hf).2
    simpa [writtenInExtChartAt, hG, hφ, hψ, contDiffWithinAt_univ] using h
  have hmd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :=
    (hf.mdifferentiableAt hn).hasMFDerivAt
  have hfd : HasFDerivAt G (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) (φ x) := by
    have h := hmd.2
    rw [writtenInExtChartAt] at h
    refine hasFDerivWithinAt_univ.1 ?_
    simp only [hG, hφ, hψ, mfld_simps] at h ⊢
    exact h
  obtain ⟨f₀', hf₀'⟩ : ∃ f₀' : E ≃L[ℝ] F,
      (f₀' : E →L[ℝ] F) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
      (LinearMap.range_eq_top.2 hbij.2), by ext v; rfl⟩
  rw [← hf₀'] at hfd
  set Ginv : F → E := hgd.localInverse hfd hn with hGinv
  have hinv1 : Ginv (ψ (f x)) = φ x := by
    rw [← hGφ]
    exact hgd.localInverse_apply_image hfd hn
  have hinv2 : ContDiffAt ℝ n Ginv (ψ (f x)) := by
    rw [← hGφ]
    exact hgd.to_localInverse hfd hn
  have hinv3 : ∀ᶠ v in 𝓝 (ψ (f x)), G (Ginv v) = v := by
    rw [← hGφ]
    exact (hgd.hasStrictFDerivAt' hfd hn).eventually_right_inverse
  refine ⟨φ.symm ∘ Ginv ∘ ψ, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hinv1]
    exact φ.left_inv hx
  · have hc : ContinuousAt (φ.symm ∘ Ginv ∘ ψ) (f x) := by
      refine ContinuousAt.comp (g := φ.symm) ?_ (hinv2.continuousAt.comp (ψ.continuousAt hfx))
      simp only [Function.comp_apply, hinv1]
      exact φ.continuousAt_symm (φ.map_source hx)
    have hg1 : (φ.symm ∘ Ginv ∘ ψ) (f x) = x := by
      simp only [Function.comp_apply, hinv1]
      exact φ.left_inv hx
    rw [contMDiffAt_iff]
    refine ⟨hc, ?_⟩
    rw [hg1]
    have hev : Ginv =ᶠ[𝓝 (ψ (f x))] φ ∘ (φ.symm ∘ Ginv ∘ ψ) ∘ ψ.symm := by
      have h1 : ψ.target ∈ 𝓝 (ψ (f x)) := ψ.open_target.mem_nhds (ψ.map_source hfx)
      have h2 : Ginv ⁻¹' φ.target ∈ 𝓝 (ψ (f x)) := by
        apply hinv2.continuousAt.preimage_mem_nhds
        rw [hinv1]
        exact φ.open_target.mem_nhds (φ.map_source hx)
      filter_upwards [h1, h2] with v hv1 hv2
      simp only [Function.comp_apply, ψ.right_inv hv1]
      exact (φ.right_inv hv2).symm
    have h3 : ContDiffAt ℝ n (φ ∘ (φ.symm ∘ Ginv ∘ ψ) ∘ ψ.symm) (ψ (f x)) :=
      hinv2.congr_of_eventuallyEq hev.symm
    simpa [hφ, hψ, contDiffWithinAt_univ] using h3
  · have hc : ContinuousAt (φ.symm ∘ Ginv ∘ ψ) (f x) := by
      refine ContinuousAt.comp (g := φ.symm) ?_ (hinv2.continuousAt.comp (ψ.continuousAt hfx))
      simp only [Function.comp_apply, hinv1]
      exact φ.continuousAt_symm (φ.map_source hx)
    have hg1 : (φ.symm ∘ Ginv ∘ ψ) (f x) = x := by
      simp only [Function.comp_apply, hinv1]
      exact φ.left_inv hx
    have h1 : ∀ᶠ y in 𝓝 (f x), y ∈ ψ.source := ψ.open_source.mem_nhds hfx
    have h2 : ∀ᶠ y in 𝓝 (f x), G (Ginv (ψ y)) = ψ y :=
      (ψ.continuousAt hfx).eventually hinv3
    have h3 : ∀ᶠ y in 𝓝 (f x), f ((φ.symm ∘ Ginv ∘ ψ) y) ∈ ψ.source := by
      have hfc : ContinuousAt f ((φ.symm ∘ Ginv ∘ ψ) (f x)) := by
        rw [hg1]
        exact hf.continuousAt
      have hcomp : ContinuousAt (f ∘ (φ.symm ∘ Ginv ∘ ψ)) (f x) := hfc.comp hc
      apply hcomp.preimage_mem_nhds
      simp only [Function.comp_apply] at hg1 ⊢
      rw [hg1]
      exact ψ.open_source.mem_nhds hfx
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    exact ψ.injOn hy3 hy1 hy2

/-- Smoothness descends along a map with bijective differential: if `f` is `C^n` at `x`, for
some `n ≠ 0`, with bijective differential there, and `φ ∘ f` agrees near `x` with a map that is
`C^n` at `x`, then `φ` is `C^n` at `f x`. -/
theorem contMDiffAt_of_comp_eventuallyEq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ G H} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H P] {f : M → N} {f' : M → P} {φ : N → P} {x : M}
    (hn : n ≠ 0) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n f x)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x))
    (hf' : ContMDiffAt 𝓘(ℝ, E) J n f' x) (h : ∀ᶠ z in 𝓝 x, φ (f z) = f' z) :
    ContMDiffAt 𝓘(ℝ, F) J n φ (f x) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_contMDiffAt_rightInverse hn hf hbij
  have h1 : ContMDiffAt 𝓘(ℝ, F) J n (f' ∘ g) (f x) := hf'.comp_of_eq hg2 hg1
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
