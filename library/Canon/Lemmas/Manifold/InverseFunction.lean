/-
The inverse function theorem for maps between manifolds without boundary, in the form: a map with
bijective differential is open.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Maps with bijective differential are open

For manifolds modelled on complete normed spaces, without boundary:

* `Manifold.map_nhds_eq_of_bijective_mfderiv`: a map that is continuously differentiable at `x`
  with bijective differential there maps the neighbourhoods of `x` onto those of its value;
* `Manifold.isOpenMap_of_bijective_mfderiv`: a continuously differentiable map whose differential
  is bijective everywhere is an open map.
-/

open scoped Manifold Topology ContDiff

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

/-- The inverse function theorem, in a weak form: a map between manifolds without boundary that
is continuously differentiable at `x` with bijective differential there maps the neighbourhoods
of `x` onto the neighbourhoods of `f x`. -/
theorem map_nhds_eq_of_bijective_mfderiv {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f x)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    Filter.map f (𝓝 x) = 𝓝 (f x) := by
  set φ := chartAt E x with hφ
  set ψ := chartAt F (f x) with hψ
  set g : E → F := ψ ∘ f ∘ φ.symm with hg
  have hx : x ∈ φ.source := mem_chart_source E x
  have hfx : f x ∈ ψ.source := mem_chart_source F (f x)
  have hgd : ContDiffAt ℝ 1 g (φ x) := by
    have h := (contMDiffAt_iff.1 hf).2
    simpa [writtenInExtChartAt, hg, hφ, hψ, contDiffWithinAt_univ] using h
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x = fderiv ℝ g (φ x) := by
    rw [(hf.mdifferentiableAt one_ne_zero).mfderiv]
    simp [writtenInExtChartAt, hg, hφ, hψ]
    rfl
  have hstrict : HasStrictFDerivAt g (fderiv ℝ g (φ x)) (φ x) :=
    hgd.hasStrictFDerivAt one_ne_zero
  have hbij' : Function.Bijective (fderiv ℝ g (φ x)) := by
    rw [← hmf]; exact hbij
  obtain ⟨e, he⟩ : ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = fderiv ℝ g (φ x) :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij'.1)
      (LinearMap.range_eq_top.2 hbij'.2), by ext v; rfl⟩
  rw [← he] at hstrict
  have hmap : Filter.map g (𝓝 (φ x)) = 𝓝 (g (φ x)) := hstrict.map_nhds_eq_of_equiv
  have hgφ : g (φ x) = ψ (f x) := by simp [hg, φ.left_inv hx]
  have hev : f =ᶠ[𝓝 x] ψ.symm ∘ g ∘ φ := by
    have h1 : φ.source ∈ 𝓝 x := φ.open_source.mem_nhds hx
    have h2 : f ⁻¹' ψ.source ∈ 𝓝 x :=
      hf.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hfx)
    filter_upwards [h1, h2] with y hy1 hy2
    simp [hg, φ.left_inv hy1, ψ.left_inv hy2]
  rw [Filter.map_congr hev, ← Filter.map_map, ← Filter.map_map, φ.map_nhds_eq hx, hmap, hgφ]
  have := ψ.symm.map_nhds_eq (x := ψ (f x)) (ψ.map_source hfx)
  rw [this, ψ.left_inv hfx]

/-- A continuously differentiable map between manifolds without boundary whose differential is
bijective at every point is an open map. -/
theorem isOpenMap_of_bijective_mfderiv {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f)
    (hbij : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) : IsOpenMap f :=
  isOpenMap_iff_nhds_le.2 fun x => (map_nhds_eq_of_bijective_mfderiv (hf x) (hbij x)).ge

end Manifold
