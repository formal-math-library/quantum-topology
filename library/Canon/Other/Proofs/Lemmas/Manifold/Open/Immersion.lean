import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Maps of a vector space with bijective differential are open

A continuously differentiable map from a finite-dimensional vector space to a manifold, possibly
with boundary, whose differential is everywhere bijective is an open map.
-/

open Filter Function Set
open scoped Manifold Topology

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem isOpenMap_of_bijective_mfderiv {g : V → M} (hg : ContMDiff 𝓘(ℝ, V) I 1 g)
    (hbij : ∀ p, Bijective (mfderiv 𝓘(ℝ, V) I g p)) : IsOpenMap g := by
  refine IsOpenMap.of_nhds_le fun p => ?_
  set e := extChartAt I (g p) with he
  have hh : ContDiffAt ℝ 1 (e ∘ g) p :=
    ((contMDiffAt_extChartAt (x := g p)).comp p (hg p)).contDiffAt
  have hd : mfderiv 𝓘(ℝ, V) I g p = fderiv ℝ (e ∘ g) p := by
    have hm : MDifferentiableAt 𝓘(ℝ, V) I g p := (hg p).mdifferentiableAt one_ne_zero
    rw [hm.mfderiv]
    simp [writtenInExtChartAt, he]
    rfl
  let L : V ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ g) p).toLinearMap
      (by have h := hbij p; rw [hd] at h; exact h)).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt (e ∘ g) (L : V →L[ℝ] E) p :=
    hh.hasStrictFDerivAt' (hh.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hev : e.symm ∘ (e ∘ g) =ᶠ[𝓝 p] g := by
    filter_upwards [(hg p).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) (g p))]
      with y hy
    exact e.left_inv hy
  calc 𝓝 (g p) = map e.symm (𝓝[range I] (e (g p))) :=
        (map_extChartAt_symm_nhdsWithin_range (g p)).symm
    _ ≤ map e.symm (𝓝 (e (g p))) := map_mono nhdsWithin_le_nhds
    _ = map e.symm (map (e ∘ g) (𝓝 p)) := by rw [hs.map_nhds_eq_of_equiv]; rfl
    _ = map g (𝓝 p) := by rw [map_map]; exact map_congr hev

end Canon
