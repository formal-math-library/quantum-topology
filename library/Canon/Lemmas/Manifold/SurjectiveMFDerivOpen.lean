import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Maps with surjective differential are open at interior points

For manifolds, with or without boundary, modelled on complete normed spaces:

* `Manifold.map_nhds_eq_of_surjective_mfderiv`: a map that is continuously differentiable at an
  interior point `x` with surjective differential there maps the neighbourhoods of `x` onto
  those of its value, which is an interior point by
  `MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv`;
* `Manifold.isInteriorPoint_totalSpace`: a point of the total space of a fibre bundle over a
  manifold is an interior point when its base point is.
-/

open scoped Manifold Topology ContDiff

namespace Manifold

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : Type*}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]

/-- A map between manifolds, with or without boundary, that is continuously differentiable at an
interior point `x` with surjective differential there maps the neighbourhoods of `x` onto the
neighbourhoods of `f x`. -/
theorem map_nhds_eq_of_surjective_mfderiv {f : M → N} {x : M} (hf : ContMDiffAt I J 1 f x)
    (hsurj : Function.Surjective (mfderiv I J f x)) (hx : I.IsInteriorPoint x) :
    Filter.map f (𝓝 x) = 𝓝 (f x) := by
  set g : E → F := writtenInExtChartAt I J x f with hg
  have hrange : Set.range I ∈ 𝓝 (extChartAt I x x) := range_mem_nhds_isInteriorPoint hx
  have hfx : J.IsInteriorPoint (f x) :=
    (hf.mdifferentiableAt one_ne_zero).isInteriorPoint_of_surjective_mfderiv hsurj hx
  have hgd : ContDiffAt ℝ 1 g (extChartAt I x x) := (contMDiffAt_iff.1 hf).2.contDiffAt hrange
  have hmf : mfderiv I J f x = fderiv ℝ g (extChartAt I x x) := by
    rw [(hf.mdifferentiableAt one_ne_zero).mfderiv, fderivWithin_of_mem_nhds hrange]
  have hstrict : HasStrictFDerivAt g (fderiv ℝ g (extChartAt I x x)) (extChartAt I x x) :=
    hgd.hasStrictFDerivAt one_ne_zero
  have hsurj' : (fderiv ℝ g (extChartAt I x x)).range = ⊤ := by
    rw [← hmf]
    exact LinearMap.range_eq_top.2 hsurj
  have hmap : Filter.map g (𝓝 (extChartAt I x x)) = 𝓝 (g (extChartAt I x x)) :=
    hstrict.map_nhds_eq_of_surj hsurj'
  have hgx : g (extChartAt I x x) = extChartAt J (f x) (f x) := by
    simp [hg, writtenInExtChartAt]
  have hev : f =ᶠ[𝓝 x] (extChartAt J (f x)).symm ∘ g ∘ extChartAt I x := by
    have h1 : (extChartAt I x).source ∈ 𝓝 x := extChartAt_source_mem_nhds x
    have h2 : f ⁻¹' (extChartAt J (f x)).source ∈ 𝓝 x :=
      hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
    filter_upwards [h1, h2] with y hy1 hy2
    change f y = (extChartAt J (f x)).symm
      (extChartAt J (f x) (f ((extChartAt I x).symm (extChartAt I x y))))
    rw [(extChartAt I x).left_inv hy1, (extChartAt J (f x)).left_inv hy2]
  rw [Filter.map_congr hev, ← Filter.map_map, ← Filter.map_map, map_extChartAt_nhds,
    nhdsWithin_eq_nhds.2 hrange, hmap, hgx]
  have h3 := map_extChartAt_symm_nhdsWithin_range (I := J) (f x)
  rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hfx)] at h3

end Open

section TotalSpace

open Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : B → Type*}
  [TopologicalSpace (TotalSpace F Z)] [∀ b, TopologicalSpace (Z b)] [FiberBundle F Z]

/-- A point of the total space of a fibre bundle over a manifold, with fibre a normed space, is
an interior point when its base point is. -/
theorem isInteriorPoint_totalSpace {z : TotalSpace F Z} (hz : I.IsInteriorPoint z.proj) :
    (I.prod 𝓘(ℝ, F)).IsInteriorPoint z := by
  rw [ModelWithCorners.IsInteriorPoint, ModelWithCorners.range_prod, interior_prod_eq,
    FiberBundle.extChartAt]
  refine ⟨?_, ?_⟩
  · have h : (trivializationAt F Z z.proj z).1 = z.proj :=
      (trivializationAt F Z z.proj).coe_fst' (FiberBundle.mem_baseSet_trivializationAt' z.proj)
    have hz' : extChartAt I z.proj z.proj ∈ interior (Set.range I) := hz
    simpa [h] using hz'
  · simp

end TotalSpace

end Manifold
