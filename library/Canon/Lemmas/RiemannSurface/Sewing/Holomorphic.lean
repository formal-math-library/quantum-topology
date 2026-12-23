import Canon.Geometry.Manifold.RiemannSurface.ConformalSewing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The two pieces of a conformal sewing keep their complex structure

The partial homeomorphisms `toLeft` and `toRight` from a conformal sewing of two Riemann
surfaces `X` and `Y` to `X` and to `Y` are holomorphic, and so are their inverses: the charts of
the sewn surface are the charts of `X` and of `Y` read through these two maps.

* `OpenPartialHomeomorph.contMDiffOn_of_trans_chartAt_mem`,
  `OpenPartialHomeomorph.contMDiffOn_symm_of_trans_chartAt_mem`: a partial homeomorphism `f`
  between manifolds for which every chart of the target, read through `f`, is a chart of the
  maximal atlas of the source, is `C^n` on its source with `C^n` inverse on its target.
* `BoundaryCoordinates.ConformalSewing.contMDiffOn_toLeft`, `contMDiffOn_toLeft_symm`,
  `contMDiffOn_toRight`, `contMDiffOn_toRight_symm`: the four statements for a conformal sewing.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H M'] [IsManifold I n M']

/-- A partial homeomorphism `f` from `M` to a manifold `M'` such that every chart of `M'`, read
through `f`, belongs to the maximal atlas of `M`, is `C^n` on its source. -/
theorem contMDiffOn_of_trans_chartAt_mem {f : OpenPartialHomeomorph M M'}
    (hf : ∀ y : M', f ≫ₕ chartAt H y ∈ IsManifold.maximalAtlas I n M) :
    ContMDiffOn I I n f f.source := by
  intro z hz
  have hzs : z ∈ (f ≫ₕ chartAt H (f z)).source := by
    rw [trans_source]
    exact ⟨hz, mem_chart_source H (f z)⟩
  have h1 : ContMDiffOn I I n ((chartAt H (f z)).symm ∘ (f ≫ₕ chartAt H (f z)))
      (f ≫ₕ chartAt H (f z)).source :=
    (contMDiffOn_chart_symm (x := f z)).comp (contMDiffOn_of_mem_maximalAtlas (hf (f z)))
      fun z' hz' => by
        have h := (f ≫ₕ chartAt H (f z)).map_source hz'
        rw [trans_target] at h
        exact h.1
  have h2 : ContMDiffOn I I n f (f ≫ₕ chartAt H (f z)).source :=
    h1.congr fun z' hz' => by
      rw [trans_source] at hz'
      exact ((chartAt H (f z)).left_inv hz'.2).symm
  exact (h2.contMDiffAt ((f ≫ₕ chartAt H (f z)).open_source.mem_nhds hzs)).contMDiffWithinAt

/-- A partial homeomorphism `f` from `M` to a manifold `M'` such that every chart of `M'`, read
through `f`, belongs to the maximal atlas of `M`, has a `C^n` inverse on its target. -/
theorem contMDiffOn_symm_of_trans_chartAt_mem {f : OpenPartialHomeomorph M M'}
    (hf : ∀ y : M', f ≫ₕ chartAt H y ∈ IsManifold.maximalAtlas I n M) :
    ContMDiffOn I I n f.symm f.target := by
  intro y hy
  have h1 : ContMDiffOn I I n ((f ≫ₕ chartAt H y).symm ∘ chartAt H y)
      ((chartAt H y).source ∩ f.target) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (hf y)).comp
      ((contMDiffOn_chart (x := y)).mono inter_subset_left) fun y' hy' => by
        rw [trans_target]
        exact ⟨(chartAt H y).map_source hy'.1, by
          rw [mem_preimage, (chartAt H y).left_inv hy'.1]
          exact hy'.2⟩
  have h2 : ContMDiffOn I I n f.symm ((chartAt H y).source ∩ f.target) :=
    h1.congr fun y' hy' => by
      rw [Function.comp_apply, trans_symm_eq_symm_trans_symm, coe_trans, Function.comp_apply,
        (chartAt H y).left_inv hy'.1]
  exact (h2.contMDiffAt (((chartAt H y).open_source.inter f.open_target).mem_nhds
    ⟨mem_chart_source H y, hy⟩)).contMDiffWithinAt

end OpenPartialHomeomorph

namespace BoundaryCoordinates.ConformalSewing

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {n m : ℕ} {c : BoundaryCoordinates X n} {i : Fin n}
  {d : BoundaryCoordinates Y m} {j : Fin m}

/-- The charts of `X`, read through `toLeft`, are charts of the sewn surface. -/
theorem toLeft_trans_chartAt_mem_maximalAtlas [RiemannSurface X] [RiemannSurface Y] (x : X) :
    (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X) ≫ₕ chartAt ℂ x ∈
      IsManifold.maximalAtlas 𝓘(ℂ) ω (ConformalSewing c i d j) :=
  haveI := isManifold c i d j
  IsManifold.subset_maximalAtlas (Or.inl ⟨chartAt ℂ x, chart_mem_atlas ℂ x, rfl⟩)

/-- The charts of `Y`, read through `toRight`, are charts of the sewn surface. -/
theorem toRight_trans_chartAt_mem_maximalAtlas [RiemannSurface X] [RiemannSurface Y] (y : Y) :
    (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y) ≫ₕ chartAt ℂ y ∈
      IsManifold.maximalAtlas 𝓘(ℂ) ω (ConformalSewing c i d j) :=
  haveI := isManifold c i d j
  IsManifold.subset_maximalAtlas (Or.inr ⟨chartAt ℂ y, chart_mem_atlas ℂ y, rfl⟩)

/-- The sewn surface around the piece of `X` maps holomorphically to `X`. -/
theorem contMDiffOn_toLeft [RiemannSurface X] [RiemannSurface Y] :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X)
      (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source :=
  OpenPartialHomeomorph.contMDiffOn_of_trans_chartAt_mem toLeft_trans_chartAt_mem_maximalAtlas

/-- The inverse of `toLeft` is holomorphic. -/
theorem contMDiffOn_toLeft_symm [RiemannSurface X] [RiemannSurface Y] :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).symm
      (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).target :=
  OpenPartialHomeomorph.contMDiffOn_symm_of_trans_chartAt_mem
    toLeft_trans_chartAt_mem_maximalAtlas

/-- The sewn surface around the piece of `Y` maps holomorphically to `Y`. -/
theorem contMDiffOn_toRight [RiemannSurface X] [RiemannSurface Y] :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y)
      (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).source :=
  OpenPartialHomeomorph.contMDiffOn_of_trans_chartAt_mem toRight_trans_chartAt_mem_maximalAtlas

/-- The inverse of `toRight` is holomorphic. -/
theorem contMDiffOn_toRight_symm [RiemannSurface X] [RiemannSurface Y] :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).symm
      (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).target :=
  OpenPartialHomeomorph.contMDiffOn_symm_of_trans_chartAt_mem
    toRight_trans_chartAt_mem_maximalAtlas

end BoundaryCoordinates.ConformalSewing
