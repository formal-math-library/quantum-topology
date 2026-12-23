import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Changing the model of a manifold along an open embedding of models

A smooth open embedding of the model space `H` onto an open subset of another one `H'`, with
smooth inverse, turns a manifold modelled on `H` into one modelled on `H'` that is diffeomorphic
to it by the identity. In this way a manifold without boundary is a manifold with empty boundary.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}

/-- The type of points of a manifold read in the model `H'` through an open embedding of models. -/
@[nolint unusedArguments]
def Remodelled (M : Type*) (_e : OpenPartialHomeomorph H H') : Type _ := M

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : OpenPartialHomeomorph H H'}

namespace Remodelled

instance : TopologicalSpace (Remodelled M e) := ‹TopologicalSpace M›

/-- The identification of a manifold with its remodelled copy. -/
def homeomorph (M : Type*) [TopologicalSpace M] (e : OpenPartialHomeomorph H H') :
    M ≃ₜ Remodelled M e :=
  Homeomorph.refl M

instance [CompactSpace M] : CompactSpace (Remodelled M e) := ‹CompactSpace M›

instance [T2Space M] : T2Space (Remodelled M e) := ‹T2Space M›

/-- The charts composed with an everywhere defined embedding of models. -/
@[instance_reducible]
def chartedSpace (he : e.source = univ) : ChartedSpace H' (Remodelled M e) where
  atlas := (fun c : OpenPartialHomeomorph M H => ((homeomorph M e).symm.toOpenPartialHomeomorph ≫ₕ c) ≫ₕ e) '' atlas H M
  chartAt x :=
    ((homeomorph M e).symm.toOpenPartialHomeomorph ≫ₕ chartAt H ((homeomorph M e).symm x)) ≫ₕ e
  mem_chart_source x := by
    simp [he, mem_chart_source]
  chart_mem_atlas x := mem_image_of_mem (fun c : OpenPartialHomeomorph M H =>
    ((homeomorph M e).symm.toOpenPartialHomeomorph ≫ₕ c) ≫ₕ e)
    (chart_mem_atlas H ((homeomorph M e).symm x))

variable {n : ℕ∞ω} [IsManifold I n M] (he : e.source = univ) (hes : ContMDiff I I' n e)
  (hei : ContMDiffOn I' I n e.symm e.target)

include hes hei in
/-- The remodelled copy is a manifold. -/
theorem isManifold :
    letI := chartedSpace (M := M) he
    IsManifold I' n (Remodelled M e) := by
  let := chartedSpace (M := M) he
  refine isManifold_of_contDiffOn I' n (Remodelled M e) ?_
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  have hg : c.symm ≫ₕ c' ∈ contDiffGroupoid n I :=
    StructureGroupoid.compatible (contDiffGroupoid n I) hc hc'
  have key : ContMDiffOn I' I' n (e ∘ (c.symm ≫ₕ c') ∘ e.symm)
      (((c ≫ₕ e).symm ≫ₕ (c' ≫ₕ e)).source) := by
    refine hes.comp_contMDiffOn ?_
    refine (contMDiffOn_of_mem_contDiffGroupoid hg).comp
      (hei.mono fun p hp => ?_) fun p hp => ?_
    · simp only [mfld_simps] at hp
      exact hp.1.1
    · simp [he] at hp ⊢
      tauto
  refine ((contMDiffOn_iff.1 key).2 (I'.symm 0) (I'.symm 0)).congr_mono (fun p _ => ?_) ?_
  · simp [extChartAt, chartAt_self_eq]
  · intro p hp
    simp [he, extChartAt, chartAt_self_eq] at hp ⊢
    tauto

include hes hei in
/-- The identity is a diffeomorphism onto the remodelled copy. -/
theorem exists_diffeomorph :
    letI := chartedSpace (M := M) he
    ∃ φ : M ≃ₘ^n⟮I, I'⟯ Remodelled M e, ⇑φ = homeomorph M e := by
  let := chartedSpace (M := M) he
  have := isManifold (M := M) he hes hei
  have hto : ContMDiff I I' n (homeomorph M e) := fun x => by
    let d : OpenPartialHomeomorph (Remodelled M e) H' := chartAt H' (homeomorph M e x)
    have hd : d.source = (chartAt H x).source := by
      show (((homeomorph M e).symm.toOpenPartialHomeomorph ≫ₕ chartAt H x) ≫ₕ e).source = _
      simp [he]
      rfl
    have hpts : EqOn (homeomorph M e) (d.symm ∘ e ∘ chartAt H x) (chartAt H x).source := by
      intro y hy
      exact (d.left_inv (hd.symm.subset hy)).symm
    refine (((contMDiffOn_chart_symm (I := I') (n := n)).comp
      (hes.comp_contMDiffOn (contMDiffOn_chart (I := I) (x := x))) fun y hy => ?_).congr
        hpts).contMDiffAt ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
    exact d.map_source (hd.symm.subset hy)
  have hfrom : ContMDiff I' I n (homeomorph M e).symm := fun x => by
    let x₀ : M := (homeomorph M e).symm x
    let d : OpenPartialHomeomorph (Remodelled M e) H' := chartAt H' x
    have hd : d.source = (chartAt H x₀).source := by
      show (((homeomorph M e).symm.toOpenPartialHomeomorph ≫ₕ chartAt H x₀) ≫ₕ e).source = _
      simp [he]
      rfl
    have hpts : EqOn (homeomorph M e).symm ((chartAt H x₀).symm ∘ e.symm ∘ d) d.source := by
      intro y hy
      have hy' : y ∈ (chartAt H x₀).source := hd.subset hy
      show y = (chartAt H x₀).symm (e.symm (e (chartAt H x₀ y)))
      rw [e.left_inv (by simp [he])]
      exact ((chartAt H x₀).left_inv hy').symm
    refine (((contMDiffOn_chart_symm (I := I) (n := n)).comp (hei.comp
      (contMDiffOn_chart (I := I') (x := x)) fun y hy => ?_) fun y hy => ?_).congr
        hpts).contMDiffAt (d.open_source.mem_nhds (mem_chart_source H' x))
    · exact e.map_source (by simp [he])
    · show e.symm (d y) ∈ (chartAt H x₀).target
      rw [show d y = e (chartAt H x₀ (show M from y)) from rfl, e.left_inv (by simp [he])]
      exact (chartAt H x₀).map_source (hd.subset hy)
  exact ⟨⟨(homeomorph M e).toEquiv, hto, hfrom⟩, rfl⟩

end Remodelled

end Canon

end
