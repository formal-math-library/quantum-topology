/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold3.Retract
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Surfaces with a bicollar are properly embedded

Let `f : F → M` be a map from a surface to a 3-manifold, both possibly with boundary, and let
`C : F × [-1, 1] → M` be a bicollar of `f`: an embedding with `C (y, 0) = f y` that sends
`∂F × [-1, 1]` into `∂M`.  By invariance of domain an interior point of `F` is sent to an
interior point of `M`, so that `f ⁻¹' ∂M = ∂F`: the map is proper in the sense of surfaces in
3-manifolds.  The bicollar also restricts to a bicollar near every point.

## Main results

* `Brouwer.isInteriorPoint_of_continuousOn_injOn`: a continuous injective map from an open subset
  of a vector space to a manifold with corners of the same dimension takes its values in the
  interior.
* `ContinuousMap.isInteriorPoint_of_bicollar`, `ContinuousMap.preimage_boundary_of_bicollar`: a
  bicollared surface in a 3-manifold meets the boundary exactly in its own boundary.
* `ContinuousMap.exists_local_bicollar_of_bicollar`: a bicollar gives bicollars near every point.
* `FundamentalGroup.map_injective_of_pathConnectedSpace`: on a path-connected space, injectivity
  of the induced map of fundamental groups does not depend on the base point.
-/

open Set Topology Module
open scoped Manifold

namespace Brouwer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A map from an open subset `U` of a real vector space to a manifold with corners of the same
dimension that is continuous and injective on `U` sends the points of `U` to interior points. -/
theorem isInteriorPoint_of_continuousOn_injOn (J : ModelWithCorners ℝ E' H')
    (hdim : finrank ℝ E = finrank ℝ E') {U : Set E} (hU : IsOpen U) {g : E → M}
    (hg : ContinuousOn g U) (hinj : InjOn g U) {p : E} (hp : p ∈ U) :
    J.IsInteriorPoint (g p) := by
  set c := chartAt H' (g p) with hc
  set s : Set E := U ∩ g ⁻¹' c.source with hs
  have hso : IsOpen s := hg.isOpen_inter_preimage hU c.open_source
  have hφc : ContinuousOn (fun q => J (c (g q))) s :=
    J.continuous.comp_continuousOn
      (c.continuousOn.comp (hg.mono inter_subset_left) fun q hq => hq.2)
  have hφi : InjOn (fun q => J (c (g q))) s := fun q hq q' hq' h =>
    hinj hq.1 hq'.1 (c.injOn hq.2 hq'.2 (J.injective h))
  have hps : p ∈ s := ⟨hp, mem_chart_source H' (g p)⟩
  have hsub : (fun q => J (c (g q))) '' s ⊆ range J := by
    rintro _ ⟨q, -, rfl⟩
    exact mem_range_self _
  have hmem := interior_maximal hsub (isOpen_image_of_injOn_of_finrank_eq hdim hso hφc hφi)
    (mem_image_of_mem _ hps)
  rwa [ModelWithCorners.IsInteriorPoint, extChartAt_coe, Function.comp_apply]

end Brouwer

namespace ContinuousMap

variable {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A surface with a bicollar in a 3-manifold sends its interior points to interior points: a
map `C : F × [-1, 1] → M` that is an embedding carries a neighbourhood of `(y, 0)`, for an
interior point `y` of `F`, onto a set which is open by invariance of domain. -/
theorem isInteriorPoint_of_bicollar {C : C(F × Icc (-1 : ℝ) 1, M)} (hC : IsEmbedding C)
    {y : F} (hy : (𝓡∂ 2).IsInteriorPoint y) :
    (𝓡∂ 3).IsInteriorPoint (C (y, ⟨0, by norm_num, by norm_num⟩)) := by
  obtain ⟨e, hye⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 2) y).1 hy
  have h01 : (-1 : ℝ) ≤ 1 := by norm_num
  set g : EuclideanSpace ℝ (Fin 2) × ℝ → M := fun q => C (e.symm q.1, projIcc (-1) 1 h01 q.2)
    with hg
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_self]
  have hU : IsOpen (e.target ×ˢ Ioo (-1 : ℝ) 1) := e.open_target.prod isOpen_Ioo
  have hgc : ContinuousOn g (e.target ×ˢ Ioo (-1 : ℝ) 1) := by
    refine C.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact e.continuousOn_symm.comp continuousOn_fst fun q hq => hq.1
    · exact (continuous_projIcc.comp continuous_snd).continuousOn
  have hgi : InjOn g (e.target ×ˢ Ioo (-1 : ℝ) 1) := by
    intro q hq q' hq' h
    have h1 := hC.injective h
    have h2 : e.symm q.1 = e.symm q'.1 := congrArg Prod.fst h1
    have h3 : projIcc (-1) 1 h01 q.2 = projIcc (-1) 1 h01 q'.2 := congrArg Prod.snd h1
    have h4 : q.1 = q'.1 := e.symm.injOn hq.1 hq'.1 h2
    have h5 : q.2 = q'.2 := by
      have := congrArg Subtype.val h3
      rwa [projIcc_of_mem h01 (Ioo_subset_Icc_self hq.2),
        projIcc_of_mem h01 (Ioo_subset_Icc_self hq'.2)] at this
    exact Prod.ext h4 h5
  have hp : ((e y, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ e.target ×ˢ Ioo (-1 : ℝ) 1 :=
    ⟨e.map_source hye, by norm_num, by norm_num⟩
  have key := Brouwer.isInteriorPoint_of_continuousOn_injOn (𝓡∂ 3) hdim hU hgc hgi hp
  have hval : g (e y, 0) = C (y, ⟨0, by norm_num, by norm_num⟩) := by
    simp only [hg, e.left_inv hye]
    congr 2
    exact projIcc_of_mem h01 ⟨by norm_num, by norm_num⟩
  rwa [hval] at key

/-- **A bicollared surface is properly embedded**: if `C : F × [-1, 1] → M` is an embedding with
`C (y, 0) = f y` that sends `∂F × [-1, 1]` into `∂M`, then `f ⁻¹' ∂M = ∂F`. -/
theorem preimage_boundary_of_bicollar (f : C(F, M)) {C : C(F × Icc (-1 : ℝ) 1, M)}
    (hC : IsEmbedding C) (h0 : ∀ y, C (y, ⟨0, by norm_num, by norm_num⟩) = f y)
    (hb : ∀ y ∈ (𝓡∂ 2).boundary F, ∀ t, C (y, t) ∈ (𝓡∂ 3).boundary M) :
    f ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 2).boundary F := by
  ext y
  constructor
  · intro hy
    by_contra hyF
    have hint : (𝓡∂ 2).IsInteriorPoint y :=
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y).2 hyF
    have h1 := isInteriorPoint_of_bicollar hC hint
    rw [h0] at h1
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (f y)).1 h1 hy
  · intro hy
    have h1 := hb y hy ⟨0, by norm_num, by norm_num⟩
    rwa [h0] at h1

omit [ChartedSpace (EuclideanHalfSpace 2) F] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A bicollar of `f : F → M` restricts to a bicollar over every open subset of `F`. -/
theorem isEmbedding_bicollar_restrict {C : C(F × Icc (-1 : ℝ) 1, M)} (hC : IsEmbedding C)
    (U : Set F) : IsEmbedding fun q : U × Icc (-1 : ℝ) 1 => C ((q.1 : F), q.2) :=
  hC.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)

/-- A bicollar of `f : F → M` gives a bicollar near every point of `F`. -/
theorem exists_local_bicollar_of_bicollar (f : C(F, M)) {C : C(F × Icc (-1 : ℝ) 1, M)}
    (hC : IsEmbedding C) (h0 : ∀ y, C (y, ⟨0, by norm_num, by norm_num⟩) = f y)
    (hb : ∀ y ∈ (𝓡∂ 2).boundary F, ∀ t, C (y, t) ∈ (𝓡∂ 3).boundary M) (x : F) :
    ∃ U : Set F, IsOpen U ∧ x ∈ U ∧
      ∃ C' : C(U × Icc (-1 : ℝ) 1, M), IsEmbedding C' ∧
        (∀ y, C' (y, ⟨0, by norm_num, by norm_num⟩) = f y) ∧
        ∀ y : U, (y : F) ∈ (𝓡∂ 2).boundary F → ∀ t, C' (y, t) ∈ (𝓡∂ 3).boundary M :=
  ⟨univ, isOpen_univ, mem_univ x,
    ⟨fun q => C ((q.1 : F), q.2), by fun_prop⟩, isEmbedding_bicollar_restrict hC univ,
    fun y => h0 y, fun y hy t => hb y hy t⟩

end ContinuousMap

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- On a path-connected space, a map that is injective on the fundamental group at one base
point is injective on the fundamental group at every base point. -/
theorem map_injective_of_pathConnectedSpace [PathConnectedSpace X] (f : C(X, Y)) {x : X}
    (h : Function.Injective (map f x)) (y : X) : Function.Injective (map f y) :=
  map_injective_of_path f (PathConnectedSpace.somePath x y) h

end FundamentalGroup
