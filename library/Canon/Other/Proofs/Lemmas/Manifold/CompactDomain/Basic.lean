import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.LevelChart
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compact domains with boundary

A compact connected set in a non-compact connected surface lies in a compact connected domain
that is a surface with non-empty boundary: a component of the points above a regular value of a
compactly supported smooth function that is `1` on the set.

## Main results

* `exists_regularValue`: a compactly supported function has regular values between `0` and `1`.
* `exists_compactDomain`: compact connected sets lie in compact connected domains with boundary.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- A smooth function of a second countable surface has a value in `(0, 1)` at which it is
regular in every chart of a family covering the surface. -/
theorem exists_regularValue [SecondCountableTopology M] {f : M → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ x, f x = t → ∃ z, x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) z).source ∧
      fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) z).symm)
        (chartAt (EuclideanSpace ℝ (Fin 2)) z x) ≠ 0 := by
  let c := fun z : M => chartAt (EuclideanSpace ℝ (Fin 2)) z
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    fun z : M => (c z).open_source.mem_nhds (mem_chart_source _ z)
  have hnull : volume (⋃ z ∈ s, (f ∘ (c z).symm) ''
      {p ∈ (c z).target | fderiv ℝ (f ∘ (c z).symm) p = 0}) = 0 := by
    refine (measure_biUnion_null_iff hs).2 fun z _ =>
      volume_image_critical_eq_zero (c z).open_target ?_
    exact contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn contMDiffOn_chart_symm)
  obtain ⟨t, ht, htn⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, t ∉ ⋃ z ∈ s, (f ∘ (c z).symm) ''
      {p ∈ (c z).target | fderiv ℝ (f ∘ (c z).symm) p = 0} := by
    by_contra! h
    have := measure_mono_null h hnull
    simp at this
  refine ⟨t, ht, fun x hx => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov.ge (mem_univ x))
  refine ⟨z, hxz, fun h0 => htn (mem_iUnion₂.2 ⟨z, hz, c z x, ⟨(c z).map_source hxz, h0⟩, ?_⟩)⟩
  rw [Function.comp_apply, (c z).left_inv hxz, hx]

/-- The points above a regular value of a smooth function are the upper half in a smooth chart
round each of them. -/
theorem exists_halfChart_superlevel {f : M → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {t : ℝ}
    (hreg : ∀ x, f x = t → ∃ z, x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) z).source ∧
      fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) z).symm)
        (chartAt (EuclideanSpace ℝ (Fin 2)) z x) ≠ 0)
    {x : M} (hx : t ≤ f x) {O : Set M} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)), x ∈ e.source ∧ e.source ⊆ O ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∀ y ∈ e.source, t ≤ f y ↔ 0 ≤ e y 0 := by
  obtain ⟨z, φ, hxz, hxφ, hφ, hφ', hiff⟩ : ∃ (z : M) (φ : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) z).source ∧
      chartAt (EuclideanSpace ℝ (Fin 2)) z x ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧ ∀ q ∈ φ.source,
        t ≤ f ((chartAt (EuclideanSpace ℝ (Fin 2)) z).symm q) ↔ 0 ≤ φ q 0 := by
    rcases hx.eq_or_lt with hxt | hxt
    · obtain ⟨z, hxz, hd⟩ := hreg x hxt.symm
      set c := chartAt (EuclideanSpace ℝ (Fin 2)) z
      obtain ⟨φ, hp, -, hφ, hφ', hφ0⟩ := exists_coordinateChange_of_fderiv_ne_zero c.open_target
        (g := fun q => f (c.symm q) - t)
        ((contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn contMDiffOn_chart_symm)).sub
          contDiffOn_const)
        (c.map_source hxz) (by rw [fderiv_sub_const]; exact hd)
      exact ⟨z, φ, hxz, hp, hφ, hφ', fun q hq => by rw [hφ0 q hq, sub_nonneg]⟩
    · set c := chartAt (EuclideanSpace ℝ (Fin 2)) x
      have hxc : x ∈ c.source := mem_chart_source _ x
      let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 - c x
      let U : Set (EuclideanSpace ℝ (Fin 2)) :=
        (c.target ∩ c.symm ⁻¹' {y | t < f y}) ∩ {q | 0 < (q + v) 0}
      have hU : IsOpen U :=
        (c.isOpen_inter_preimage_symm (isOpen_lt continuous_const hf.continuous)).inter
          (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp (continuous_add_const v)))
      refine ⟨x, (Homeomorph.addRight v).toOpenPartialHomeomorph.restrOpen U hU, hxc,
        ⟨trivial, ⟨c.map_source hxc, show t < f (c.symm (c x)) by rwa [c.left_inv hxc]⟩,
          show 0 < (c x + v) 0 by simp [v]⟩,
        (contDiff_id.add contDiff_const).contDiffOn,
        (contDiff_id.add contDiff_const).contDiffOn, fun q hq => ?_⟩
      exact iff_of_true (le_of_lt (show t < f (c.symm q) from hq.2.1.2))
        (le_of_lt (show 0 < (q + v) 0 from hq.2.2))
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) z
  refine ⟨(c ≫ₕ φ).restrOpen O hO, ⟨⟨hxz, hxφ⟩, hxO⟩, fun y hy => hy.2, ?_, ?_, fun y hy => ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.2 hφ).comp (contMDiffOn_chart.mono fun y hy => hy.1.1)
      fun y hy => hy.1.2
  · exact contMDiffOn_chart_symm.comp
      ((contMDiffOn_iff_contDiffOn.2 hφ').mono fun q hq => hq.1.1) fun q hq => hq.1.2
  · have := hiff (c y) hy.1.2
    rwa [c.left_inv hy.1.1] at this

/-- A compact connected set in a non-compact connected surface lies in a compact connected domain
that is a surface with non-empty boundary. -/
theorem exists_compactDomain [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M]
    [NoncompactSpace M] {C : Set M} (hC : IsCompact C) (hC' : IsConnected C) :
    ∃ L : Set M, IsCompact L ∧ IsConnected L ∧ C ⊆ L ∧
      ∃ _ : ChartedSpace (EuclideanHalfSpace 2) L, IsManifold (𝓡∂ 2) ∞ L ∧
        ∃ y : L, ¬ (𝓡∂ 2).IsInteriorPoint y := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) M
  obtain ⟨K, hK, hCK⟩ := exists_compact_superset hC
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡 2) hC.isClosed hCK
  obtain ⟨t, ht, hreg⟩ := exists_regularValue f.contMDiff
  set L₀ : Set M := {x | t ≤ f x}
  have hL₀ : IsCompact L₀ := hK.of_isClosed_subset
    (isClosed_le continuous_const f.contMDiff.continuous)
    fun x hx => by_contra fun hxK => (ht.1.trans_le hx).ne' (hf0 x hxK)
  have hCL : C ⊆ L₀ := fun x hx => by
    rw [mem_ofPred_eq, (hf1.self_of_nhdsSet x hx)]
    exact ht.2.le
  obtain ⟨c₀, hc₀⟩ := hC'.nonempty
  set L := connectedComponentIn L₀ c₀
  have hLsub : L ⊆ L₀ := connectedComponentIn_subset L₀ c₀
  have hCl : C ⊆ L := hC'.isPreconnected.subset_connectedComponentIn hc₀ hCL
  have hrest : IsClosed (L₀ \ L) := by
    obtain ⟨cs, hM₀, -, -, -⟩ := exists_isManifold_of_halfCharts (L := L₀) fun x hx =>
      (exists_halfChart_superlevel f.contMDiff hreg hx isOpen_univ trivial).imp
        fun e h => ⟨h.1, h.2.2⟩
    have : LocallyPathConnectedSpace L₀ := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
    have : CompactSpace L₀ := isCompact_iff_compactSpace.1 hL₀
    have h : L₀ \ L = Subtype.val '' (connectedComponent (⟨c₀, hCL hc₀⟩ : L₀))ᶜ := by
      rw [Set.compl_eq_univ_sdiff, image_sdiff Subtype.val_injective, image_univ, Subtype.range_coe]
      exact congrArg (L₀ \ ·) (connectedComponentIn_eq_image (hCL hc₀))
    rw [h]
    exact (isOpen_connectedComponent.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have hLc : IsCompact L := by
    have : CompactSpace L₀ := isCompact_iff_compactSpace.1 hL₀
    rw [show L = _ from connectedComponentIn_eq_image (hCL hc₀)]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hL' : IsConnected L := ⟨⟨c₀, hCl hc₀⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨cs, hM, -, hint, -⟩ := exists_isManifold_of_halfCharts (L := L) fun x hx => by
    obtain ⟨e, hxe, hsub, h1, h2, hiff⟩ := exists_halfChart_superlevel f.contMDiff hreg
      (hLsub hx) hrest.isOpen_compl fun h => h.2 hx
    refine ⟨e, hxe, h1, h2, fun y hy => ⟨fun h => (hiff y hy).1 (hLsub h), fun h => ?_⟩⟩
    exact by_contra fun hyL => hsub hy ⟨(hiff y hy).2 h, hyL⟩
  refine ⟨L, hLc, hL', hCl, cs, hM, ?_⟩
  by_contra! hall
  have hopen : IsOpen L := subset_interior_iff_isOpen.1 fun y hy => (hint ⟨y, hy⟩).1 (hall ⟨y, hy⟩)
  exact noncompact_univ M (IsClopen.eq_univ ⟨hLc.isClosed, hopen⟩ hL'.nonempty ▸ hLc)

end Canon
