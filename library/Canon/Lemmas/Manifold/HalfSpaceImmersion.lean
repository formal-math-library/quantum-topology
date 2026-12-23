/-
The immersion criterion for manifolds with boundary.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Immersions of manifolds with boundary into manifolds without boundary

Mathlib's `Manifold.IsImmersionAt` asks for charts in which the map is a linear inclusion.  For a
source modelled on a Euclidean half-space and a target without boundary this follows from
injectivity of the differential: in a chart at a boundary point the map is smooth up to the
boundary hyperplane, by Seeley's theorem it extends smoothly across it, and the extension is
straightened by the inverse function theorem.

## Main results

* `Manifold.HalfSpace.isImmersion_of_injective_mfderiv`: a smooth map with injective differentials
  is an immersion.
* `Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv`: if it is also injective and the
  source is compact, it is a smooth embedding.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- **Immersion criterion at a point**, boundary points included. -/
theorem isImmersionAtOfComplement_of_injective_mfderiv (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : n + Module.finrank ℝ F = Module.finrank ℝ E) {f : M → N}
    (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, E) ∞ f) {x : M}
    (hinj : Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, E) f x)) :
    IsImmersionAtOfComplement F (𝓡∂ n) 𝓘(ℝ, E) ∞ f x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set e₀ := extChartAt (𝓡∂ n) x with he₀
  set φ₀ := chartAt (EuclideanHalfSpace n) x with hφ₀
  set ψ := chartAt E (f x) with hψ
  set a := e₀ x with ha
  set g₀ := writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ, E) x f with hg₀
  -- the map in charts, smooth up to the boundary hyperplane
  set D := e₀.target ∩ e₀.symm ⁻¹' (f ⁻¹' ψ.source) with hD
  have hg : ContDiffOn ℝ ∞ g₀ D := by
    have h := (contMDiffOn_iff.1 (hf.contMDiffOn (s := univ))).2 x (f x)
    refine (h.congr fun y hy => rfl).mono fun y hy => ⟨hy.1, ?_⟩
    refine ⟨mem_univ _, ?_⟩
    show f (e₀.symm y) ∈ (extChartAt 𝓘(ℝ, E) (f x)).source
    rw [extChartAt_source]
    exact hy.2
  have hrange : range (𝓡∂ n) = {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace n
  have hDn : D ∈ 𝓝[range (𝓡∂ n)] a := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    have h1 : f ⁻¹' ψ.source ∈ 𝓝[univ] x := by
      rw [nhdsWithin_univ]
      exact hf.continuous.continuousAt.preimage_mem_nhds
        (ψ.open_source.mem_nhds (mem_chart_source E (f x)))
    have h2 := extChartAt_preimage_mem_nhdsWithin (I := 𝓡∂ n) h1
    rwa [preimage_univ, univ_inter] at h2
  obtain ⟨U, hU, haU, hUD⟩ := mem_nhdsWithin.1 hDn
  rw [hrange] at hUD
  obtain ⟨g, O, hO, haO, hgc, hgeq⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (f := g₀) (x := a)
    (hg.mono hUD) (hU.mem_nhds haU)
  have har : a ∈ range (𝓡∂ n) := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hwd : fderivWithin ℝ g₀ (range (𝓡∂ n)) a = fderiv ℝ g a := by
    rw [← ((hgc.contDiffAt (hO.mem_nhds haO)).differentiableAt (by simp)).fderivWithin
      ((𝓡∂ n).uniqueDiffOn a har)]
    refine Filter.EventuallyEq.fderivWithin_eq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds haO), self_mem_nhdsWithin] with y hy hyr
      rw [hrange] at hyr
      exact (hgeq y hy hyr).symm
    · exact (hgeq a haO (by rwa [hrange] at har)).symm
  have hginj : Injective (fderiv ℝ g a) := by
    rw [← hwd]
    have h := hinj
    rw [(hf.mdifferentiableAt (by simp)).mfderiv] at h
    exact h
  obtain ⟨q, hq, L, Θ, V, hV, haV, hVO, hΘ, hΘs, hVeq⟩ :=
    exists_straightening (n := ∞) (by simp) hO haO hgc hginj
  -- the charts of the normal form
  let s : Set M := e₀.source ∩ e₀ ⁻¹' (U ∩ V)
  have hs : IsOpen s := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) (hU.inter hV)
  let φ := φ₀.restr s
  let ψ' := ψ.trans Θ
  have hxφ : x ∈ φ.source := by
    simp only [φ, OpenPartialHomeomorph.restr_source, hs.interior_eq]
    exact ⟨mem_chart_source _ x, mem_extChartAt_source x, haU, haV⟩
  have hga : g a = ψ (f x) := by
    rw [hgeq a haO (by rwa [hrange] at har)]
    show ψ (f (e₀.symm (e₀ x))) = ψ (f x)
    rw [e₀.left_inv (mem_extChartAt_source x)]
  have hfx : f x ∈ ψ'.source := ⟨mem_chart_source E (f x), by
    show ψ (f x) ∈ Θ.source
    rw [← hga]
    exact (hVeq a haV).1⟩
  have hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [OpenPartialHomeomorph.trans_source]
      exact (contMDiffOn_iff_contDiffOn.2 hΘ).comp
        ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := f x)).mono inter_subset_left) fun y hy => hy.2
    · rw [OpenPartialHomeomorph.trans_target]
      exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := f x)).comp
        ((contMDiffOn_iff_contDiffOn.2 hΘs).mono inter_subset_left) fun y hy => hy.2
  have key : IsImmersionAtOfComplement q (𝓡∂ n) 𝓘(ℝ, E) ∞ f x := by
    refine IsImmersionAtOfComplement.mk_of_continuousAt hf.continuous.continuousAt L φ ψ' hxφ hfx
      (restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ n)) (IsManifold.chart_mem_maximalAtlas x) hs)
      hψ' ?_
    intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have hu0 : 0 ≤ u 0 := by
      have := hu.2
      rwa [hrange] at this
    have hut : (𝓡∂ n).symm u ∈ φ₀.target := by
      have := hu.1
      simp only [φ, OpenPartialHomeomorph.restr_target] at this
      exact this.1
    have huV : u ∈ U ∩ V := by
      have h := φ.map_target hu.1
      simp only [φ, OpenPartialHomeomorph.restr_source, hs.interior_eq] at h
      have h' : e₀ (φ₀.symm ((𝓡∂ n).symm u)) ∈ U ∩ V := h.2.2
      rwa [he₀, extChartAt_coe, Function.comp_apply, ← hφ₀, φ₀.right_inv hut,
        (𝓡∂ n).right_inv hu.2] at h'
    show Θ (ψ (f (φ₀.symm ((𝓡∂ n).symm u)))) = L (u, 0)
    rw [show ψ (f (φ₀.symm ((𝓡∂ n).symm u))) = g u from (hgeq u (hVO huV.2) hu0).symm]
    exact (hVeq u huV.2).2
  refine key.trans_F (ContinuousLinearEquiv.ofFinrankEq ?_)
  have h1 := Submodule.finrank_add_eq_of_isCompl hq
  rw [LinearMap.finrank_range_of_inj hginj, finrank_euclideanSpace_fin] at h1
  omega

/-- **Immersion criterion.** A smooth map into a manifold without boundary, with injective
differentials, is an immersion. -/
theorem isImmersion_of_injective_mfderiv (hn : n ≤ Module.finrank ℝ E) {f : M → N}
    (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, E) ∞ f)
    (hinj : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, E) f x)) :
    IsImmersion (𝓡∂ n) 𝓘(ℝ, E) ∞ f := by
  suffices h : IsImmersionOfComplement (Fin (Module.finrank ℝ E - n) → ℝ)
      (𝓡∂ n) 𝓘(ℝ, E) ∞ f from h.isImmersion
  exact fun x => isImmersionAtOfComplement_of_injective_mfderiv _ (by simp; omega) hf (hinj x)

/-- **Embedding criterion.** An injective smooth map with injective differentials from a compact
manifold with boundary into a Hausdorff manifold without boundary is a smooth embedding. -/
theorem isSmoothEmbedding_of_injective_mfderiv [CompactSpace M] [T2Space N]
    (hn : n ≤ Module.finrank ℝ E) {f : M → N} (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, E) ∞ f)
    (hf' : Injective f) (hinj : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, E) f x)) :
    IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, E) ∞ f :=
  ⟨isImmersion_of_injective_mfderiv hn hf hinj,
    (hf.continuous.isClosedEmbedding hf').isEmbedding⟩

end Manifold.HalfSpace
