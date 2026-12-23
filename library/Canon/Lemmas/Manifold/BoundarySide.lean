/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The side of an embedded manifold with boundary

Let `W` be a manifold with boundary embedded in a manifold `M` of the same dimension.  Near the
image of a boundary point of `W` its image is the side `f ≤ 0` of a smooth function `f` on `M`, and
the differential of `f` on the tangent vectors of `W` is minus their first coordinate.

## Main results

* `Manifold.exists_boundarySide`
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Manifold

/-- A function does not increase from a local maximum in the directions that stay, in the chart, in
the model domain. -/
theorem mfderiv_nonpos_of_isLocalMax {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {f : X → ℝ} {x : X} (hf : MDifferentiableAt I 𝓘(ℝ) f x) (h : IsLocalMax f x) {u : E}
    (hu : segment ℝ (extChartAt I x x) (extChartAt I x x + u) ⊆ range I) :
    @id ℝ (mfderiv I 𝓘(ℝ) f x u) ≤ 0 := by
  have hm : IsLocalMaxOn (writtenInExtChartAt I 𝓘(ℝ) x f) (range I) (extChartAt I x x) := by
    have h' := (continuousAt_extChartAt_symm (I := I) x).tendsto
    rw [extChartAt_to_inv] at h'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h'.eventually h)] with a ha
    simpa [writtenInExtChartAt, chartAt_self_eq] using ha
  rw [hf.mfderiv]
  exact hm.fderivWithin_nonpos (mem_posTangentConeAt_of_segment_subset hu)

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]

/-- A function that is negative or zero on the image of a manifold with boundary does not increase
from a zero on its boundary in the directions that point into the manifold. -/
theorem mfderiv_mfderiv_nonpos {ι : W → M} {f : M → ℝ} {p : W}
    (hι : MDifferentiableAt (𝓡∂ m) (𝓡 m) ι p) (hf : MDifferentiableAt (𝓡 m) 𝓘(ℝ) f (ι p))
    (h0 : f (ι p) = 0) (h : ∀ᶠ y in 𝓝 (ι p), y ∈ range ι ↔ f y ≤ 0)
    (hp : (𝓡∂ m).IsBoundaryPoint p) {u : EuclideanSpace ℝ (Fin m)} (hu : 0 ≤ u 0) :
    @id ℝ (mfderiv (𝓡 m) 𝓘(ℝ) f (ι p) (mfderiv (𝓡∂ m) (𝓡 m) ι p u)) ≤ 0 := by
  have hm : IsLocalMax (f ∘ ι) p := by
    filter_upwards [hι.continuousAt.eventually h] with q hq
    exact (hq.1 (mem_range_self q)).trans_eq h0.symm
  have hseg : segment ℝ (extChartAt (𝓡∂ m) p p) (extChartAt (𝓡∂ m) p p + u) ⊆ range (𝓡∂ m) := by
    refine (𝓡∂ m).convex_range.segment_subset (mem_range_self _) ?_
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
      at hp
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hu.trans_eq ((zero_add _).symm.trans (congrArg (· + u 0) hp))
  have := mfderiv_nonpos_of_isLocalMax (hf.comp p hι) hm hseg
  rwa [mfderiv_comp p hf hι] at this

variable [IsManifold (𝓡∂ m) ∞ W] [IsManifold (𝓡 m) ∞ M]

/-- **The side of an embedded manifold with boundary.** Near the image of a boundary point `p` the
image of `W` is the side `f ≤ 0` of a smooth function `f` on `M`, whose differential takes a tangent
vector of `W` at `p` to minus its first coordinate. -/
theorem exists_boundarySide {ι : W → M} (hι : ContMDiff (𝓡∂ m) (𝓡 m) ∞ ι) (he : IsEmbedding ι)
    {p : W} (hp : (𝓡∂ m).IsBoundaryPoint p) (hd : Function.Injective (mfderiv (𝓡∂ m) (𝓡 m) ι p)) :
    ∃ f : M → ℝ, ContMDiffAt (𝓡 m) 𝓘(ℝ) ∞ f (ι p) ∧ f (ι p) = 0 ∧
      (∀ᶠ y in 𝓝 (ι p), y ∈ range ι ↔ f y ≤ 0) ∧
      ∀ w : EuclideanSpace ℝ (Fin m),
        @id ℝ (mfderiv (𝓡 m) 𝓘(ℝ) f (ι p) (mfderiv (𝓡∂ m) (𝓡 m) ι p w)) = -w 0 := by
  set φ := extChartAt (𝓡∂ m) p
  set ψ := extChartAt (𝓡 m) (ι p)
  let ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin m)
  have hrange : range (𝓡∂ m) = {y : EuclideanSpace ℝ (Fin m) | 0 ≤ ℓ y} :=
    range_modelWithCornersEuclideanHalfSpace m
  have hN : φ.target ∩ φ.symm ⁻¹' (ι ⁻¹' ψ.source) ∈ 𝓝[range (𝓡∂ m)] (φ p) := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin p) (mem_nhdsWithin_of_mem_nhds ?_)
    refine (continuousAt_extChartAt_symm (I := 𝓡∂ m) p).preimage_mem_nhds
      (he.continuous.continuousAt.preimage_mem_nhds ?_)
    rw [extChartAt_to_inv]
    exact extChartAt_source_mem_nhds _
  obtain ⟨U, hU, hpU, hUt⟩ := mem_nhdsWithin.1 hN
  rw [hrange] at hUt
  have hg : ContDiffOn ℝ ∞ (ψ ∘ ι ∘ φ.symm) (U ∩ {y | 0 ≤ ℓ y}) := by
    have h₁ : ContMDiffOn (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ ψ ψ.source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact ((h₁.comp ((hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).mono
      inter_subset_left) inter_subset_right).contDiffOn).mono hUt
  obtain ⟨g, O, hO, hpO, hgc, hgeq⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    ℓ (e := EuclideanSpace.single 0 1) (by simp [ℓ]) hg (hU.mem_nhds hpU)
  have hga : ContDiffAt ℝ ∞ g (φ p) := hgc.contDiffAt (hO.mem_nhds hpO)
  have hφp : φ p ∈ range (𝓡∂ m) := mem_range_self _
  have hgφ : g =ᶠ[𝓝[range (𝓡∂ m)] (φ p)] ψ ∘ ι ∘ φ.symm := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO)] with b hb hb'
    exact hgeq b hb' (hrange.subset hb)
  have hg' : fderiv ℝ g (φ p) = mfderiv (𝓡∂ m) (𝓡 m) ι p := by
    rw [(hι.mdifferentiableAt (by simp)).mfderiv,
      ← (hga.differentiableAt (by simp)).fderivWithin ((𝓡∂ m).uniqueDiffOn _ hφp)]
    exact hgφ.fderivWithin_eq_of_mem hφp
  -- the inverse
  let A : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g (φ p)).toLinearMap
      (by rw [hg']; exact hd)).toContinuousLinearEquiv
  have hA : HasFDerivAt g (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (φ p) :=
    (hga.differentiableAt (by simp)).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  let K := hga.toOpenPartialHomeomorph g hA (by simp)
  have hKi : ContDiffAt ℝ ∞ K.symm (g (φ p)) := hga.to_localInverse hA (by simp)
  have hgp : g (φ p) = ψ (ι p) := (hgφ.self_of_nhdsWithin hφp).trans
    (congrArg (fun q => ψ (ι q)) (extChartAt_to_inv p))
  have hpK : φ p ∈ K.source := hga.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hKp : K.symm (g (φ p)) = φ p := K.left_inv hpK
  have h0 : ℓ (φ p) = 0 := by
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
      at hp
    exact hp.symm
  have hf : ContDiffAt ℝ ∞ (fun u => -ℓ (K.symm u)) (ψ (ι p)) := by
    rw [← hgp]
    exact (ℓ.contDiff.contDiffAt.comp _ hKi).neg
  refine ⟨fun y => -ℓ (K.symm (ψ y)), hf.contMDiffAt.comp (ι p) contMDiffAt_extChartAt, ?_, ?_,
    fun w => ?_⟩
  · change -ℓ (K.symm (ψ (ι p))) = 0
    rw [← hgp, hKp, h0, neg_zero]
  · have hKc : Tendsto (fun y => K.symm (ψ y)) (𝓝 (ι p)) (𝓝 (φ p)) := by
      rw [← hKp, hgp]
      exact (hgp ▸ hKi.continuousAt :).comp (continuousAt_extChartAt (I := 𝓡 m) (ι p))
    have hS : K.source ∩ (O ∩ U) ∈ 𝓝 (φ p) := inter_mem (K.open_source.mem_nhds hpK)
      (inter_mem (hO.mem_nhds hpO) (hU.mem_nhds hpU))
    have hq : ∀ᶠ q in 𝓝 p, q ∈ φ.source ∧ φ q ∈ K.source ∩ (O ∩ U) :=
      Eventually.and (extChartAt_source_mem_nhds p) ((continuousAt_extChartAt p).eventually_mem hS)
    rw [he.nhds_eq_comap, eventually_comap] at hq
    have hKt : ∀ᶠ y in 𝓝 (ι p), ψ y ∈ K.target :=
      (continuousAt_extChartAt (ι p)).eventually_mem
        (K.open_target.mem_nhds (hgp ▸ K.map_source hpK))
    filter_upwards [hq, extChartAt_source_mem_nhds (I := 𝓡 m) (ι p), hKt, hKc.eventually_mem hS]
      with y hy hyψ hyK hyS
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨hqφ, hqK, hqO, -⟩ := hy q rfl
      have h : 0 ≤ ℓ (φ q) := hrange.subset (mem_range_self _)
      have h' : K (φ q) = ψ (ι q) :=
        (hgeq _ hqO h).trans (congrArg (fun q => ψ (ι q)) (φ.left_inv hqφ))
      rw [← h', K.left_inv hqK]
      exact neg_nonpos.2 h
    · intro h
      have h' := neg_nonpos.1 h
      refine ⟨φ.symm (K.symm (ψ y)), ψ.injOn (hUt ⟨hyS.2.2, h'⟩).2 hyψ ?_⟩
      exact (hgeq _ hyS.2.1 h').symm.trans (K.right_inv hyK)
  · let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      -(ℓ ∘L (A.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    have hKA : HasFDerivAt K.symm
        (A.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (g (φ p)) :=
      K.hasFDerivAt_symm (K.map_source hpK) (by rw [hKp]; exact hA)
    have hL : HasFDerivAt (fun u => -ℓ (K.symm u)) L (ψ (ι p)) :=
      hgp ▸ (ℓ.hasFDerivAt.comp _ hKA).neg
    have hm : HasMFDerivAt (𝓡 m) 𝓘(ℝ) (fun y => -ℓ (K.symm (ψ y))) (ι p) L := by
      refine ⟨(hf.contMDiffAt.comp (ι p) contMDiffAt_extChartAt).continuousAt,
        (hL.congr_of_eventuallyEq ?_).hasFDerivWithinAt⟩
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 m) (ι p)] with u hu
      exact congrArg (fun u => -ℓ (K.symm u)) (ψ.right_inv hu)
    rw [hm.mfderiv, ← hg']
    exact congrArg (fun u => -ℓ u) (A.symm_apply_apply w)

end Manifold
