/-
Smooth embeddings of compact manifolds with boundary in a half space.
-/
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Embeddings of compact manifolds with boundary in a half space

A compact manifold with boundary has a smooth embedding in the half space `{z | 0 ≤ z 0}` of a
Euclidean space under which exactly the boundary lies on the hyperplane `z 0 = 0`, and the first
coordinate is regular there.

## Main definition

* `Manifold.IsNeatEmbedding`: such embeddings.

## Main results

* `Manifold.exists_height_isBoundaryPoint`: a smooth function that is zero exactly on the boundary
  and regular there.
* `Manifold.exists_neatEmbedding`: the embedding.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- A **neat embedding** of a compact manifold with boundary: an injective immersion in the half
space of a Euclidean space under which exactly the boundary lies on the bounding hyperplane, with
first coordinate regular there. -/
structure IsNeatEmbedding {N : ℕ} (e : M → EuclideanSpace ℝ (Fin (N + 1))) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ (n + 1)) (𝓡 (N + 1)) ∞ e
  /-- It is injective. -/
  injective : Injective e
  /-- It is an immersion. -/
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡∂ (n + 1)) (𝓡 (N + 1)) e x)
  /-- The image lies in the half space. -/
  nonneg : ∀ x, 0 ≤ e x 0
  /-- The boundary is the part on the hyperplane. -/
  eq_zero_iff : ∀ x, e x 0 = 0 ↔ (𝓡∂ (n + 1)).IsBoundaryPoint x
  /-- The first coordinate is regular at the boundary. -/
  mfderiv_ne_zero : ∀ x, (𝓡∂ (n + 1)).IsBoundaryPoint x →
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (fun y => e y 0) x ≠ 0

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]

/-- On a σ-compact manifold some smooth non-negative function vanishes exactly on the boundary and
is regular there. -/
theorem exists_height_isBoundaryPoint [SigmaCompactSpace M] :
    ∃ τ : M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ x, 0 ≤ τ x) ∧
      (∀ x, τ x = 0 ↔ (𝓡∂ (n + 1)).IsBoundaryPoint x) ∧
        ∀ x, (𝓡∂ (n + 1)).IsBoundaryPoint x → mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) τ x ≠ 0 := by
  obtain ⟨ι, f, -⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡∂ (n + 1))
    (isClosed_univ : IsClosed (univ : Set M)) fun _ _ => univ_mem
  have hφ (i) : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
      fun x => f i x * extChartAt (𝓡∂ (n + 1)) (f.c i) x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.contMDiff.comp
      ((f i).contMDiff_smul contMDiffOn_extChartAt)
  have h0 (i) (x : M) : 0 ≤ f i x * extChartAt (𝓡∂ (n + 1)) (f.c i) x 0 := by
    have h : extChartAt (𝓡∂ (n + 1)) (f.c i) x ∈ range (𝓡∂ (n + 1)) := mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact mul_nonneg (f i).nonneg h
  have hlf : LocallyFinite fun i => support
      fun x => f i x * extChartAt (𝓡∂ (n + 1)) (f.c i) x 0 :=
    f.locallyFinite.subset fun i => support_mul_subset_left _ _
  have hsum : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
      fun x => ∑ᶠ i, f i x * extChartAt (𝓡∂ (n + 1)) (f.c i) x 0 :=
    contMDiff_finsum hφ hlf
  have hle (i) (x : M) : f i x * extChartAt (𝓡∂ (n + 1)) (f.c i) x 0 ≤
      ∑ᶠ i, f i x * extChartAt (𝓡∂ (n + 1)) (f.c i) x 0 :=
    single_le_finsum i (hlf.point_finite x) fun j => h0 j x
  have hz (x : M) : ∑ᶠ i, f i x * extChartAt (𝓡∂ (n + 1)) (f.c i) x 0 = 0 ↔
      (𝓡∂ (n + 1)).IsBoundaryPoint x := by
    refine ⟨fun h => ?_, fun h => finsum_eq_zero_of_forall_eq_zero fun i => ?_⟩
    · have h1 := ((hle (f.ind x (mem_univ x)) x).trans h.le).antisymm (h0 _ x)
      rw [f.apply_ind x (mem_univ x), one_mul] at h1
      exact (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
        (f.mem_chartAt_ind_source x (mem_univ x))).2 h1
    · by_cases hi : f i x = 0
      · rw [hi, zero_mul]
      · rw [(HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
          ((f i).support_subset_source hi)).1 h, mul_zero]
  refine ⟨_, hsum, fun x => finsum_nonneg fun i => h0 i x, hz, fun x hx hd => ?_⟩
  set i := f.ind x (mem_univ x)
  set χ := extChartAt (𝓡∂ (n + 1)) (f.c i)
  set τ : M → ℝ := fun x => ∑ᶠ i, f i x * extChartAt (𝓡∂ (n + 1)) (f.c i) x 0
  have hxs : x ∈ χ.source := f.mem_extChartAt_ind_source x (mem_univ x)
  have hx0 : χ x 0 = 0 := (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
    (f.mem_chartAt_ind_source x (mem_univ x))).1 hx
  -- the function read in the chart has derivative zero at the point
  have h1 : HasFDerivWithinAt (τ ∘ χ.symm) (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
      (range (𝓡∂ (n + 1))) (χ x) := by
    have ht : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) τ (χ.symm (χ x)) 0 := by
      rw [χ.left_inv hxs, ← hd]
      exact (hsum.mdifferentiableAt (by simp)).hasMFDerivAt
    have hs := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ (n + 1))
      (χ.map_source hxs)).hasMFDerivWithinAt
    have := ht.comp_hasMFDerivWithinAt (χ x) hs
    rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at this
    exact this.congr_fderiv (ContinuousLinearMap.zero_comp _)
  -- along the inward line it grows at least as fast as the first coordinate of the chart
  set e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hl : HasDerivWithinAt (fun t : ℝ => χ x + t • e₀) e₀ (Ici 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add (χ x)).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => χ x + t • e₀) (Ici 0) (range (𝓡∂ (n + 1))) := fun t ht => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa [hx0, e₀] using ht
  have h2 := HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) (f := fun t : ℝ => χ x + t • e₀)
    (l := τ ∘ χ.symm) (l' := 0) (t := range (𝓡∂ (n + 1))) (by simpa using h1) hl hmaps
  rw [zero_apply, hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h2
  refine absurd (ge_of_tendsto (b := 1) h2 ?_) (by norm_num)
  have htend : Tendsto (fun t : ℝ => χ x + t • e₀) (𝓝[>] 0) (𝓝[range (𝓡∂ (n + 1))] χ x) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      have := (hl.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
      rwa [zero_smul, add_zero] at this,
      eventually_mem_nhdsWithin.mono fun t ht => hmaps (Ioi_subset_Ici_self ht)⟩
  have hone : ∀ᶠ z in 𝓝[range (𝓡∂ (n + 1))] χ x, f i (χ.symm z) = 1 :=
    (continuousAt_extChartAt_symm' hxs).continuousWithinAt.eventually
      (by rw [χ.left_inv hxs]; exact f.eventuallyEq_one x (mem_univ x))
  filter_upwards [htend.eventually hone,
    htend.eventually (extChartAt_target_mem_nhdsWithin' (I := 𝓡∂ (n + 1)) hxs),
    self_mem_nhdsWithin] with t h1t hmt ht
  have hle : t ≤ τ (χ.symm (χ x + t • e₀)) := by
    refine le_of_eq_of_le ?_ (hle i _)
    rw [h1t, one_mul, χ.right_inv hmt]
    simp [hx0, e₀]
  have hτx : τ x = 0 := (hz x).2 hx
  rw [slope_def_field]
  simp only [comp_apply, zero_smul, add_zero, sub_zero, χ.left_inv hxs, hτx]
  exact (one_le_div₀ ht).2 hle

variable (M) in
/-- **A compact manifold with boundary has a neat embedding.** -/
theorem exists_neatEmbedding [CompactSpace M] :
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin (N + 1))), IsNeatEmbedding (n := n) e := by
  obtain ⟨τ, hτ, hτ0, hτb, hτd⟩ := exists_height_isBoundaryPoint (n := n) (M := M)
  obtain ⟨N, e, he, hei, hed⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ (n + 1)) (M := M)
  have hs : ContMDiff (𝓡∂ (n + 1)) (𝓡 (N + 1)) ∞ fun x =>
      (WithLp.toLp 2 (Fin.cons (τ x) fun i => e x i) : EuclideanSpace ℝ (Fin (N + 1))) :=
    (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.2 (Fin.cases hτ fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp he))
  refine ⟨N, _, hs, fun x y h => ?_, fun x => ?_, hτ0, hτb, hτd⟩
  · refine hei.injective (PiLp.ext fun i => ?_)
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (N + 1)) => z i.succ) h
  · let L : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.succ)
    have h := L.hasMFDerivAt.comp x ((hs x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h' : mfderiv (𝓡∂ (n + 1)) (𝓡 N) e x = _ := h.mfderiv
    have := hed x
    rw [h'] at this
    exact fun v w hvw => this (congrArg L hvw)

end Manifold
