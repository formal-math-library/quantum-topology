/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A finite bump embedding near a compact set

Mathlib embeds a compact manifold in a Euclidean space by finitely many bump functions.  The same
map serves near a compact set `K` of interior points of any Hausdorff manifold `M`: with bump
functions `f_i` centred at points `c i` and the charts `χ_i` at these points, the map
`j y = (f_i(y) • χ_i(y), f_i(y))_i` into a power of `E × ℝ` is smooth on `M`, and on an open
neighbourhood `U` of `K` it separates every point from all other points of `M`, it is an
immersion, and near the image of each point of `U` it has the left inverse `v ↦ χ_i⁻¹ (v i).1`,
smooth on an open set.  This lets a construction made for maps into a normed space be applied to
maps into `M`: compose with `j`, construct, and come back through the local left inverses.

## Main results

* `Manifold.exists_bumpMap_of_isCompact`: the map `j` and the neighbourhood `U`.
-/

open Function Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The map `y ↦ (f_i(y) • χ_i(y), f_i(y))_i` built from finitely many bump functions `f_i` centred
at the points `c i` and the charts `χ_i` at these points. -/
def bumpMap {N : ℕ} (c : Fin N → M) (f : ∀ i, SmoothBumpFunction I (c i)) (y : M) :
    Fin N → E × ℝ :=
  fun i => (f i y • extChartAt I (c i) y, f i y)

theorem contMDiff_bumpMap {N : ℕ} (c : Fin N → M) (f : ∀ i, SmoothBumpFunction I (c i)) :
    ContMDiff I 𝓘(ℝ, Fin N → E × ℝ) ∞ (bumpMap c f) :=
  contMDiff_pi_space.2 fun i =>
    ((f i).contMDiff_smul contMDiffOn_extChartAt).prodMk_space (f i).contMDiff

omit [IsManifold I ∞ M] [T2Space M] in
/-- A point where one of the bump functions takes the value `1` is separated by the bump map from
every other point. -/
theorem eq_of_bumpMap_eq {N : ℕ} (c : Fin N → M) (f : ∀ i, SmoothBumpFunction I (c i))
    {x y : M} {i : Fin N} (hx : f i x = 1) (h : bumpMap c f y = bumpMap c f x) : y = x := by
  have hi := congrFun h i
  simp only [bumpMap, Prod.mk.injEq] at hi
  obtain ⟨h₁, h₂⟩ := hi
  rw [hx] at h₂
  rw [h₂, hx, one_smul, one_smul] at h₁
  have hxs : x ∈ (extChartAt I (c i)).source := by
    rw [extChartAt_source]
    exact (f i).support_subset_source (by simp [hx])
  have hys : y ∈ (extChartAt I (c i)).source := by
    rw [extChartAt_source]
    exact (f i).support_subset_source (by simp [h₂])
  exact (extChartAt I (c i)).injOn hys hxs h₁

/-- At a point near which one of the bump functions is `1`, the bump map is an immersion. -/
theorem injective_mfderiv_bumpMap {N : ℕ} (c : Fin N → M) (f : ∀ i, SmoothBumpFunction I (c i))
    {x : M} {i : Fin N} (hx : ∀ᶠ y in 𝓝 x, f i y = 1) :
    Injective (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) (bumpMap c f) x) := by
  have hx1 : f i x = 1 := hx.self_of_nhds
  have hxs : x ∈ (chartAt H (c i)).source := (f i).support_subset_source (by simp [hx1])
  set L : (Fin N → E × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E ℝ).comp
      (@ContinuousLinearMap.proj ℝ _ (Fin N) (fun _ => E × ℝ) _ _ (fun _ => inferInstance) i)
  have hcomp : HasMFDerivAt I 𝓘(ℝ, E) (L ∘ bumpMap c f) x
      (L.comp (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) (bumpMap c f) x)) :=
    L.hasMFDerivAt.comp x
      ((contMDiff_bumpMap c f).mdifferentiableAt (by simp)).hasMFDerivAt
  have hchart : HasMFDerivAt I 𝓘(ℝ, E) (L ∘ bumpMap c f) x
      (mfderiv I I (chartAt H (c i)) x) := by
    refine (hasMFDerivAt_extChartAt hxs).congr_of_eventuallyEq ?_
    refine hx.mono fun y hy => ?_
    simp only [L, bumpMap, ContinuousLinearMap.coe_comp, (· ∘ ·),
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply]
    rw [hy, one_smul]
  have heq := hasMFDerivAt_unique hcomp hchart
  have hker : (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) (bumpMap c f) x).ker = ⊥ := by
    apply bot_unique
    rw [← (mdifferentiable_chart (c i)).ker_mfderiv_eq_bot hxs, ← heq]
    exact LinearMap.ker_le_ker_comp _ _
  exact LinearMap.ker_eq_bot.1 hker


/-- The `i`-th chart coordinate of a point of `(E × ℝ)^N`, read back through the chart at `c i`:
a left inverse of the bump map near the points where the `i`-th bump function is `1`. -/
def bumpMapInv (I : ModelWithCorners ℝ E H) {N : ℕ} (c : Fin N → M) (i : Fin N)
    (v : Fin N → E × ℝ) : M :=
  (extChartAt I (c i)).symm (v i).1

omit [IsManifold I ∞ M] [T2Space M] in
theorem bumpMapInv_bumpMap {N : ℕ} (c : Fin N → M) (f : ∀ i, SmoothBumpFunction I (c i))
    {x : M} {i : Fin N} (hx : f i x = 1) : bumpMapInv I c i (bumpMap c f x) = x := by
  have hxs : x ∈ (extChartAt I (c i)).source := by
    rw [extChartAt_source]
    exact (f i).support_subset_source (by simp [hx])
  simp only [bumpMapInv, bumpMap, hx, one_smul]
  exact (extChartAt I (c i)).left_inv hxs

/-- The open set of `(E × ℝ)^N` on which the left inverse `bumpMapInv I c i` of the bump map is
smooth: the points whose `i`-th chart coordinate is interior to the target of the chart at
`c i`. -/
def bumpMapInvDomain (I : ModelWithCorners ℝ E H) {N : ℕ} (c : Fin N → M) (i : Fin N) :
    Set (Fin N → E × ℝ) :=
  {v | (v i).1 ∈ interior (extChartAt I (c i)).target}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
theorem isOpen_bumpMapInvDomain {N : ℕ} (c : Fin N → M) (i : Fin N) :
    IsOpen (bumpMapInvDomain I c i) :=
  isOpen_interior.preimage (continuous_fst.comp (continuous_apply i))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The left inverse of the bump map is smooth on its open domain. -/
theorem contMDiffOn_bumpMapInv {N : ℕ} (c : Fin N → M) (i : Fin N) :
    ContMDiffOn 𝓘(ℝ, Fin N → E × ℝ) I ∞ (bumpMapInv I c i) (bumpMapInvDomain I c i) := by
  set L : (Fin N → E × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E ℝ).comp
      (@ContinuousLinearMap.proj ℝ _ (Fin N) (fun _ => E × ℝ) _ _ (fun _ => inferInstance) i)
  exact ((contMDiffOn_extChartAt_symm (I := I) (c i)).mono interior_subset).comp
    L.contMDiff.contMDiffOn (fun v hv => hv)

omit [IsManifold I ∞ M] [T2Space M] in
/-- The image under the bump map of a point where the `i`-th bump function is `1` and whose
`i`-th chart coordinate is interior to the model lies in the domain of the left inverse. -/
theorem bumpMap_mem_bumpMapInvDomain {N : ℕ} (c : Fin N → M)
    (f : ∀ i, SmoothBumpFunction I (c i)) {x : M} {i : Fin N} (hx : f i x = 1)
    (hint : extChartAt I (c i) x ∈ interior (range I)) :
    bumpMap c f x ∈ bumpMapInvDomain I c i := by
  have hxs : x ∈ (extChartAt I (c i)).source := by
    rw [extChartAt_source]
    exact (f i).support_subset_source (by simp [hx])
  have htarget : (extChartAt I (c i)).target ∈ 𝓝 (extChartAt I (c i) x) := by
    have h := extChartAt_target_mem_nhdsWithin' (I := I) hxs
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)] at h
  simp only [bumpMapInvDomain, bumpMap, hx, one_smul, mem_ofPred_eq]
  exact mem_interior_iff_mem_nhds.2 htarget

/-- **A finite bump embedding near a compact set.**  A compact set `K` of interior points of a
Hausdorff manifold `M` has an open neighbourhood `U` and a smooth map `j` of `M` into a power of
`E × ℝ` such that `j` separates every point of `U` from every other point of `M`, is an immersion
at the points of `U`, and has near the image of every point of `U` a left inverse that is smooth
on an open set. -/
theorem exists_bumpMap_of_isCompact {K : Set M} (hK : IsCompact K)
    (hint : ∀ x ∈ K, I.IsInteriorPoint x) :
    ∃ (N : ℕ) (j : M → Fin N → E × ℝ) (U : Set M),
      ContMDiff I 𝓘(ℝ, Fin N → E × ℝ) ∞ j ∧ IsOpen U ∧ K ⊆ U ∧
      (∀ x ∈ U, ∀ y, j y = j x → y = x) ∧
      (∀ x ∈ U, Injective (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j x)) ∧
      ∀ x ∈ U, ∃ (π : (Fin N → E × ℝ) → M) (Ω : Set (Fin N → E × ℝ)), IsOpen Ω ∧ j x ∈ Ω ∧
        ContMDiffOn 𝓘(ℝ, Fin N → E × ℝ) I ∞ π Ω ∧ ∀ᶠ y in 𝓝 x, π (j y) = y := by
  classical
  -- a bump function at every point, and the open set where it is `1` and the chart is interior
  let g : ∀ x : M, SmoothBumpFunction I x := fun x => Classical.arbitrary _
  let W : M → Set M := fun x =>
    interior {y | g x y = 1} ∩
      ((extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (range I))
  have hWo : ∀ x, IsOpen (W x) := fun x =>
    isOpen_interior.inter
      ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        isOpen_interior)
  have hWx : ∀ x ∈ K, x ∈ W x := fun x hx =>
    ⟨mem_interior_iff_mem_nhds.2 (g x).eventuallyEq_one, mem_extChartAt_source x, hint x hx⟩
  obtain ⟨t, htK, hcover⟩ := hK.elim_finite_subcover_image (b := K) (c := W)
    (fun x _ => hWo x) (fun x hx => mem_iUnion₂.2 ⟨x, hx, hWx x hx⟩)
  obtain ⟨htfin, hcover⟩ := hcover
  -- the chosen centres, numbered
  let e : Fin htfin.toFinset.card ≃ htfin.toFinset := htfin.toFinset.equivFin.symm
  let c : Fin htfin.toFinset.card → M := fun i => (e i : M)
  let f : ∀ i, SmoothBumpFunction I (c i) := fun i => g (c i)
  have hU : ∀ x ∈ ⋃ i, W (c i), ∃ i, f i x = 1 ∧ (∀ᶠ y in 𝓝 x, f i y = 1) ∧
      extChartAt I (c i) x ∈ interior (range I) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have h1 : x ∈ {y | f i y = 1} := interior_subset hi.1
    exact ⟨i, h1, mem_interior_iff_mem_nhds.1 hi.1, hi.2.2⟩
  refine ⟨htfin.toFinset.card, bumpMap c f, ⋃ i, W (c i), contMDiff_bumpMap c f,
    isOpen_iUnion fun i => hWo (c i), fun x hx => ?_, fun x hx y hy => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcover hx)
    refine mem_iUnion.2 ⟨e.symm ⟨p, htfin.mem_toFinset.2 hp⟩, ?_⟩
    simpa [c] using hxp
  · obtain ⟨i, hi, -, -⟩ := hU x hx
    exact eq_of_bumpMap_eq c f hi hy
  · obtain ⟨i, -, hi, -⟩ := hU x hx
    exact injective_mfderiv_bumpMap c f hi
  · obtain ⟨i, hi, hev, hin⟩ := hU x hx
    exact ⟨bumpMapInv I c i, bumpMapInvDomain I c i, isOpen_bumpMapInvDomain c i,
      bumpMap_mem_bumpMapInvDomain c f hi hin, contMDiffOn_bumpMapInv c i,
      hev.mono fun y hy => bumpMapInv_bumpMap c f hy⟩

end Manifold


