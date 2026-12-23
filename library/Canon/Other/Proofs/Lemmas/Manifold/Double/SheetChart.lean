import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant

/-!
# Oriented charts of a 3-manifold with boundary and maps into the half-space

Near every point an oriented 3-manifold with boundary has a chart which preserves orientation; at
a boundary point the chart may be taken with a given boundary function as first coordinate.
Squaring the first coordinate and reflecting in it are maps of space into the half-space, whose
effect on the standard orientation is that of the sign of their determinants.

## Main results

* `Canon.exists_positiveChart`: oriented charts;
* `Canon.exists_positiveChart_boundaryFunction`: oriented charts at the boundary;
* `Canon.preservesOrientationAt_toHalfSpace`: maps into the open half-space.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- The linear map of space which multiplies the coordinate `k` by `c`. -/
def coordScale (k : Fin 3) (c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ +
    ((c - 1) • EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (EuclideanSpace.single k (1 : ℝ))

/-- The coordinate `k` is multiplied and the others are kept. -/
theorem coordScale_apply (k : Fin 3) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (l : Fin 3) :
    coordScale k c v l = if l = k then c * v l else v l := by
  by_cases h : l = k
  · subst h
    simp [coordScale]
    ring
  · simp [coordScale, h]

/-- The determinant of the scaling of one coordinate is the factor. -/
theorem det_coordScale (k : Fin 3) (c : ℝ) :
    LinearMap.det (coordScale k c).toLinearMap = c := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (coordScale k c).toLinearMap =
      Matrix.diagonal (Function.update 1 k c) := by
    ext l m
    fin_cases k <;> fin_cases l <;> fin_cases m <;>
      simp [LinearMap.toMatrix_apply, coordScale_apply]
  rw [this, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ k)]
  simp

/-- A linear map with positive determinant carries the standard orientation to itself, one with
negative determinant to its opposite. -/
theorem preservesOrientation_euclidean_of_det {f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 3)} :
    (0 < LinearMap.det f →
      PreservesOrientation f (euclideanOrientation 3) (euclideanOrientation 3)) ∧
    (LinearMap.det f < 0 →
      PreservesOrientation f (euclideanOrientation 3) (-euclideanOrientation 3)) := by
  refine ⟨(preservesOrientation_self_iff_det_pos _ _).2, fun h => ?_⟩
  have hb : Function.Bijective f :=
    ((LinearMap.isUnit_iff_isUnit_det f).2 (isUnit_iff_ne_zero.2 h.ne) |> fun hu =>
      (End.isUnit_iff f).1 hu)
  refine (preservesOrientation_or_neg hb _ _).resolve_left fun hp => ?_
  exact h.not_gt ((preservesOrientation_self_iff_det_pos _ _).1 hp)

/-- A map of space which takes values in the open half-space near a point has, as a map into the
half-space, the differential it has as a map of space. -/
theorem hasMFDerivAt_toHalfSpace {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)}
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hg : HasFDerivAt g A w)
    (hp : ∀ᶠ v in 𝓝 w, 0 < g v 0) :
    HasMFDerivAt (𝓡 3) (𝓡∂ 3) ((𝓡∂ 3).symm ∘ g) w A := by
  refine ⟨(𝓡∂ 3).continuous_symm.continuousAt.comp hg.continuousAt, ?_⟩
  have he : writtenInExtChartAt (𝓡 3) (𝓡∂ 3) w ((𝓡∂ 3).symm ∘ g) =ᶠ[𝓝 w] g := by
    filter_upwards [hp] with v hv
    have hr : g v ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hv.le
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, Function.comp_apply]
    simpa using (𝓡∂ 3).right_inv hr
  rw [show extChartAt (𝓡 3) w w = w by simp [chartAt_self_eq]]
  exact (hg.congr_of_eventuallyEq he).hasFDerivWithinAt

/-- A map of space into the open half-space preserves or reverses the standard orientation
according to the sign of its determinant. -/
theorem preservesOrientationAt_toHalfSpace
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hg : HasFDerivAt g A w)
    (hp : ∀ᶠ v in 𝓝 w, 0 < g v 0) :
    (0 < LinearMap.det A.toLinearMap → PreservesOrientationAt (standardOrientation 3)
      (ManifoldOrientation.halfSpace 3) ((𝓡∂ 3).symm ∘ g) w) ∧
    (LinearMap.det A.toLinearMap < 0 → PreservesOrientationAt (standardOrientation 3)
      (-ManifoldOrientation.halfSpace 3) ((𝓡∂ 3).symm ∘ g) w) := by
  have hd : differential (𝓡 3) (𝓡∂ 3) ((𝓡∂ 3).symm ∘ g) w = A :=
    (hasMFDerivAt_toHalfSpace hg hp).mfderiv
  constructor <;> intro h <;> unfold PreservesOrientationAt <;> rw [hd]
  · exact preservesOrientation_euclidean_of_det.1 h
  · exact preservesOrientation_euclidean_of_det.2 h

/-- The map of space which squares the first coordinate. -/
def squareFirst (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  w + (w 0 ^ 2 - w 0) • EuclideanSpace.single 0 1

/-- The first coordinate is squared and the others are kept. -/
theorem squareFirst_apply (w : EuclideanSpace ℝ (Fin 3)) (l : Fin 3) :
    squareFirst w l = if l = 0 then w 0 ^ 2 else w l := by
  by_cases h : l = 0
  · subst h
    simp [squareFirst]
  · simp [squareFirst, h]

/-- Squaring the first coordinate is smooth. -/
theorem contDiff_squareFirst : ContDiff ℝ ∞ squareFirst :=
  have h : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 3) => w 0 := contDiff_piLp_apply 2
  contDiff_id.add (((h.pow 2).sub h).smul contDiff_const)

/-- The differential of squaring the first coordinate scales it by twice its value. -/
theorem hasFDerivAt_squareFirst (w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt squareFirst (coordScale 0 (2 * w 0)) w := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := w)
  refine ((hasFDerivAt_id w).add (((h.pow 2).sub h).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))).congr_fderiv ?_
  ext v l
  simp [coordScale]
  ring_nf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A chart of the smooth structure is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_chart_halfSpace
    {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : M} (hx : x ∈ c.source) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ c x :=
  ⟨{ toPartialEquiv := c.toPartialEquiv
     open_source := c.open_source
     open_target := c.open_target
     contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
     contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc }, hx, eqOn_refl _ _⟩

/-- The inverse of an orientation-preserving chart preserves orientation. -/
theorem preservesOrientationAt_chart_symm (o : ManifoldOrientation (𝓡∂ 3) M)
    {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : M} (hx : x ∈ c.source)
    (hpos : PreservesOrientationAt o (ManifoldOrientation.halfSpace 3) c x) :
    PreservesOrientationAt (ManifoldOrientation.halfSpace 3) o c.symm (c x) := by
  have hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) c.symm (c x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp)
  refine hpos.of_comp_right ?_ hd
    ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
      (c.open_source.mem_nhds hx) |>.mdifferentiableAt (by simp))
  exact (preservesOrientationAt_id x).congr
    (eventually_of_mem (c.open_source.mem_nhds hx) fun z hz => c.left_inv hz)

/-- Every point has an orientation-preserving chart with the first and third coordinates of a given
one. -/
theorem exists_positiveChart (o : ManifoldOrientation (𝓡∂ 3) M)
    {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : M} (hx : x ∈ c.source) :
    ∃ C ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ C.source ∧ C.source ⊆ c.source ∧
      (∀ y ∈ C.source, ∀ k, k ≠ 1 → (C y).val k = (c y).val k) ∧
      ∀ y ∈ C.source, PreservesOrientationAt o (ManifoldOrientation.halfSpace 3) C y := by
  -- first make it preserve the orientation at the point
  obtain ⟨C, hC, hxC, hsub, h0, hpos⟩ : ∃ C ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M,
      x ∈ C.source ∧ C.source ⊆ c.source ∧
      (∀ y ∈ C.source, ∀ k, k ≠ 1 → (C y).val k = (c y).val k) ∧
      PreservesOrientationAt o (ManifoldOrientation.halfSpace 3) C x := by
    rcases preservesOrientationAt_or_neg (o := o) (o' := ManifoldOrientation.halfSpace 3)
      (bijective_differential (isLocalDiffeomorphAt_chart_halfSpace hc hx) (by simp))
      with h | h
    · exact ⟨c, hc, hx, subset_rfl, fun _ _ _ _ => rfl, h⟩
    set R := coordScale 1 (-1)
    have hR0 : ∀ q k, k ≠ 1 → R q k = q k := fun q k hk => by simp [R, coordScale_apply, hk]
    have hdet : LinearMap.det R.toLinearMap < 0 := by
      simp only [R, det_coordScale]
      norm_num
    have hRb : Function.Bijective R.toLinearMap :=
      (End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet.ne))
    obtain ⟨e, hxe, hem, he⟩ := exists_openPartialHomeomorph_halfSpace (F := R) isOpen_univ
      R.contDiff.contDiffOn (p := c x) (mem_univ _)
      (LinearEquiv.ofBijective _ hRb).toContinuousLinearEquiv R.hasFDerivWithinAt
      (fun q hq => by rw [hR0 q 0 (by decide)]; exact ⟨hq.2, Iff.rfl⟩)
    refine ⟨c.trans e, trans_mem_maximalAtlas hc hem, ⟨hx, hxe⟩, fun y hy => hy.1,
      fun y hy k hk => ?_, ?_⟩
    · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) (he _ hy.2).2).trans (hR0 _ k hk)
    have hcd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) c x :=
      (isLocalDiffeomorphAt_chart_halfSpace hc hx).mdifferentiableAt (by simp)
    have hed : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) e (c x) R := by
      refine ⟨e.continuousAt hxe, ?_⟩
      refine (R.hasFDerivWithinAt (s := range (𝓡∂ 3))).congr_of_eventuallyEq ?_ ?_
      · have : (𝓡∂ 3).symm ⁻¹' e.source ∈ 𝓝[range (𝓡∂ 3)] (c x).val := by
          refine mem_nhdsWithin_of_mem_nhds ((e.open_source.preimage
            (𝓡∂ 3).continuous_symm).mem_nhds ?_)
          rw [mem_preimage, show (𝓡∂ 3).symm (c x).val = c x from (𝓡∂ 3).left_inv _]
          exact hxe
        have hpt : extChartAt (𝓡∂ 3) (c x) (c x) = (c x).val := by
          simp [extChartAt, chartAt_self_eq]
        rw [hpt]
        filter_upwards [this, self_mem_nhdsWithin] with q hq hqr
        simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, Function.comp_apply]
        simpa [(he _ hq).2] using congrArg R ((𝓡∂ 3).right_inv hqr)
      · simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, Function.comp_apply]
        simpa [show (𝓡∂ 3).symm (c x).val = c x from (𝓡∂ 3).left_inv _] using (he _ hxe).2
    refine PreservesOrientationAt.comp (g := e) (f := c) ?_ h hed.mdifferentiableAt hcd
    show PreservesOrientation (differential (𝓡∂ 3) (𝓡∂ 3) e (c x)).toLinearMap
      (-euclideanOrientation 3) (euclideanOrientation 3)
    rw [differential, hed.mfderiv]
    have := preservesOrientation_neg_iff.2 (preservesOrientation_euclidean_of_det.2 hdet)
    rwa [show (- -euclideanOrientation 3) = euclideanOrientation 3 from
      neg_neg (euclideanOrientation 3)] at this
  obtain ⟨O, hOsub, hO, hxO⟩ := eventually_nhds_iff.1 (hpos.eventually
    (((contMDiffOn_of_mem_maximalAtlas hC).contMDiffAt (C.open_source.mem_nhds hxC)).of_le
      (by simp)))
  refine ⟨C.restr O, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 3)) hC hO, ?_, ?_,
    fun y hy k hk => h0 y ?_ k hk, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hO]; exact ⟨hxC, hxO⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hO]; exact inter_subset_left.trans hsub
  · rw [OpenPartialHomeomorph.restr_source' _ _ hO] at hy; exact hy.1
  · rw [OpenPartialHomeomorph.restr_source' _ _ hO] at hy
    exact hOsub y hy.2

/-- At a boundary point some orientation-preserving chart has a given boundary function as its
first coordinate. -/
theorem exists_positiveChart_boundaryFunction (o : ManifoldOrientation (𝓡∂ 3) M) {τ : M → ℝ}
    (hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ)
    (hτ0 : ∀ x, 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ manifoldBoundary 3 M))
    (hτd : ∀ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, ∀ x ∈ e.source, x ∈ manifoldBoundary 3 M →
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasFDerivWithinAt (τ ∘ e.symm ∘ (𝓡∂ 3).symm) L
          ((𝓡∂ 3).symm ⁻¹' e.target ∩ upperHalf) (e x).val ∧
        ∀ v, L v = 0 → coordProj 0 v = v)
    {x : M} (hx : τ x = 0) :
    ∃ C ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ C.source ∧
      (∀ y ∈ C.source, (C y).val 0 = τ y) ∧
      ∀ y ∈ C.source, PreservesOrientationAt o (ManifoldOrientation.halfSpace 3) C y := by
  set c := chartAt (EuclideanHalfSpace 3) x
  have hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hxc : x ∈ c.source := mem_chart_source _ x
  obtain ⟨L, hL, hker⟩ := hτd c hc x hxc ((hτ0 x).2.1 hx)
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' c.target
  have hW : IsOpen W := c.open_target.preimage (𝓡∂ 3).continuous_symm
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := τ ∘ c.symm ∘ (𝓡∂ 3).symm
  set u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hg : ContDiffOn ℝ ∞ g (W ∩ upperHalf) :=
    (hτ.comp_contMDiffOn (contMDiffOn_chart_symm_model hc)).contDiffOn
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => q + (g q - q 0) • u
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.id ℝ _ + (L - EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight u
  have hA : Function.Injective A.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : ∀ l, A v l = 0 := fun l => by rw [show A v = 0 from hv]; rfl
    have hL0 : L v = 0 := by simpa [A, u] using hv' 0
    have hP := hker v hL0
    ext l
    by_cases hl : l = 0
    · subst hl
      rw [← hP, coordProj_self]; rfl
    · simpa [A, u, hl] using hv' l
  have hFmap : ∀ q ∈ W ∩ upperHalf, 0 ≤ F q 0 ∧ (F q 0 = 0 ↔ q 0 = 0) := fun q hq => by
    have h1 : F q 0 = τ (c.symm ((𝓡∂ 3).symm q)) := by simp [F, u, g]
    rw [h1, (hτ0 _).2, manifoldBoundary_eq_boundary,
      mem_boundary_iff_chart_zero c (c.map_target hq.1), chart_symm_model_symm hq.2 hq.1]
    exact ⟨(hτ0 _).1, Iff.rfl⟩
  have hxW : (c x).val ∈ W := by
    show (𝓡∂ 3).symm (c x).val ∈ c.target
    rw [show (𝓡∂ 3).symm (c x).val = c x from (𝓡∂ 3).left_inv _]
    exact c.map_source hxc
  obtain ⟨e, hxe, hem, he⟩ := exists_openPartialHomeomorph_halfSpace (F := F) hW
    (contDiffOn_id.add ((hg.sub (contDiff_piLp_apply 2).contDiffOn).smul contDiffOn_const))
    (p := c x) hxW (LinearEquiv.ofInjectiveEndo _ hA).toContinuousLinearEquiv
    (show HasFDerivWithinAt F A (W ∩ upperHalf) (c x).val from
      (hasFDerivWithinAt_id _ _).add
        ((hL.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivWithinAt).smul_const u))
    hFmap
  obtain ⟨C, hC, hxC, hsub, h0, hpos⟩ :=
    exists_positiveChart o (trans_mem_maximalAtlas hc hem) (x := x) ⟨hxc, hxe⟩
  refine ⟨C, hC, hxC, fun y hy => ?_, hpos⟩
  rw [h0 y hy 0 (by decide)]
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (he _ (hsub hy).2).2).trans ?_
  simp only [F, g, u, Function.comp_apply]
  simp [show (𝓡∂ 3).symm (c y).val = c y from (𝓡∂ 3).left_inv _, c.left_inv (hsub hy).1]

end Canon
