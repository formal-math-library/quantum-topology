/-
Functions and frames on the collar of a bounding manifold.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChartForm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Functions and frames on the collar of a bounding manifold

A function on `[0, ∞) × M` becomes by the collar a function on the bounding manifold, zero off the
collar; it is smooth on the collar.  A frame of `M` gives with the outward normal a frame of the
bounding manifold along the collar, written as a linear map from the model space to each tangent
space.

* `Manifold3.KKT.collarLift`: the function on the bounding manifold.
* `Manifold3.KKT.collarCut`: the cutoff function of the collar.
* `Manifold3.KKT.collarFrameMap`: the frame along the collar.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- A smooth step from `0`, up to `ε / 3`, to `1`, from `2 ε / 3` on. -/
def collarStep (ε t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t / ε - 1)

/-- The step is smooth. -/
theorem contDiff_collarStep (ε : ℝ) : ContDiff ℝ ∞ (collarStep ε) :=
  Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const ε).sub
    contDiff_const)

/-- The step is zero up to a third of the width. -/
theorem collarStep_eq_zero {ε t : ℝ} (hε : 0 < ε) (h : t ≤ ε / 3) : collarStep ε t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hε]; linarith)

/-- The step is one from two thirds of the width on. -/
theorem collarStep_eq_one {ε t : ℝ} (hε : 0 < ε) (h : 2 * ε / 3 ≤ t) : collarStep ε t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)

/-- A function on the collar, continued by zero. -/
def collarLift {X : Type*} [Zero X] (f : EuclideanHalfSpace 1 × M → X) : W.carrier → X :=
  Function.extend W.collar f fun _ => 0

/-- On the collar the lift is the function. -/
@[simp]
theorem collarLift_collar {X : Type*} [Zero X] (f : EuclideanHalfSpace 1 × M → X)
    (p : EuclideanHalfSpace 1 × M) : collarLift W f (W.collar p) = f p :=
  W.injective_collar.extend_apply f _ p

/-- Off the collar the lift is zero. -/
theorem collarLift_of_notMem {X : Type*} [Zero X] (f : EuclideanHalfSpace 1 × M → X)
    {q : W.carrier} (hq : q ∉ range W.collar) : collarLift W f q = 0 :=
  Function.extend_apply' f _ q hq

/-- The collar is open. -/
theorem isOpen_range_collar : IsOpen (range W.collar) :=
  W.isLocalDiffeomorph_collar.isOpenMap.isOpen_range

/-- The lift of a smooth function is smooth on the collar. -/
theorem contMDiffAt_collarLift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanHalfSpace 1 × M → F} {p : EuclideanHalfSpace 1 × M}
    (hf : ContMDiffAt boundingCorners 𝓘(ℝ, F) ∞ f p) :
    ContMDiffAt boundingCorners 𝓘(ℝ, F) ∞ (collarLift W f) (W.collar p) := by
  have hd := W.isLocalDiffeomorph_collar p
  have hinv : hd.localInverse (W.collar p) = p :=
    W.injective_collar (hd.localInverse_right_inv hd.localInverse_mem_source)
  have h1 : ContMDiffAt boundingCorners boundingCorners ∞ hd.localInverse (W.collar p) :=
    hd.contmdiffOn_localInverse.contMDiffAt
      (hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source)
  refine (ContMDiffAt.comp (g := f) _ (by rwa [hinv]) h1).congr_of_eventuallyEq ?_
  filter_upwards [hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source] with y hy
  rw [Function.comp_apply, ← collarLift_collar W f (hd.localInverse y),
    hd.localInverse_right_inv hy]

/-- The differential of a lift on the image of a tangent vector of the product. -/
theorem mvfderiv_collarLift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanHalfSpace 1 × M → F} {p : EuclideanHalfSpace 1 × M}
    (hf : ContMDiffAt boundingCorners 𝓘(ℝ, F) ∞ f p) (u : TangentSpace boundingCorners p) :
    mvfderiv boundingCorners (collarLift W f) (W.collar p)
        (mfderiv boundingCorners boundingCorners W.collar p u) =
      mvfderiv boundingCorners f p u := by
  have h := mfderiv_comp p ((contMDiffAt_collarLift W hf).mdifferentiableAt (by simp))
    (W.isLocalDiffeomorph_collar.mdifferentiable (by simp) p)
  rw [show collarLift W f ∘ W.collar = f from funext (collarLift_collar W f)] at h
  exact (DFunLike.congr_fun h u).symm

/-- The cutoff of the collar: one up to `ε / 3`, zero from `2 ε / 3` on. -/
def collarCut (ε : ℝ) : W.carrier → ℝ :=
  collarLift W fun p => 1 - collarStep ε (p.1.1 0)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The half-line coordinate is smooth. -/
theorem contMDiff_collarTime :
    ContMDiff boundingCorners 𝓘(ℝ) ∞ fun p : EuclideanHalfSpace 1 × M => p.1.1 0 := by
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t : EuclideanHalfSpace 1 => t.1 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff.comp
      (𝓡∂ 1).contMDiff
  exact h.comp contMDiff_fst

/-- The part of the collar up to a given coordinate is compact when the manifold is. -/
theorem isCompact_collar_le [CompactSpace M] (a : ℝ) :
    IsCompact (W.collar '' {p | p.1.1 0 ≤ a}) := by
  have hc : IsCompact {t : EuclideanHalfSpace 1 | t.1 0 ≤ a} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) |a|).of_isClosed_subset ?_ ?_
    · have : Subtype.val '' {t : EuclideanHalfSpace 1 | t.1 0 ≤ a} =
          {v : EuclideanSpace ℝ (Fin 1) | 0 ≤ v 0 ∧ v 0 ≤ a} := by
        ext v
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩
        · rintro ⟨h0, ha⟩; exact ⟨⟨v, h0⟩, ha, rfl⟩
      rw [this]
      exact (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
    · rintro _ ⟨t, ht, rfl⟩
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg t.2]
      exact ht.trans (le_abs_self a)
  have : {p : EuclideanHalfSpace 1 × M | p.1.1 0 ≤ a} =
      {t : EuclideanHalfSpace 1 | t.1 0 ≤ a} ×ˢ univ := by ext; simp
  rw [this]
  exact (hc.prod isCompact_univ).image W.isLocalDiffeomorph_collar.contMDiff.continuous

variable {W}

/-- The cutoff is smooth. -/
theorem contMDiff_collarCut [CompactSpace M] {ε : ℝ} (hε : 0 < ε) :
    ContMDiff boundingCorners 𝓘(ℝ) ∞ (collarCut W ε) := by
  intro q
  by_cases hq : q ∈ range W.collar
  · obtain ⟨p, rfl⟩ := hq
    exact contMDiffAt_collarLift W (contMDiffAt_const.sub
      ((contDiff_collarStep ε).comp_contMDiff contMDiff_collarTime p))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isCompact_collar_le W (2 * ε / 3)).isClosed.isOpen_compl.mem_nhds
      (fun h => hq (image_subset_range _ _ h))] with y hy
    by_cases hy' : y ∈ range W.collar
    · obtain ⟨p, rfl⟩ := hy'
      rw [collarCut, collarLift_collar, collarStep_eq_one hε, sub_self]
      exact le_of_not_ge fun h => hy ⟨p, h, rfl⟩
    · exact collarLift_of_notMem W _ hy'

variable (W) (τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x)

/-- The outward normal and the frame, as a linear map of the model space. -/
def productFrameMap (p : EuclideanHalfSpace 1 × M) : BoundingModel →L[ℝ] BoundingModel :=
  (-(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))).prod
    ((LinearMap.toContinuousLinearMap (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) from (τ p.2).toLinearMap)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The map on a pair of components. -/
theorem productFrameMap_apply (p : EuclideanHalfSpace 1 × M) (v : BoundingModel) :
    productFrameMap τ p v = (-v.1, τ p.2 v.2) := rfl

/-- The frame of the bounding manifold along the collar. -/
def collarFrameMap : W.carrier → BoundingModel →L[ℝ] BoundingModel :=
  collarLift W fun p =>
    (show BoundingModel →L[ℝ] BoundingModel from
      mfderiv boundingCorners boundingCorners W.collar p).comp
      (productFrameMap τ p)

/-- The frame at a point of the collar. -/
theorem collarFrameMap_collar (p : EuclideanHalfSpace 1 × M) (v : BoundingModel) :
    collarFrameMap W τ (W.collar p) v =
      mfderiv boundingCorners boundingCorners W.collar p (productFrameMap τ p v) := by
  rw [collarFrameMap, collarLift_collar]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The frame on the standard basis consists of the fields of the trivialisation. -/
theorem productFrameMap_boundingBasis (p : EuclideanHalfSpace 1 × M) (i : Fin 4) :
    productFrameMap τ p (boundingBasis i) = collarFrame τ p i := by
  rw [productFrameMap_apply]
  cases i using Fin.cases with
  | zero =>
    have h : boundingBasis (0 : Fin 4) = (EuclideanSpace.single 0 1, 0) := by
      rw [boundingBasis, Basis.reindex_apply,
        show (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm 0 = Sum.inl 0 from
          (Equiv.symm_apply_eq _).2 rfl]
      simp
    rw [h]
    exact Prod.ext rfl (map_zero (τ p.2))
  | succ k =>
    have h : boundingBasis k.succ = (0, EuclideanSpace.single k 1) := by
      rw [boundingBasis, Basis.reindex_apply,
        show (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm k.succ = Sum.inr k from
          (Equiv.symm_apply_eq _).2 (Fin.ext (Nat.add_comm k.val 1))]
      simp
    rw [h]
    exact Prod.ext neg_zero rfl

/-- The frame is bijective on the collar. -/
theorem bijective_collarFrameMap {q : W.carrier} (hq : q ∈ range W.collar) :
    Function.Bijective (collarFrameMap W τ q) := by
  obtain ⟨p, rfl⟩ := hq
  have hJ : Function.Bijective (mfderiv boundingCorners boundingCorners W.collar p) :=
    (W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv (by simp) |>.bijective
  have hP : Function.Bijective (productFrameMap τ p) :=
    ((LinearEquiv.neg ℝ).prodCongr (τ p.2)).bijective
  rw [show ⇑(collarFrameMap W τ (W.collar p)) = fun v => _ from
    funext (collarFrameMap_collar W τ p)]
  exact hJ.comp hP

/-- The coordinates of the frame in the chart at `c`. -/
def frameCoord (c q : W.carrier) : BoundingModel →L[ℝ] BoundingModel :=
  (tangentCoordChange boundingCorners q c q).comp (collarFrameMap W τ q)

/-- In a chart the frame is bijective on the collar. -/
theorem bijective_frameCoord {c q : W.carrier} (hc : q ∈ (extChartAt boundingCorners c).source)
    (hq : q ∈ range W.collar) : Function.Bijective (frameCoord W τ c q) := by
  have hb : Function.Bijective (tangentCoordChange boundingCorners q c q) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨tangentCoordChange boundingCorners c q q, fun v => ?_, fun v => ?_⟩
    · exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hc⟩, mem_extChartAt_source q⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source q))
    · exact (tangentCoordChange_comp ⟨⟨hc, mem_extChartAt_source q⟩, hc⟩).trans
        (tangentCoordChange_self hc)
  exact hb.comp (bijective_collarFrameMap W τ hq)

variable {τ}

/-- The fields of a smooth frame are smooth in the chart of the product. -/
theorem contMDiffAt_productFrameMap
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (p₀ : EuclideanHalfSpace 1 × M) :
    ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞
      (fun p => (tangentCoordChange boundingCorners p p₀ p).comp (productFrameMap τ p)) p₀ := by
  have hsrc : (extChartAt (𝓡 3) p₀.2).source ∈ 𝓝 p₀.2 := extChartAt_source_mem_nhds p₀.2
  have hi : ∀ i : Fin 3, ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun x => tangentCoordChange (𝓡 3) x p₀.2 x (τ x (EuclideanSpace.single i 1))) p₀.2 :=
    fun i => by
      have h := (Bundle.contMDiffAt_section p₀.2).1
        ((hτ.contMDiffOn i).contMDiffAt univ_mem)
      exact h
  suffices h : ∀ v : BoundingModel, ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel) ∞
      (fun p : EuclideanHalfSpace 1 × M =>
        tangentCoordChange boundingCorners p p₀ p (productFrameMap τ p v)) p₀ by
    refine ((((boundingBasis.constr ℝ).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.contDiff).comp_contMDiffAt
        (contMDiffAt_pi_space.2 fun i => h (boundingBasis i))).congr_of_eventuallyEq
      (.of_forall fun p => ContinuousLinearMap.coe_injective (boundingBasis.ext fun i => ?_))
    exact (boundingBasis.constr_basis ℝ (fun i => tangentCoordChange boundingCorners p p₀ p
      (productFrameMap τ p (boundingBasis i))) i).symm
  intro v
  have hsum : ContMDiffAt boundingCorners 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : EuclideanHalfSpace 1 × M => ∑ i, v.2 i •
        tangentCoordChange (𝓡 3) p.2 p₀.2 p.2 (τ p.2 (EuclideanSpace.single i 1))) p₀ :=
    contMDiffAt_finsetSum fun i _ =>
      (contMDiffAt_const (I := boundingCorners) (I' := 𝓘(ℝ)) (c := v.2 i)).smul
        ((hi i).comp p₀ contMDiffAt_snd)
  refine ((contMDiffAt_const (c := -v.1)).prodMk_space hsum).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hsrc] with p hp
  have hp' : p.1 ∈ (extChartAt (𝓡∂ 1) p₀.1).source := by simp [chartAt_self_eq]
  show tangentCoordChange boundingCorners p p₀ p (-v.1, τ p.2 v.2) = _
  erw [tangentCoordChange_prod (I := 𝓡∂ 1) (J := 𝓡 3) (p := p) (q := p₀) (z := p)
    ⟨mem_extChartAt_source p.1, hp'⟩ ⟨mem_extChartAt_source p.2, hp⟩]
  refine Prod.ext ?_ ?_
  · show tangentCoordChange (𝓡∂ 1) p.1 p₀.1 p.1 (-v.1) = -v.1
    exact tangentCoordChange_self (x := p.1) (mem_extChartAt_source p.1)
  · show tangentCoordChange (𝓡 3) p.2 p₀.2 p.2 (τ p.2 v.2) = _
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v.2]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)

/-- The differential of the collar in coordinates. -/
theorem inTangentCoordinates_collar (p₀ p : EuclideanHalfSpace 1 × M)
    (h1 : p ∈ (extChartAt boundingCorners p₀).source)
    (h2 : W.collar p ∈ (extChartAt boundingCorners (W.collar p₀)).source) (v : BoundingModel) :
    inTangentCoordinates boundingCorners boundingCorners id W.collar
        (mfderiv boundingCorners boundingCorners W.collar) p₀ p v =
      tangentCoordChange boundingCorners (W.collar p) (W.collar p₀) (W.collar p)
        (mfderiv boundingCorners boundingCorners W.collar p
          (tangentCoordChange boundingCorners p₀ p p v)) := by
  rw [extChartAt_source] at h1 h2
  exact DFunLike.congr_fun (inTangentCoordinates_eq id W.collar _ h1 h2) v

/-- The coordinates of the frame are smooth. -/
theorem contMDiffAt_frameCoord
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {c : W.carrier} {p₀ : EuclideanHalfSpace 1 × M}
    (hc : W.collar p₀ ∈ (extChartAt boundingCorners c).source) :
    ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞ (frameCoord W τ c)
      (W.collar p₀) := by
  set q₀ := W.collar p₀
  have hJ : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞
      (inTangentCoordinates boundingCorners boundingCorners id W.collar
        (mfderiv boundingCorners boundingCorners W.collar) p₀) p₀ :=
    (W.isLocalDiffeomorph_collar.contMDiff p₀).mfderiv_const (by simp)
  have hS : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞
      (fun p => (tangentCoordChange boundingCorners q₀ c (W.collar p)).comp
        ((inTangentCoordinates boundingCorners boundingCorners id W.collar
            (mfderiv boundingCorners boundingCorners W.collar) p₀ p).comp
          ((tangentCoordChange boundingCorners p p₀ p).comp (productFrameMap τ p)))) p₀ :=
    (((contMDiffOn_tangentCoordChange (W := W.carrier) q₀ c).contMDiffAt
      (inter_mem (extChartAt_source_mem_nhds (I := boundingCorners) q₀)
        (extChartAt_source_mem_nhds' hc))).comp p₀
        (W.isLocalDiffeomorph_collar.contMDiff p₀)).clm_comp
      (hJ.clm_comp (contMDiffAt_productFrameMap hτ p₀))
  have hev : ∀ᶠ p in 𝓝 p₀, p ∈ (extChartAt boundingCorners p₀).source ∧
      W.collar p ∈ (extChartAt boundingCorners q₀).source ∧
      W.collar p ∈ (extChartAt boundingCorners c).source := by
    have hcont := (W.isLocalDiffeomorph_collar.contMDiff p₀).continuousAt
    filter_upwards [extChartAt_source_mem_nhds (I := boundingCorners) p₀,
      hcont.preimage_mem_nhds (extChartAt_source_mem_nhds (I := boundingCorners) q₀),
      hcont.preimage_mem_nhds (extChartAt_source_mem_nhds' hc)] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine (contMDiffAt_collarLift W hS).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_range_collar W).mem_nhds (mem_range_self p₀),
    W.isLocalDiffeomorph_collar.isOpenMap.image_mem_nhds hev] with q hq hq'
  obtain ⟨p, ⟨h1, h2, h3⟩, rfl⟩ := hq'
  rw [collarLift_collar]
  refine ContinuousLinearMap.ext fun v => ?_
  show tangentCoordChange boundingCorners (W.collar p) c (W.collar p)
      (collarFrameMap W τ (W.collar p) v) =
    tangentCoordChange boundingCorners q₀ c (W.collar p)
      (inTangentCoordinates boundingCorners boundingCorners id W.collar
        (mfderiv boundingCorners boundingCorners W.collar) p₀ p
        (tangentCoordChange boundingCorners p p₀ p (productFrameMap τ p v)))
  rw [inTangentCoordinates_collar W p₀ p h1 h2, collarFrameMap_collar,
    tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, h1⟩, mem_extChartAt_source p⟩,
    tangentCoordChange_self (mem_extChartAt_source p)]
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source (W.collar p), h2⟩, h3⟩).symm

end Manifold3.KKT

end
