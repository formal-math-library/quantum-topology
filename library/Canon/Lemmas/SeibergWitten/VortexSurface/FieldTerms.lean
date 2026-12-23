/-
Products with fields of linear maps, as operators on paths of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TimeCuts
import Canon.Lemmas.SeibergWitten.VortexSurface.QuaternionField

/-!
# Products with fields of linear maps

Sections over a slice are functions with values in the pairs of quaternions.  So fields of linear
maps of these values, which may depend on the time, give bounded operators on the paths of square
integrable sections.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.sectionLp`: sections as functions.
* `FurtherProofs.MonopoleKnot.SliceDatum.fieldPath`: fields over the cylinder as paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.fieldTerm`: products with fields of linear maps.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.fibreMul_fieldTerm`: **the products.**
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexSurface Set UniformSpace
open FarTopology.InstantonClosed (FrameFields memLp_two_of_continuous)
open FloerAnalysis (fibreMul coeFn_fibreMul)
open scoped ContDiff Manifold RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable (D : SliceDatum)

private instance : SecondCountableTopology D.Slice :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice

/-- Smooth functions as square integrable ones. -/
private def classOf : FrameFields D.isLocalFrameOn SpinorPair →ₗ[ℝ]
    Lp SpinorPair 2 (frameVolume D.frame) where
  toFun g := g.toLp
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' _ _ := MemLp.toLp_const_smul _ _

private theorem coeFn_classOf (g : FrameFields D.isLocalFrameOn SpinorPair) :
    D.classOf g =ᵐ[frameVolume D.frame] g :=
  (memLp_two_of_continuous D.isLocalFrameOn g.contMDiff.continuous).coeFn_toLp

private theorem denseRange_classOf : DenseRange D.classOf := by
  have := isLocallyFiniteMeasure_frameVolume D.isLocalFrameOn
  refine (Submodule.dense_iff_topologicalClosure_eq_top (s := LinearMap.range D.classOf)).2
    (Submodule.topologicalClosure_eq_top_iff.2 ((Submodule.eq_bot_iff _).2 fun f hf => Lp.ext ?_))
  have hi : LocallyIntegrable f (frameVolume D.frame) := (Lp.memLp f).locallyIntegrable one_le_two
  have h1 := ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 3) hi fun g hg hc => by
    have hi' : Integrable (fun y => g y • f y) (frameVolume D.frame) :=
      hi.integrable_smul_left_of_hasCompactSupport hg.continuous hc
    refine ext_inner_left ℝ fun v => ?_
    rw [← integral_inner hi', inner_zero_right]
    have h2 := (Submodule.mem_orthogonal _ f).1 hf _
      ⟨.mk D.isLocalFrameOn (fun y => g y • v) (hg.smul contMDiff_const), rfl⟩
    rw [L2.inner_def] at h2
    refine (integral_congr_ae ?_).trans h2
    filter_upwards [D.coeFn_classOf
      (.mk D.isLocalFrameOn (fun y => g y • v) (hg.smul contMDiff_const))] with y h3
    rw [h3, real_inner_smul_right]
    exact (real_inner_smul_left _ _ _).symm
  filter_upwards [h1, Lp.coeFn_zero SpinorPair 2 (frameVolume D.frame)] with y h3 h4
  exact h3.trans h4.symm

/-- Smooth functions as sections. -/
private def sectionOf : FrameFields D.isLocalFrameOn SpinorPair →ₗ[ℝ]
    Completion (SmoothSection D.pairs) :=
  Completion.toComplₗᵢ.toLinearMap ∘ₗ D.sectionEquiv.toLinearEquiv.toLinearMap

private theorem denseRange_sectionOf : DenseRange D.sectionOf :=
  Completion.denseRange_coe.comp D.sectionEquiv.surjective.denseRange
    (Completion.continuous_coe _)

private theorem norm_classOf (g : FrameFields D.isLocalFrameOn SpinorPair) :
    ‖D.classOf g‖ = ‖D.sectionOf g‖ := by
  refine Eq.trans ?_ ((Completion.norm_coe _).trans (D.sectionEquiv.norm_map g)).symm
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact FrameFields.inner_toLp g g

/-- **Square integrable sections over the slice** as functions with values in the pairs of
quaternions. -/
def sectionLp : Completion (SmoothSection D.pairs) ≃ₗᵢ[ℝ] Lp SpinorPair 2 (frameVolume D.frame) :=
  (LinearEquiv.refl ℝ (FrameFields D.isLocalFrameOn SpinorPair)).extendOfIsometry D.sectionOf
    D.classOf D.denseRange_sectionOf D.denseRange_classOf D.norm_classOf

theorem sectionLp_sectionEquiv (g : FrameFields D.isLocalFrameOn SpinorPair) :
    D.sectionLp (D.sectionEquiv g : SmoothSection D.pairs) = g.toLp :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _

/-- Fields over the cylinder as paths of sections over the slice. -/
def fieldPath (V : ℝ → D.Slice → SpinorPair) : SquarePaths (Completion (SmoothSection D.pairs)) :=
  D.pairs.sliceEquiv (D.pairLp (D.quaternionLp V))

/-- Products with a field of linear maps over the slice. -/
def sliceProduct : (D.Slice →ᵇ SpinorPair →L[ℝ] SpinorPair) →L[ℝ] D.ZeroTerm :=
  (D.sectionLp.symm.toContinuousLinearEquiv.arrowCongr
    D.sectionLp.symm.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L fibreMul (frameVolume D.frame) 2

/-- **Products with fields of linear maps** which depend on the time. -/
def fieldTerm : (ℝ →ᵇ D.Slice →ᵇ SpinorPair →L[ℝ] SpinorPair) →L[ℝ] ℝ →ᵇ D.ZeroTerm :=
  D.sliceProduct.compLeftContinuousBounded ℝ

theorem sliceProduct_one : D.sliceProduct 1 = 1 := by
  refine ContinuousLinearMap.ext fun f => ?_
  change D.sectionLp.symm (fibreMul (frameVolume D.frame) 2 1 (D.sectionLp f)) = f
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (1 : D.Slice →ᵇ SpinorPair →L[ℝ] SpinorPair) (D.sectionLp f)]
    with y h
  rw [h]
  rfl

theorem sliceProduct_mul (K K' : D.Slice →ᵇ SpinorPair →L[ℝ] SpinorPair) :
    D.sliceProduct (K * K') = D.sliceProduct K * D.sliceProduct K' := by
  refine ContinuousLinearMap.ext fun f => ?_
  change D.sectionLp.symm (fibreMul (frameVolume D.frame) 2 (K * K') (D.sectionLp f)) =
    D.sectionLp.symm (fibreMul (frameVolume D.frame) 2 K (D.sectionLp (D.sectionLp.symm
      (fibreMul (frameVolume D.frame) 2 K' (D.sectionLp f)))))
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [coeFn_fibreMul (K * K') (D.sectionLp f), coeFn_fibreMul K' (D.sectionLp f),
    coeFn_fibreMul K (fibreMul (frameVolume D.frame) 2 K' (D.sectionLp f))] with y h1 h2 h3
  rw [h1, h3, h2]
  rfl

theorem fieldTerm_one : D.fieldTerm 1 = 1 :=
  BoundedContinuousFunction.ext fun _ => D.sliceProduct_one

theorem fieldTerm_mul (K K' : ℝ →ᵇ D.Slice →ᵇ SpinorPair →L[ℝ] SpinorPair) :
    D.fieldTerm (K * K') = D.fieldTerm K * D.fieldTerm K' :=
  BoundedContinuousFunction.ext fun t => D.sliceProduct_mul (K t) (K' t)

variable {D} {V : ℝ → D.Slice → SpinorPair}

/-- Pairs and triples have the same norms. -/
private theorem norm_sliceEquiv_pairLp (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    ‖D.pairs.sliceEquiv (D.pairLp f)‖ = ‖f‖ := by
  rw [LinearIsometryEquiv.norm_map, Lp.norm_def, Lp.norm_def]
  refine congrArg _ (eLpNorm_congr_norm_ae ?_)
  filter_upwards [slicePair.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2) f]
    with p hp
  exact (congrArg norm hp).trans (slicePair.norm_map _)

/-- **Norms.** -/
theorem norm_fieldPath (hV : IsTestField univ V) : ‖D.fieldPath V‖ = pathMean D.frame V :=
  (norm_sliceEquiv_pairLp _).trans (norm_quaternionLp (IsTestField.isCompactPath hV))

/-- **Test fields are dense.** -/
theorem dense_fieldPath : Dense (D.fieldPath '' {V | IsTestField univ V}) := by
  have h1 := (D.pairs.sliceEquiv.surjective.comp D.pairLp.surjective).denseRange.dense_image
    (D.pairs.sliceEquiv.continuous.comp D.pairLp.continuous) (dense_quaternionLp (D := D))
  rwa [image_image] at h1

/-- The values of test fields at each time. -/
theorem coeFn_fieldPath (hV : IsTestField univ V) : D.fieldPath V =ᵐ[volume] fun t =>
    (D.sectionEquiv (.mk D.isLocalFrameOn (V t) (IsSmoothFunctionFamily.contMDiff hV.1 t)) :
      SmoothSection D.pairs) := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  have h1 : D.pairs.cylinder.IsSmooth fun p => slicePair (D.quaternionPath V p) :=
    D.isParallel_slicePair.isSmooth (isSmooth_path.2 (isSmoothFamily_triple hV.1))
  refine (h1.coeFn_sliceEquiv (f := D.pairLp (D.quaternionLp V)) ?_).trans
    (.of_forall fun t => congrArg _ (DFunLike.ext _ _ fun y => rfl))
  filter_upwards [slicePair.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
    (p := 2) (D.quaternionLp V), coeFn_quaternionLp hU (IsTestField.isCompactPath hV)] with p h2 h3
  refine h2.trans ?_
  rw [h3, quaternionPath_eq hU]
  rfl

/-- **The products** of test fields with fields of linear maps. -/
theorem fibreMul_fieldTerm {K : ℝ →ᵇ D.Slice →ᵇ SpinorPair →L[ℝ] SpinorPair}
    (hV : IsTestField univ V) (hK : IsTestField univ fun t y => K t y (V t y)) :
    fibreMul volume 2 (D.fieldTerm K) (D.fieldPath V) = D.fieldPath fun t y => K t y (V t y) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (D.fieldTerm K) (D.fieldPath V), coeFn_fieldPath hV,
    coeFn_fieldPath hK] with t h1 h2 h3
  rw [h1, h2, h3]
  change D.sectionLp.symm (fibreMul (frameVolume D.frame) 2 (K t) (D.sectionLp _)) = _
  rw [LinearIsometryEquiv.symm_apply_eq, sectionLp_sectionEquiv, sectionLp_sectionEquiv]
  refine Lp.ext ?_
  have h4 {g : D.Slice → SpinorPair} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ g) :
      (FrameFields.mk D.isLocalFrameOn g hg).toLp =ᵐ[frameVolume D.frame] g :=
    D.coeFn_classOf (.mk D.isLocalFrameOn g hg)
  have h5 (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (V t) :=
    IsSmoothFunctionFamily.contMDiff hV.1 t
  have h6 (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => K t y (V t y) :=
    hK.1.comp (f := fun y => (t, y)) (contMDiff_const.prodMk contMDiff_id)
  filter_upwards [coeFn_fibreMul (K t) (FrameFields.mk D.isLocalFrameOn (V t) (h5 t)).toLp,
    h4 (h5 t), h4 (h6 t)] with y k1 k2 k3
  rw [k1, k2, k3]

end FurtherProofs.MonopoleKnot.SliceDatum
