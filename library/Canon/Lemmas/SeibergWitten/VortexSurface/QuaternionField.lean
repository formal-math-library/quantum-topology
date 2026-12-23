/-
Fields with values in the quaternions as square integrable fields over a cylinder.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.PathSections
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedLine

/-!
# Quaternionic fields as square integrable fields

Continuous fields with compact support and values in the quaternions are square integrable fields
over a cylinder. The norms and products are those of the quaternions, and test fields are dense.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.norm_quaternionLp`,
  `FurtherProofs.MonopoleKnot.SliceDatum.inner_quaternionLp`: norms and products.
* `FurtherProofs.MonopoleKnot.SliceDatum.dense_quaternionLp`: test fields are dense.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsTurnStructure.contMDiff_and_dotProduct_self`: the
  vectors which give a complex structure.
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {V W : ℝ → D.Slice → SpinorPair}

section Isometry

variable {U : ℝ × D.Slice → SpinorPair ≃ₗᵢ[ℝ] PairSpace}
  (hU : ∀ c κ q, D.pathEquiv (c, κ) q = U q (extendedSection (c q.1, κ q.1) q.2))
include hU

theorem quaternionPath_eq (V : ℝ → D.Slice → SpinorPair) :
    D.quaternionPath V = fun q => U q (V q.1 q.2) := pathEquiv_symm hU V

/-- Continuous fields are measurable in the frames of the bundle. -/
private theorem aestronglyMeasurable_apply (hV : Continuous fun q : ℝ × D.Slice => V q.1 q.2) :
    AEStronglyMeasurable (fun q => U q (V q.1 q.2)) D.metric.cylinder.volume := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  let b := stdOrthonormalBasis ℝ SpinorPair
  have h1 : (fun q => U q (V q.1 q.2)) = fun q => ∑ i, ⟪b i, V q.1 q.2⟫ • U q (b i) := by
    funext q
    refine (congrArg (U q) (b.sum_repr' (V q.1 q.2)).symm).trans ?_
    simp only [map_sum, map_smul]
  have h2 (x : SpinorPair) : StronglyMeasurable fun q => U q x := by
    have h3 : D.spinc.pairs.IsSmooth fun q => U q x := by
      rw [← pathEquiv_symm hU fun _ _ => x]
      exact SliceDatum.isSmooth_path.2 (isSmoothFamily_triple (v := fun _ _ => x) contMDiff_const)
    exact h3.stronglyMeasurable
  rw [h1]
  refine (Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_).aestronglyMeasurable
  have h3 : Continuous fun q : ℝ × D.Slice => ⟪b i, V q.1 q.2⟫ := continuous_const.inner hV
  exact h3.stronglyMeasurable.fun_smul (h2 (b i))

/-- The values of continuous fields with compact support. -/
theorem coeFn_quaternionLp (hV : IsCompactPath V) :
    D.quaternionLp V =ᵐ[D.metric.cylinder.volume] fun q => U q (V q.1 q.2) := by
  have h1 : MemLp (D.quaternionPath V) 2 D.metric.cylinder.volume := by
    rw [quaternionPath_eq hU]
    refine MemLp.congr_norm (f := fun q : ℝ × D.Slice => V q.1 q.2) ?_
      (aestronglyMeasurable_apply hU hV.1) (.of_forall fun q => ((U q).norm_map _).symm)
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
    have h : D.metric.cylinder.volume = (volume : Measure ℝ).prod (frameVolume D.frame) :=
      MetricFrame.volume_cylinder D.metric
    rw [h]
    exact hV.memLp D.isLocalFrameOn 2
  rw [quaternionLp, dif_pos h1, ← quaternionPath_eq hU]
  exact h1.coeFn_toLp

end Isometry

/-- **Norms** of quaternionic fields. -/
theorem norm_quaternionLp (hV : IsCompactPath V) : ‖D.quaternionLp V‖ = pathMean D.frame V :=
  have ⟨_, hU⟩ := exists_forall_isometry D
  norm_eq_pathMean (coeFn_quaternionLp hU hV)

/-- **Products** of quaternionic fields. -/
theorem inner_quaternionLp (hV : IsCompactPath V) (hW : IsCompactPath W) :
    ⟪D.quaternionLp V, D.quaternionLp W⟫ = ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, W p.1 p.2⟫
      ∂(volume.prod (frameVolume D.frame)) := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have h : D.metric.cylinder.volume = (volume : Measure ℝ).prod (frameVolume D.frame) :=
    MetricFrame.volume_cylinder D.metric
  rw [L2.inner_def, ← h]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_quaternionLp hU hV, coeFn_quaternionLp hU hW] with q h1 h2
  rw [h1, h2, LinearIsometryEquiv.inner_map_map]

theorem quaternionLp_add (hV : IsCompactPath V) (hW : IsCompactPath W) :
    D.quaternionLp (fun t y => V t y + W t y) = D.quaternionLp V + D.quaternionLp W := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  refine Lp.ext ?_
  filter_upwards [coeFn_quaternionLp hU hV, coeFn_quaternionLp hU hW,
    coeFn_quaternionLp hU (hV.add hW), Lp.coeFn_add (D.quaternionLp V) (D.quaternionLp W)] with
    q h1 h2 h3 h4
  rw [h3, h4, Pi.add_apply, h1, h2, map_add]

theorem quaternionLp_smul (hV : IsCompactPath V) (c : ℝ) :
    D.quaternionLp (fun t y => c • V t y) = c • D.quaternionLp V := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  have h : IsCompactPath fun t y => c • V t y :=
    hV.of_eq_zero (hV.1.const_smul c) fun t y h => by rw [h, smul_zero]
  refine Lp.ext ?_
  filter_upwards [coeFn_quaternionLp hU hV, coeFn_quaternionLp hU h,
    Lp.coeFn_smul c (D.quaternionLp V)] with q h1 h2 h3
  rw [h2, h3, Pi.smul_apply, h1, map_smul]

/-- **Test fields are dense** in the square integrable fields. -/
theorem dense_quaternionLp : Dense (D.quaternionLp '' {V | IsTestField univ V}) := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  refine fun f => D.spinc.pairs.denseRange_jetValue.induction_on f isClosed_closure fun J => ?_
  refine MetricBundle.jets_induction (isClosed_closure.preimage D.spinc.pairs.jetValue.continuous)
    (fun J w hw hJ => subset_closure ?_) J
  obtain ⟨V, hV, rfl⟩ := exists_isTestField hU hJ.isSmooth hw
  exact ⟨V, hV, Lp.ext ((coeFn_quaternionLp hU (IsTestField.isCompactPath hV)).trans
    hJ.fst_ae_eq.symm)⟩

variable {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
  WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)} {v : D.Slice → Fin 3 → ℝ}

/-- The vectors which give a complex structure are smooth, and they have length one. -/
theorem IsTurnStructure.contMDiff_and_dotProduct_self (hv : D.IsTurnStructure G v)
    (hG : IsComplexField D.pairs slicePairSymbol (structureOf G)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v ∧ ∀ y, v y ⬝ᵥ v y = 1 := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  let e : SpinorPair := WithLp.toLp 2 (1, 0)
  let X (y : D.Slice) : SpinorPair := -SeibergWitten.VortexSurface.turnPair (v y)
    (SeibergWitten.direction D.isLocalFrameOn D.field y) e
  have h1 (y : D.Slice) :
      structureOf G y (slicePair (U (0, y) e)) = slicePair (U (0, y) (X y)) := by
    have h2 := hv (fun _ _ => e) (0, y)
    rwa [quaternionPath_eq hU, quaternionPath_eq hU] at h2
  have h2 (W : D.Slice → SpinorPair) (y : D.Slice) :
      slicePair (U (0, y) (W y)) = D.toSection (extendedSection.symm W) y := by
    refine Eq.trans ?_ (D.slicePair_pathEquiv (fun _ => (extendedSection.symm W).1)
      (fun _ => (extendedSection.symm W).2) (0, y))
    rw [hU, Prod.mk.eta, LinearEquiv.apply_symm_apply]
  have h3 : D.pairs.IsSmooth fun y => slicePair (U (0, y) (X y)) := by
    have h4 := hG.isSmooth (D.isSmooth_toSection (w := extendedSection.symm fun _ => e)
      (isSmoothExtended_symm contMDiff_const))
    simpa only [← h2, h1] using h4
  obtain ⟨F, hF⟩ := D.sectionEquiv.surjective (.mk D.pairs _ h3)
  have h4 (y : D.Slice) : F y = X y := by
    refine (U (0, y)).injective (slicePair.injective ((h2 F y).trans ?_))
    exact congrFun (congrArg DFunLike.coe hF) y
  have h5 (y : D.Slice) : SeibergWitten.imQ (v y) = -(F y).fst := by
    rw [h4]
    simp [X, e, SeibergWitten.VortexSurface.turnPair]
  constructor
  · have h6 : v = fun y => SeibergWitten.imVecCLM (-(F y).fst) := by
      funext y
      rw [← h5]
      exact (SeibergWitten.imVec_imQ _).symm
    rw [h6]
    exact (SeibergWitten.imVecCLM.comp (-WithLp.fstL 2 ℝ _ _)).contMDiff.comp F.contMDiff
  · intro y
    have h6 : ‖F y‖ = 1 := by
      rw [h4, ← (U (0, y)).norm_map, ← slicePair.norm_map, ← h1, hG.norm_apply, slicePair.norm_map,
        LinearIsometryEquiv.norm_map]
      simp [e]
    have h7 : ‖SeibergWitten.imQ (v y)‖ ^ 2 = 1 := by
      have h8 : (F y).snd = 0 := by
        rw [h4]
        simp [X, e, SeibergWitten.VortexSurface.turnPair]
      have h9 := WithLp.prod_norm_sq_eq_of_L2 (F y)
      rw [h6, h8, norm_zero] at h9
      rw [h5, norm_neg]
      linarith
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def'] at h7
    rw [← h7, dotProduct, Fin.sum_univ_three]
    simp [SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK]
    ring

end FurtherProofs.MonopoleKnot.SliceDatum
