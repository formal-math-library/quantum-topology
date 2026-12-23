/-
The kernel of the linearised Seiberg-Witten equations at trajectories of index one.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Velocity
import Canon.Lemmas.SeibergWitten.VortexSurface.PathSections

/-!
# The kernel at a trajectory of index one

If the linearised Seiberg-Witten equations at a trajectory of index one can be solved up to small
errors, then they are onto, and their kernel is spanned by the velocity. So each test field differs
from a multiple of the velocity by at most the size of its value.

## Main result

* `SeibergWitten.VortexSurface.exists_pathMean_sub_le`: the estimate.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs FurtherProofs.MonopoleKnot Set
open FarTopology.InstantonClosed (FrameFields systemApply)
open FurtherProofs.InstantonKnot (MetricBundle MetricFrame)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {D : SliceDatum} {a x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}

/-- **The linearised equations** at a trajectory, on smooth variations. -/
private theorem operator_pathEquiv (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y) {c : ℝ → D.Slice → ℝ}
    {κ : ℝ → MonopoleFloer.Field D.Slice} (hc : FarTopology.InstantonClosed.IsSmoothFamily c)
    (hκ : IsSmoothFamily κ) {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ))) :
    let r (t : ℝ) : Extended D.Slice :=
      pairHessian D.isLocalFrameOn D.field D.perturbation (z t) (c t, κ t)
    D.operator (D.pathEquiv (0, z)) J =ᵐ[D.metric.cylinder.volume] D.pathEquiv
      (fun t y => deriv (fun s => c s y) t + (r t).1 y, fun t => timeDeriv 1 κ t + (r t).2) := by
  have hv := SliceDatum.isAsymptotic_flowLine hz hx hy
  obtain ⟨L, hL, -, -⟩ := SliceDatum.hasDimension_family (l := ()) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hx hy hv
  intro r
  filter_upwards [(hL 0 J _ hJ).1] with p h1
  rw [← SliceDatum.fst_linearization_apply hx hy hv hL]
  exact h1.unique (D.hasDerivAt_sliceEquation_pathEquiv _ () hz.smooth hc hκ p)

/-- **The linearised equations at a trajectory** for a constant perturbation, on test fields. -/
private theorem exists_isJet (ha : D.perturbation = fun _ => a)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (hx : D.IsNondegenerate x)
    (hy : D.IsNondegenerate y) {U : ℝ × D.Slice → SpinorPair ≃ₗᵢ[ℝ] PairSpace}
    (hU : ∀ c κ q, D.pathEquiv (c, κ) q = U q (extendedSection (c q.1, κ q.1) q.2))
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    ∃ J : D.spinc.pairs.jets, D.spinc.pairs.jetValue J =ᵐ[D.metric.cylinder.volume]
      (fun q => U q (V q.1 q.2)) ∧ D.operator (D.pathEquiv (0, z)) J =ᵐ[D.metric.cylinder.volume]
        fun q => U q (pathHessian D.isLocalFrameOn D.field 1 (fun t y => imQ ((z t).1 y))
          (fun t => (z t).2) V q.1 q.2) := by
  obtain ⟨h1, h2⟩ := isSmooth_section hU hV
  obtain ⟨J, hJ⟩ := h1.exists_isJet h2
  obtain ⟨hc, hκ⟩ := isSmoothFamily_triple hV.1
  refine ⟨J, hJ.fst_ae_eq, (operator_pathEquiv hz hx hy hc hκ
    (by rwa [pathEquiv_symm hU])).trans (.of_eq (funext fun q => ?_))⟩
  exact pathEquiv_linearised hU D.isTame.smooth ha hz.smooth hV.1 q

section Kernel

variable (ha : D.perturbation = fun _ => a)
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (hx : D.IsNondegenerate x)
  (hy : D.IsNondegenerate y) (hs : ∀ F : ℝ → D.Slice → SpinorPair, IsTestField univ F → ∀ ε : ℝ,
    0 < ε → ∃ w : ℝ → D.Slice → SpinorPair, IsTestField univ w ∧
      pathMean D.frame (fun t p => pathHessian D.isLocalFrameOn D.field 1
        (fun t p => imQ ((z t).1 p)) (fun t => (z t).2) w t p - F t p) ≤ ε)

include ha hz hx hy hs

/-- **The linearised equations at a trajectory are onto** if they can be solved approximately. -/
private theorem surjective_operator :
    Function.Surjective (D.operator (D.pathEquiv (0, z))) := by
  obtain ⟨hF, -⟩ := SliceDatum.isFredholm_operator hx hy (SliceDatum.isAsymptotic_flowLine hz hx hy)
  have h0 : IsClosed (range (D.operator (D.pathEquiv (0, z)))) := hF.isClosed_range
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  have h1 (J : D.spinc.pairs.jets) :
      D.spinc.pairs.jetValue J ∈ range (D.operator (D.pathEquiv (0, z))) := by
    refine MetricBundle.jets_induction (h0.preimage D.spinc.pairs.jetValue.continuous)
      (fun J w hw hJ => ?_) J
    obtain ⟨V, h2, rfl⟩ := exists_isTestField hU hJ.isSmooth hw
    refine h0.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨w, hw, hwε⟩ := hs V h2 (ε / 2) (half_pos hε)
    obtain ⟨K, -, hK⟩ := exists_isJet ha hz hx hy hU hw
    refine ⟨_, ⟨K, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine ((norm_eq_pathMean (U := U) ?_).trans_le hwε).trans_lt (half_lt_self hε)
    filter_upwards [Lp.coeFn_sub (D.operator (D.pathEquiv (0, z)) K) (D.spinc.pairs.jetValue J), hK,
      hJ.fst_ae_eq] with q h3 h4 h5
    rw [h3, Pi.sub_apply, h4, map_sub]
    exact congrArg (_ - ·) h5
  exact fun f => D.spinc.pairs.denseRange_jetValue.induction_on f h0 h1

/-- **The kernel of the linearised equations** at a trajectory of index one is spanned by the
velocity, with an estimate. -/
private theorem exists_pathMean_sub_le_temporal (h1 : D.flow x y = 1) :
    let G (t : ℝ) : D.Slice → SpinorPair :=
      extendedSection (0, gradient D.isLocalFrameOn D.field D.perturbation (z t))
    MemLp (fun p : ℝ × D.Slice => G p.1 p.2) 2 (volume.prod (frameVolume D.frame)) ∧
      0 < pathMean D.frame G ∧ ∃ C : ℝ, ∀ V, IsTestField univ V → ∃ c : ℝ,
        pathMean D.frame (fun t p => V t p - c • G t p) ≤ C * pathMean D.frame
          (pathHessian D.isLocalFrameOn D.field 1 (fun t p => imQ ((z t).1 p)) (fun t => (z t).2)
            V) := by
  intro G
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have hμ : D.metric.cylinder.volume = (volume : Measure ℝ).prod (frameVolume D.frame) :=
    MetricFrame.volume_cylinder D.metric
  have hs' := surjective_operator ha hz hx hy hs
  obtain ⟨J, hJ⟩ := SliceDatum.exists_isJet_timeDeriv hz hx hy
  have hm : ∃ t, z t ≠ z 0 := by
    by_contra! h0
    have h2 (l : Filter ℝ) : TendsToField D.frame l z (z 0) :=
      ⟨fun v ε hε => .of_forall fun τ q => by simpa [h0 τ] using hε,
        fun v ε hε => .of_forall fun τ q => by simpa [h0 τ] using hε⟩
    rw [TendsToField.eq hz.tendsto_atBot (h2 _), TendsToField.eq hz.tendsto_atTop (h2 _),
      SliceDatum.flow_self (isSmoothField_slice hz.smooth 0)] at h1
    exact zero_ne_one h1
  have hK (K : D.spinc.pairs.jets) :=
    SliceDatum.operator_eq_zero_iff_of_surjective hz hx hy hs' h1 hm hJ (K := K)
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  have hG (t : ℝ) : G t = fun p => -extendedSection (0, timeDeriv 1 z t) p := by
    rw [hz.flow]
    exact (congrArg extendedSection (Prod.ext neg_zero.symm (neg_neg _).symm)).trans
      (map_neg extendedSection (0, -gradient D.isLocalFrameOn D.field D.perturbation (z t)))
  have hJG : D.spinc.pairs.jetValue (-J) =ᵐ[D.metric.cylinder.volume]
      fun q => U q (G q.1 q.2) := by
    rw [map_neg]
    filter_upwards [Lp.coeFn_neg (D.spinc.pairs.jetValue J), hJ.fst_ae_eq] with q h2 h3
    rw [h2, hG, map_neg]
    exact congrArg Neg.neg (h3.trans (hU _ _ q))
  have hGc : Continuous fun p : ℝ × D.Slice => G p.1 p.2 := by
    have h2 := (isSmoothFamily_extendedSection_iff (w := fun t => (0, timeDeriv 1 z t))).2
      ⟨contMDiff_const, MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1⟩
    simp only [hG]
    exact h2.continuous.neg
  refine ⟨?_, ?_, ?_⟩
  · rw [← hμ]
    exact (Lp.memLp (D.spinc.pairs.jetValue (-J))).congr_norm hGc.aestronglyMeasurable
      (hJG.mono fun q h2 => (congrArg norm h2).trans ((U q).norm_map _))
  · rw [← norm_eq_pathMean (U := U) hJG, norm_pos_iff, map_neg, neg_ne_zero]
    exact fun h2 => SliceDatum.ne_zero_of_isJet_timeDeriv hz.smooth hm hJ
      (D.spinc.pairs.injective_jetValue (h2.trans (map_zero _).symm))
  obtain ⟨C, hC, hC'⟩ := ContinuousLinearMap.exists_preimage_norm_le _ hs'
  refine ⟨C, fun V hV => ?_⟩
  obtain ⟨K, hK1, hK2⟩ := exists_isJet ha hz hx hy hU hV
  obtain ⟨K', hK3, hK4⟩ := hC' (D.operator (D.pathEquiv (0, z)) K)
  obtain ⟨c, hc⟩ := (hK (K - K')).1 (by rw [map_sub, hK3, sub_self])
  refine ⟨-c, ?_⟩
  rw [norm_eq_pathMean (U := U) hK2] at hK4
  refine (norm_eq_pathMean (U := U) (f := D.spinc.pairs.jetValue K') ?_).symm.trans_le
    ((MetricBundle.norm_jetValue_le K').trans hK4)
  have h2 : K' = K - (-c) • -J := by
    rw [smul_neg, neg_smul, neg_neg, hc, sub_sub_cancel]
  rw [h2, map_sub, map_smul]
  filter_upwards [Lp.coeFn_sub (D.spinc.pairs.jetValue K) ((-c) • D.spinc.pairs.jetValue (-J)),
    Lp.coeFn_smul (-c) (D.spinc.pairs.jetValue (-J)), hK1, hJG] with q h3 h4 h5 h6
  rw [h3, Pi.sub_apply, h4, Pi.smul_apply, h5, h6, map_sub, map_smul]

end Kernel

/-- **The kernel of the linearised equations** at a trajectory of index one that is not in temporal
gauge. -/
theorem exists_pathMean_sub_le (ha : D.perturbation = fun _ => a)
    (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y) (h1 : D.flow x y = 1)
    {A φ : ℝ → D.Slice → ℍ[ℝ]} {γ : ℝ → D.Slice → ℝ}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ p.1 p.2)
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => γ p.1 p.2)
    (hγA : ∀ t p, deriv (fun s => γ s p) t = (A t p).re / 2)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y fun t =>
      gaugeField D.isLocalFrameOn D.field (fun p => Complex.exp (γ t p * Complex.I))
        (fun p => imPart (A t p), φ t))
    (hs : ∀ F : ℝ → D.Slice → SpinorPair, IsTestField univ F → ∀ ε : ℝ,
      0 < ε → ∃ w : ℝ → D.Slice → SpinorPair, IsTestField univ w ∧ pathMean D.frame
        (fun t p => pathHessian D.isLocalFrameOn D.field 1 A φ w t p - F t p) ≤ ε) :
    let G (t : ℝ) : D.Slice → SpinorPair := extendedSection
      (0, gradient D.isLocalFrameOn D.field D.perturbation (fun p => imPart (A t p), φ t))
    MemLp (fun p : ℝ × D.Slice => G p.1 p.2) 2 (volume.prod (frameVolume D.frame)) ∧
      0 < pathMean D.frame G ∧ ∃ C : ℝ, ∀ V, IsTestField univ V → ∃ c : ℝ,
        pathMean D.frame (fun t p => V t p - c • G t p) ≤
          C * pathMean D.frame (pathHessian D.isLocalFrameOn D.field 1 A φ V) := by
  intro G
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  set z : ℝ → MonopoleFloer.Field D.Slice := fun t =>
    gaugeField D.isLocalFrameOn D.field (fun p => Complex.exp (γ t p * Complex.I))
      (fun p => imPart (A t p), φ t) with hzA
  have h2 {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (t : ℝ) (p : D.Slice) :=
    pathHessian_temporal (φ := φ) hγ hγA hV 1 t p
  -- the velocity
  have h3 (t : ℝ) (p : D.Slice) : extendedSection (0, gradient D.isLocalFrameOn D.field
      D.perturbation (z t)) p = turnVariation D.isLocalFrameOn D.field γ G t p := by
    have hg : (fun p => Complex.exp (γ t p * Complex.I)) ∈ gaugeGroup D.Slice := by
      simpa only [one_mul] using exp_mem_gaugeGroup (IsSmoothFunctionFamily.contMDiff hγ t) 1
    rw [hzA, gradient_gaugeField D.isTame D.field_ne_zero hn hg
      ⟨imVecCLM.contMDiff.comp (IsSmoothFunctionFamily.contMDiff hA t),
        IsSmoothFunctionFamily.contMDiff hφ t⟩]
    rfl
  have h4 (V : ℝ → D.Slice → SpinorPair) :
      pathMean D.frame (turnVariation D.isLocalFrameOn D.field γ V) = pathMean D.frame V := by
    simp only [pathMean, norm_turnVariation D.field_ne_zero]
  obtain ⟨hG, hG0, C, hC⟩ := exists_pathMean_sub_le_temporal ha hz hx hy (fun F hF ε hε => by
    obtain ⟨w, hw, hwF⟩ := hs _ (hF.turnVariation (he := D.isLocalFrameOn) (θ := fun t p => -γ t p)
      D.field_ne_zero D.contMDiff_field hγ.neg) ε hε
    refine ⟨_, hw.turnVariation (he := D.isLocalFrameOn) D.field_ne_zero D.contMDiff_field hγ, ?_⟩
    rw [← h4] at hwF
    refine (congrArg (pathMean D.frame) (funext₂ fun t p => ?_)).trans_le hwF
    rw [h2 hw, turnVariation_sub, turnVariation_turnVariation_neg D.field_ne_zero]) h1
  simp only [funext₂ h3, h4] at hG0
  simp only [h3] at hG hC
  refine ⟨?_, hG0, C, fun V hV => ?_⟩
  · have h6 (p : ℝ × D.Slice) : ‖turnVariation D.isLocalFrameOn D.field γ G p.1 p.2‖ =
        ‖G p.1 p.2‖ := norm_turnVariation D.field_ne_zero
    refine hG.congr_norm ?_ (ae_of_all _ h6)
    have h5 : FarTopology.InstantonClosed.IsSmoothFamily G := isSmoothFamily_extendedSection_iff.2
      ⟨contMDiff_const, (isSmoothMap_gradient hn D.isTame.smooth).isSmoothFamily
        (z := fun t => (fun p => imPart (A t p), φ t)) ⟨imVecCLM.contMDiff.comp hA, hφ⟩⟩
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
    exact h5.continuous.aestronglyMeasurable
  · obtain ⟨c, hc⟩ := hC _ (hV.turnVariation (he := D.isLocalFrameOn) D.field_ne_zero
      D.contMDiff_field hγ)
    refine ⟨c, ?_⟩
    rw [funext₂ (h2 hV), h4] at hc
    refine (h4 _).symm.trans_le ((congrArg (pathMean D.frame) (funext₂ fun t p => ?_)).trans_le hc)
    rw [turnVariation_sub, turnVariation_smul]

end SeibergWitten.VortexSurface
