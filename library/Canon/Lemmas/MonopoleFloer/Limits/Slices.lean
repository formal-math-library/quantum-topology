/-
The slices of functions on the cylinder in square mean.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm

/-!
# Slices in square mean

A function on the cylinder `ℝ × Y` is a path of functions on `Y`.  The norms of the derivatives of
these functions are bounded in square mean over the time by that of the function on the cylinder.

## Main results

* `MonopoleFloer.exists_lintegral_jetNorm_sq_le`: the bound.
* `MonopoleFloer.exists_integral_norm_embed_sq_le`: for triples, in the orders of a scale.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed (FrameFields jetNorm jetNorm_nonneg meanNorm continuous_jetNorm
  continuous_meanNorm)
open InstantonFloer.Closed (OrientedFrame)
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.MonopoleKnot
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} (e : OrientedFrame o)

/-- **The slices of a function on the cylinder** are bounded in square mean. -/
theorem exists_lintegral_jetNorm_sq_le (P : Type*) [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] (k : ℕ) : ∃ C : ℝ≥0, ∀ (a b : ℝ) (u : ℝ → Y → P),
      FarTopology.InstantonClosed.IsSmoothFamily u →
        ∫⁻ t in Icc a b, ENNReal.ofReal (jetNorm e.toFun k (u t) ^ 2) ≤
          C * sobolevSize (cylinderFrame e.toFun) (Icc a b ×ˢ univ) k (fun p => u p.1 p.2) ^ 2 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have h0 (a b : ℝ) (u : ℝ → Y → P) (hu : FarTopology.InstantonClosed.IsSmoothFamily u) :
      ∫⁻ t in Icc a b, ENNReal.ofReal (meanNorm e.toFun (u t) ^ 2) ≤
        sobolevSize (cylinderFrame e.toFun) (Icc a b ×ˢ univ) 0 (fun p => u p.1 p.2) ^ 2 := by
    have hμ : (frameVolume (cylinderFrame e.toFun)).restrict (Icc a b ×ˢ univ) =
        (volume.restrict (Icc a b)).prod (frameVolume e.toFun) := by
      rw [frameVolume_cylinderFrame e.isFrame, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [sobolevSize_zero, hμ, FurtherProofs.InstantonKnot.eLpNorm_two_sq,
      lintegral_prod _ (hu.continuous.enorm.measurable.pow_const 2).aemeasurable]
    refine lintegral_mono fun t => ?_
    rw [← FurtherProofs.InstantonKnot.eLpNorm_two_sq, meanNorm,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2
  induction k with
  | zero => exact ⟨1, fun a b u hu => (h0 a b u hu).trans_eq (one_mul _).symm⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨4 * (1 + 3 * C), fun a b u hu => ?_⟩
    set S := sobolevSize (cylinderFrame e.toFun) (Icc a b ×ˢ univ) (k + 1) fun p => u p.1 p.2
    have hm : Continuous fun t => meanNorm e.toFun (u t) := continuous_meanNorm e hu.continuous
    have hd (i : Fin 3) := FarTopology.InstantonClosed.contMDiff_deriv_family e hu i
    have hj (i : Fin 3) := continuous_jetNorm e (hd i) k
    have h1 (i : Fin 3) : ∫⁻ t in Icc a b, ENNReal.ofReal
        (jetNorm e.toFun k (frameDeriv e.toFun i (u t)) ^ 2) ≤ C * S ^ 2 := by
      refine (hC a b _ (hd i)).trans (mul_le_mul_right (pow_le_pow_left' ?_ 2) _)
      refine (congrArg _ (funext fun p => ?_)).trans_le (sobolevSize_frameDeriv_le i.succ)
      exact (FurtherProofs.PropertyP.frameDeriv_cylinderFrame_succ
        (hu.mdifferentiableAt (by simp)) i).symm
    have h2 : ∫⁻ t in Icc a b, ENNReal.ofReal (meanNorm e.toFun (u t) ^ 2) ≤ S ^ 2 :=
      (h0 a b u hu).trans (pow_le_pow_left' (monotone_nat_of_le_succ (f := fun k => sobolevSize
        (cylinderFrame e.toFun) (Icc a b ×ˢ univ) k fun p : ℝ × Y => u p.1 p.2)
          (fun k => sobolevSize_le_succ) (Nat.zero_le (k + 1))) 2)
    have h3 (t : ℝ) : ENNReal.ofReal (jetNorm e.toFun (k + 1) (u t) ^ 2) ≤
        4 * (ENNReal.ofReal (meanNorm e.toFun (u t) ^ 2) +
          ∑ i, ENNReal.ofReal (jetNorm e.toFun k (frameDeriv e.toFun i (u t)) ^ 2)) := by
      have h4 (i : Fin 3) : 0 ≤ jetNorm e.toFun k (frameDeriv e.toFun i (u t)) ^ 2 := sq_nonneg _
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h4 i, ← ENNReal.ofReal_add (sq_nonneg _)
        (Finset.sum_nonneg fun i _ => h4 i)]
      refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ((ENNReal.ofReal_mul
        (by norm_num : (0 : ℝ) ≤ 4)).trans (congrArg (· * _) (by simp)))
      rw [jetNorm, Fin.sum_univ_three, Fin.sum_univ_three]
      exact (FarTopology.InstantonClosed.four_sq_le _ _ _ _).trans_eq (by ring)
    refine (lintegral_mono h3).trans ?_
    have h4 := (hm.fun_pow 2).measurable.ennreal_ofReal
    have h5 (i : Fin 3) := ((hj i).fun_pow 2).measurable.ennreal_ofReal
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left h4,
      lintegral_finsetSum _ fun i _ => h5 i]
    refine (mul_le_mul_right (add_le_add h2 (Finset.sum_le_sum fun i _ => h1 i)) _).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

variable {e} in
/-- **Triples that are bounded on slabs** are bounded in square mean in the orders of the scale. -/
theorem exists_integral_norm_embed_sq_le {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)}
    {hT : SolvableOperator T} (h : IsJetScale hT) (n : ℕ) {a b : ℝ} (hab : a ≤ b) (D : ℝ≥0) :
    ∃ C : ℝ, ∀ (c : ℝ → Y → ℝ) (x : ℝ → Field Y) (v : ℝ → FrameFields e.isFrame SpinorPair),
      FarTopology.InstantonClosed.IsSmoothFamily c → IsSmoothFamily x →
      (∀ t, ⇑(v t) = extendedSection (fun y => c t y / 2, x t)) →
      sobolevSize (cylinderFrame e.toFun) (Icc a b ×ˢ univ) n (slabField c x) ≤ D →
        ∫ t in a..b, ‖hT.embed n (v t)‖ ^ 2 ≤ C := by
  obtain ⟨A, hA⟩ := h.exists_norm_embed_le n
  obtain ⟨C, hC⟩ := exists_lintegral_jetNorm_sq_le e SpinorPair n
  let L : PairSpace →L[ℝ] SpinorPair := (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
    (((1 / 2 : ℝ) • pairToTime).prod pairToField)
  obtain ⟨B, hB⟩ := exists_sobolevSize_apply_le (isLocalFrameOn_cylinderFrame e.isFrame)
    (isCompact_Icc.prod isCompact_univ : IsCompact (Icc a b ×ˢ (univ : Set Y)))
    (contMDiff_const (c := L)) n
  refine ⟨A ^ 2 * (C * (B * D) ^ 2 : ℝ≥0), fun c x v hc hx hv hD => ?_⟩
  have hs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) := by
    simp only [hv]
    exact isSmoothFamily_extendedSection_iff.2 ⟨hc.div_const 2, hx⟩
  have h1 : (fun p : ℝ × Y => v p.1 p.2) = fun p => L (slabField c x p) := by
    funext p
    rw [hv, extendedSection_eq]
    exact congrArg extendedValue (Prod.ext (by ring : c p.1 p.2 / 2 = 1 / 2 * c p.1 p.2) rfl)
  have h2 := hC a b _ hs
  rw [h1] at h2
  have h3 : ∫⁻ t in Icc a b, ENNReal.ofReal (jetNorm e.toFun n (v t) ^ 2) ≤
      (C * (B * D) ^ 2 : ℝ≥0) := by
    refine h2.trans ?_
    push_cast
    exact mul_le_mul_right (pow_le_pow_left' ((hB _ (contMDiff_slabField hc hx)).trans
      (mul_le_mul_right hD _)) 2) _
  have hj : Continuous fun t => jetNorm e.toFun n (v t) := continuous_jetNorm e hs n
  have h4 : ∫ t in a..b, ‖hT.embed n (v t)‖ ^ 2 ≤
      ∫ t in a..b, A ^ 2 * jetNorm e.toFun n (v t) ^ 2 := by
    refine intervalIntegral.integral_mono_on hab
      (((h.continuous_embed hs n).norm.fun_pow 2).intervalIntegrable a b)
      (((hj.fun_pow 2).const_mul (A ^ 2)).intervalIntegrable a b) fun t _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hA (v t)) 2
  rw [intervalIntegral.integral_const_mul] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg A))
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg _)
      (hj.fun_pow 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_coe_of_le_coe h3

end MonopoleFloer
