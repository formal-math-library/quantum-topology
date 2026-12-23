/-
The formal adjoint of the linearised Seiberg-Witten equations on the product.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathSize
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# The formal adjoint of the linearised equations

On the product of the line with a closed framed three-manifold the linearised Seiberg-Witten
equations with gauge fixing are an evolution equation for the extended Hessian. The formal adjoint
is the same equation with the opposite direction of the time.

## Main results

* `SeibergWitten.VortexSurface.pathHessian_eq`: the linearised equations as an evolution equation.
* `SeibergWitten.VortexSurface.integral_inner_pathHessian`: the formal adjoint.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open FarTopology.InstantonClosed (FrameFields systemApply)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]} {V U : ℝ → Y → SpinorPair}

/-- **The linearised equations as an evolution equation.** -/
theorem pathHessian_eq (s t : ℝ) (y : Y) : pathHessian he u s A φ V t y =
    s • deriv (fun τ => V τ y) t + systemApply sliceSymbol (sliceTerm u 0 he) e (V t) y +
      fieldTerm s (direction he u y) (A t y) (φ t y) (V t y) := by
  have h0 (w : SpinorPair) : pathSymbol s (unit 0) w = s • w := by
    obtain ⟨a, b⟩ := w
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · ext <;> simp [pathSymbol, unit]
    · ext <;> simp [pathSymbol, unit]
  have h1 (k : Fin 3) (w : SpinorPair) : pathSymbol s (unit k.succ) w = sliceSymbol k w := by
    have h : (unit k.succ).re = 0 ∧ (unit k.succ).im = imQ (Pi.single k 1) := by
      fin_cases k <;> exact ⟨rfl, rfl⟩
    rw [pathSymbol, h.1, h.2]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · simp [sliceSymbol, sliceClifford_apply]
    · simp [sliceSymbol, sliceClifford_apply]
  have h2 : VortexSurface.pathDeriv e V t y (unit 0) = deriv (fun τ => V τ y) t := by
    simp [VortexSurface.pathDeriv, unit]
  have h3 (k : Fin 3) : VortexSurface.pathDeriv e V t y (unit k.succ) = frameDeriv e k (V t) y := by
    fin_cases k <;> simp [VortexSurface.pathDeriv, unit]
  rw [pathHessian, Fin.sum_univ_succ, h0, h2, systemApply]
  simp only [h1, h3]
  abel

/-- Products of continuous functions, one of them of compact support. -/
private theorem integrable_inner {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f g : X → SpinorPair}
    (hf : Continuous f) (hg : Continuous g) (h : HasCompactSupport f ∨ HasCompactSupport g) :
    Integrable (fun x => ⟪f x, g x⟫) μ := by
  refine (hf.inner hg).integrable_of_hasCompactSupport ?_
  rcases h with h | h <;> exact h.mono fun p hp h0 => hp (by simp [h0])

/-- The adjoint of the terms that are linear in the field. -/
theorem inner_fieldTerm (s : ℝ) (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) (v w : SpinorPair) :
    ⟪fieldTerm s n a φ v, w⟫ = ⟪v, fieldTerm (-s) n a φ w⟫ := by
  rw [fieldTerm, fieldTerm, inner_add_left, inner_add_right, inner_massTerm]
  congr 1
  obtain ⟨p, q⟩ := v
  obtain ⟨p', q'⟩ := w
  simp [WithLp.prod_inner_apply, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The terms that are linear in the field are smooth in all variables. -/
theorem contDiff_fieldTerm (s : ℝ) :
    ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair =>
      fieldTerm s p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h1 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair => imQ p.1 :=
    imQCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair => p.2.1 :=
    contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair => p.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair => p.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have h5 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair =>
      p.2.1.im - (s * p.2.1.re : ℝ) :=
    (LinearMap.toContinuousLinearMap
      { toFun (a : ℍ[ℝ]) := a.im - (s * a.re : ℝ)
        map_add' a b := by ext <;> simp; ring
        map_smul' c a := by ext <;> simp; ring }).contDiff.comp h2
  refine (massTerm.isBoundedBilinearMap.contDiff.comp ((h3.mul h1).prodMk h4)).add
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp (contDiff_const.prodMk
      (((h5.mul ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contDiff.comp h4)).mul h1).const_smul _)))

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)

include hu hu0 in
/-- The extended Hessian on a smooth family. -/
theorem contMDiff_systemApply_slice
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => systemApply sliceSymbol (sliceTerm u 0 he) e (V p.1) p.2 := by
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (sliceTerm u 0 he) :=
    contMDiff_sliceTerm hu hu0 ⟨contMDiff_const, contMDiff_const⟩
  exact (ContMDiff.sum fun k _ => (sliceSymbol k).contMDiff.comp
    (contMDiff_frameDeriv_family he k hV)).add ((h0.comp contMDiff_snd).clm_apply hV)

include hu hu0 hA hφ

/-- The terms that are linear in a smooth field. -/
theorem contMDiff_fieldTerm
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2) (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y =>
      fieldTerm s (direction he u p.2) (A p.1 p.2) (φ p.1 p.2) (V p.1 p.2) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair) ∞
      fun p : ℝ × Y => (direction he u p.2, A p.1 p.2, φ p.1 p.2, V p.1 p.2) :=
    ((contMDiff_direction he u hu hu0).comp contMDiff_snd).prodMk_space
      (hA.prodMk_space (hφ.prodMk_space hV))
  exact ((contDiff_fieldTerm s).comp_contMDiff h).congr fun p => rfl

/-- The linearised equations of a smooth family are smooth. -/
theorem contMDiff_pathHessian
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2) (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => pathHessian he u s A φ V p.1 p.2 :=
  ((((s • ContinuousLinearMap.id ℝ SpinorPair).contMDiff.comp
    (IsSmoothFunctionFamily.deriv hV)).add (contMDiff_systemApply_slice (he := he) hu hu0 hV)).add
      (contMDiff_fieldTerm (he := he) hu hu0 hA hφ hV s)).congr fun p => pathHessian_eq s p.1 p.2

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The formal adjoint** of the linearised equations. -/
theorem integral_inner_pathHessian (hV : IsTestField Set.univ V) (hU : IsTestField Set.univ U)
    (s : ℝ) :
    ∫ p : ℝ × Y, ⟪pathHessian he u s A φ V p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, ⟪V p.1 p.2, pathHessian he u (-s) A φ U p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨hV, hVc, -⟩ := hV
  obtain ⟨hU, hUc, -⟩ := hU
  set S : (ℝ → Y → SpinorPair) → ℝ × Y → SpinorPair := fun V p =>
    systemApply sliceSymbol (sliceTerm u 0 he) e (V p.1) p.2
  have hI {f g : ℝ × Y → SpinorPair} (hf : Continuous f) (hg : Continuous g)
      (h : HasCompactSupport f ∨ HasCompactSupport g) :
      Integrable (fun p => ⟪f p, g p⟫) (volume.prod (frameVolume e)) := integrable_inner hf hg h
  have hS := (contMDiff_systemApply_slice (he := he) hu hu0 hV).continuous
  have hS' := (contMDiff_systemApply_slice (he := he) hu hu0 hU).continuous
  have hD : Continuous fun p : ℝ × Y => deriv (fun τ => V τ p.2) p.1 :=
    (IsSmoothFunctionFamily.deriv hV).continuous
  have hD' : Continuous fun p : ℝ × Y => deriv (fun τ => U τ p.2) p.1 :=
    (IsSmoothFunctionFamily.deriv hU).continuous
  -- the extended Hessian is symmetric on each slice
  have h1 : ∫ p : ℝ × Y, ⟪S V p, U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, ⟪V p.1 p.2, S U p⟫ ∂(volume.prod (frameVolume e)) := by
    rw [integral_prod _ (hI hS hU.continuous (.inr hUc)),
      integral_prod _ (hI hV.continuous hS' (.inl hVc))]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    have hn := contMDiff_direction he u hu hu0
    have h := isSymmetric_sliceOperator hn isSmoothMap_zero h0
      (isGradientOf_chernSimonsDirac he u hu hu0)
      (.mk he (V t) (IsSmoothFunctionFamily.contMDiff hV t))
      (.mk he (U t) (IsSmoothFunctionFamily.contMDiff hU t))
    rw [FrameFields.inner_def, FrameFields.inner_def, coe_sliceOperator_zero hn h0,
      coe_sliceOperator_zero hn h0] at h
    exact h
  -- integration by parts in the time
  have h2 : ∫ p : ℝ × Y, ⟪deriv (fun τ => V τ p.2) p.1, U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      -∫ p : ℝ × Y, ⟪V p.1 p.2, deriv (fun τ => U τ p.2) p.1⟫ ∂(volume.prod (frameVolume e)) := by
    rw [integral_prod_symm _ (hI hD hU.continuous (.inr hUc)),
      integral_prod_symm _ (hI hV.continuous hD' (.inl hVc)), ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hc {V : ℝ → Y → SpinorPair} (hVc : HasCompactSupport fun p : ℝ × Y => V p.1 p.2) :
        HasCompactSupport fun t => V t y :=
      HasCompactSupport.intro (hVc.isCompact.image continuous_fst) fun t ht => by
        by_contra h
        exact ht ⟨(t, y), subset_tsupport _ h, rfl⟩
    have hs : Continuous fun t : ℝ => (t, y) := by fun_prop
    exact neg_eq_iff_eq_neg.1 (integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
      (L := innerSL ℝ (E := SpinorPair))
      (fun t _ => (IsSmoothFunctionFamily.differentiableAt hV y t).hasDerivAt)
      (fun t _ => (IsSmoothFunctionFamily.differentiableAt hU y t).hasDerivAt)
      (integrable_inner (hV.continuous.comp hs) (hD'.comp hs) (.inl (hc hVc)))
      (integrable_inner (hD.comp hs) (hU.continuous.comp hs) (.inr (hc hUc)))
      (integrable_inner (hV.continuous.comp hs) (hU.continuous.comp hs) (.inl (hc hVc)))).symm
  have i1 := hI hD hU.continuous (.inr hUc)
  have i2 := hI hS hU.continuous (.inr hUc)
  have i3 := hI hV.continuous hD' (.inl hVc)
  have i4 := hI hV.continuous hS' (.inl hVc)
  have i5 := hI (contMDiff_fieldTerm (he := he) hu hu0 hA hφ hV s).continuous hU.continuous
    (.inr hUc)
  have hadd {f g h : ℝ × Y → ℝ} (s : ℝ) (hf : Integrable f (volume.prod (frameVolume e)))
      (hg : Integrable g (volume.prod (frameVolume e)))
      (hh : Integrable h (volume.prod (frameVolume e))) :
      ∫ p, (s * f p + g p + h p) ∂(volume.prod (frameVolume e)) =
        s * (∫ p, f p ∂(volume.prod (frameVolume e))) + (∫ p, g p ∂(volume.prod (frameVolume e))) +
          ∫ p, h p ∂(volume.prod (frameVolume e)) := by
    rw [integral_add (f := fun p => s * f p + g p) ((hf.const_mul s).add hg) hh,
      integral_add (hf.const_mul s) hg, integral_const_mul]
  have h3 := hadd s i1 i2 i5
  have h4 := hadd (-s) i3 i4 i5
  rw [h2, h1, ← neg_mul_comm] at h3
  refine Eq.trans ?_ ((h3.trans h4.symm).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [pathHessian_eq, inner_add_left, real_inner_smul_left]
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [pathHessian_eq, inner_add_right, real_inner_smul_right, inner_fieldTerm]

end SeibergWitten.VortexSurface
