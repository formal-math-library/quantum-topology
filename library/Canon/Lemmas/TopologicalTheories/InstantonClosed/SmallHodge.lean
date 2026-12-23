/-
One-forms over a perfect fundamental group: the inequality of Poincaré and primitives of closed
two-forms.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.KernelGap
import Canon.Lemmas.InstantonFloer.Closed.ClosedForms
import Canon.Lemmas.Manifold.FrameHodge.Harmonic

/-!
# Hodge theory over a perfect fundamental group

On a closed connected three-manifold with perfect fundamental group there is no harmonic
one-form, so the signature operator of a frame is bounded below on one-forms.

* `FarTopology.InstantonClosed.eq_zero_of_mem_harmonicForms`: no harmonic forms.
* `FarTopology.InstantonClosed.exists_integral_sq_le_signature`: the bound below.
* `FarTopology.InstantonClosed.exists_primitive_le`: a divergence free triple of functions is the
  curl of a coclosed one-form, which is bounded by it in square mean.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory InstantonFloer.Closed
open Manifold.FrameHodge (signature codifferential reCoord imCoord imCoords mk signatureLp smoothJet)
open SeibergWitten (imQCLM)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {x₀ : M}

/-- Over a perfect fundamental group every harmonic one-form vanishes. -/
theorem eq_zero_of_mem_harmonicForms [MeasurableSpace M] [BorelSpace M]
    (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) {h : M → Fin 3 → ℝ}
    (hh : h ∈ Manifold.FrameHodge.harmonicForms e.isFrame) : h = 0 := by
  obtain ⟨hs, hcl, -⟩ := (Manifold.FrameHodge.mem_harmonicForms e.isFrame).1 hh
  obtain ⟨f, hf, hfd⟩ := exists_frameDeriv_eq_of_frameCurl_eq_zero e hπ
    (a := fun k x => h x k) (fun k => (contMDiff_pi_space.1 hs k)) hcl
  exact Manifold.FrameHodge.eq_zero_of_mem_harmonicForms e.isFrame hh hf fun x k => (hfd k x).symm

variable [MeasurableSpace M] [BorelSpace M]

/-- **The bound below.** A smooth one-form is bounded in square mean by its codifferential and
exterior derivative. -/
theorem exists_integral_sq_le_signature (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
      ∫ x, ∑ k, b x k ^ 2 ∂Manifold.frameVolume e.toFun ≤
        C * ∫ x, (codifferential e.isFrame (fun i y => b y i) x ^ 2 +
          ∑ k, Manifold.frameCurl e.isFrame (fun i y => b y i) k x ^ 2)
            ∂Manifold.frameVolume e.toFun := by
  have hcs := Manifold.completeSpace_frameSobolevJets (V := ℍ[ℝ]) e.isFrame
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_orthogonal_ker
    (Manifold.FrameHodge.compactResolvent_signatureLp e.isFrame)
  refine ⟨C ^ 2, sq_nonneg _, fun b hb => ?_⟩
  set he := e.isFrame
  set ν := Manifold.frameVolume e.toFun
  let q : M → ℍ[ℝ] := fun x => imQCLM (b x)
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q := Manifold.FrameHodge.contMDiff_imQCLM hb
  have h := hC (smoothJet he hq) fun v hv => by
    obtain ⟨p, hp, hvp, hSp⟩ := Manifold.FrameHodge.exists_contMDiff_ae_eq_of_weak he
      (h := fun x => (v.1 x).1) (k := fun _ => (0 : ℍ[ℝ]))
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp_memLp' (Lp.memLp v.1))
      contMDiff_const fun φ hφ => by
        rw [← Manifold.FrameHodge.integral_inner_signatureAt he v hφ]
        refine integral_congr_ae ?_
        filter_upwards [Manifold.FrameHodge.coeFn_signatureLp he v,
          Lp.coeFn_zero ℍ[ℝ] 2 ν] with x h1 h2
        rw [← h1, hv, h2, Pi.zero_apply]
    have hz := eq_zero_of_mem_harmonicForms e hπ
      (Manifold.FrameHodge.frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hp hSp).2
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hvp, SeibergWitten.coeFn_jetValue he v,
      SeibergWitten.coeFn_jetValue he (smoothJet he hq),
      Manifold.FrameHodge.coeFn_smoothJet he hq] with x h1 h2 h3 h4
    rw [h2, h3, h4, h1, Manifold.FrameHodge.inner_eq_coord]
    have := fun k => congrFun (congrFun hz x) k
    simp only [Manifold.FrameHodge.imCoords_apply, Pi.zero_apply] at this
    simp [q, this]
  have hL : ‖SeibergWitten.jetValue he ℍ[ℝ] (smoothJet he hq)‖ ^ 2 = ∫ x, ∑ k, b x k ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SeibergWitten.coeFn_jetValue he (smoothJet he hq),
      Manifold.FrameHodge.coeFn_smoothJet he hq] with x h1 h2
    rw [h1, h2, Manifold.FrameHodge.inner_eq_coord]
    simp [q, sq]
  have hR : ‖signatureLp he (smoothJet he hq)‖ ^ 2 = ∫ x, (codifferential he (fun i y => b y i) x ^ 2 +
      ∑ k, Manifold.frameCurl he (fun i y => b y i) k x ^ 2) ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Manifold.FrameHodge.signatureLp_smoothJet he hq] with x h1
    rw [h1, Manifold.FrameHodge.signature_imQCLM he (hb.mdifferentiableAt (by simp)),
      Manifold.FrameHodge.inner_mk]
    simp [sq]
  rw [← hL, ← hR, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **Primitives of closed two-forms.** A divergence free triple of functions is the curl of a
coclosed one-form that is bounded by it in square mean. -/
theorem exists_primitive_le (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f →
      (∀ x, codifferential e.isFrame (fun i y => f y i) x = 0) →
      ∃ t : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ t ∧
        (∀ x, codifferential e.isFrame (fun i y => t y i) x = 0) ∧
        (∀ x k, Manifold.frameCurl e.isFrame (fun i y => t y i) k x = f x k) ∧
        ∫ x, ∑ k, t x k ^ 2 ∂Manifold.frameVolume e.toFun ≤
          C * ∫ x, ∑ k, f x k ^ 2 ∂Manifold.frameVolume e.toFun := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_sq_le_signature e hπ
  refine ⟨C, hC0, fun f hf hdiv => ?_⟩
  set he := e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  obtain ⟨p, r, hp, hr, hSr, hpr⟩ := Manifold.FrameHodge.exists_signature_decomposition_smooth he
    (y := fun x => imQCLM (f x)) (Manifold.FrameHodge.contMDiff_imQCLM hf)
  obtain ⟨hdr, hh⟩ := Manifold.FrameHodge.frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hr hSr
  have hz := eq_zero_of_mem_harmonicForms e hπ hh
  set g := fun y => reCoord (p y) with hg_def
  set t := fun x => imCoords (p x) with ht_def
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g := reCoord.contMDiff.comp hp
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ t := imCoords.contMDiff.comp hp
  have hdg := Manifold.FrameHodge.contMDiff_frameDeriv_pi he hg
  have hc := Manifold.FrameHodge.contMDiff_frameCurl_pi he ht
  have hint : ∀ {u w : M → ℝ}, Continuous u → Continuous w → Integrable (fun x => u x * w x) ν :=
    fun hu hw => (hu.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : ∀ x, reCoord (r x) = -codifferential he (fun i y => t y i) x := fun x => by
    have h := congrArg reCoord (hpr x)
    rw [map_add, Manifold.FrameHodge.reCoord_signature he (hp.mdifferentiableAt (by simp)),
      Manifold.FrameHodge.reCoord_imQCLM] at h
    exact eq_neg_of_add_eq_zero_right h
  have hsum : ∀ x k, Manifold.frameDeriv e.toFun k g x +
      Manifold.frameCurl he (fun i y => t y i) k x = f x k := fun x k => by
    have h := congrArg (imCoord k) (hpr x)
    have h0 := congrFun (congrFun hz x) k
    simp only [Manifold.FrameHodge.imCoords_apply, Pi.zero_apply] at h0
    rwa [map_add, Manifold.FrameHodge.imCoord_signature he (hp.mdifferentiableAt (by simp)), h0,
      add_zero, Manifold.FrameHodge.imCoord_imQCLM] at h
  -- the exact part vanishes
  have hadj : ∀ {φ : M → ℝ} {b : M → Fin 3 → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
      ∫ x, φ x * codifferential he (fun i y => b y i) x ∂ν =
        ∫ x, ∑ k, Manifold.frameDeriv e.toFun k φ x * b x k ∂ν := fun {φ b} hφ hb => by
    have h := Manifold.FrameHodge.integral_inner_signature he
      (Manifold.FrameHodge.contMDiff_mk_zero hφ) (Manifold.FrameHodge.contMDiff_imQCLM hb)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      (h.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
    · simp [Manifold.FrameHodge.signature_imQCLM he (hb.mdifferentiableAt (by simp)),
        Manifold.FrameHodge.inner_eq_coord]
    · simp [Manifold.FrameHodge.signature_mk_zero he (hφ.mdifferentiableAt (by simp)),
        Manifold.FrameHodge.inner_eq_coord]
  have h1 := hadj hg hf
  simp only [hdiv, mul_zero, integral_zero] at h1
  have h2 := Manifold.FrameHodge.integral_sum_frameCurl_mul_eq_zero he ht hdg
    fun k y => Manifold.frameCurl_frameDeriv he hg k y
  have hd0 : ∀ x k, Manifold.frameDeriv e.toFun k g x = 0 := by
    have h0 := Manifold.FrameHodge.eq_zero_of_integral_inner_self he
      (d := fun x => imQCLM fun k => Manifold.frameDeriv e.toFun k g x)
      (imQCLM.continuous.comp hdg.continuous) (by
        have e1 : (fun x => ⟪imQCLM fun k => Manifold.frameDeriv e.toFun k g x,
            imQCLM fun k => Manifold.frameDeriv e.toFun k g x⟫) = fun x =>
            ∑ k, Manifold.frameDeriv e.toFun k g x * f x k -
            ∑ k, Manifold.frameCurl he (fun i y => t y i) k x *
              Manifold.frameDeriv e.toFun k g x := by
          funext x
          simp only [Manifold.FrameHodge.inner_eq_coord, Manifold.FrameHodge.reCoord_imQCLM,
            Manifold.FrameHodge.imCoord_imQCLM, mul_zero, zero_add, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by rw [← hsum x k]; ring
        rw [e1, integral_sub (integrable_finsetSum _ fun k _ =>
            hint (contMDiff_pi_space.1 hdg k).continuous (contMDiff_pi_space.1 hf k).continuous)
          (integrable_finsetSum _ fun k _ =>
            hint (contMDiff_pi_space.1 hc k).continuous (contMDiff_pi_space.1 hdg k).continuous),
          ← h1, h2, sub_zero])
    intro x k
    simpa using congrArg (imCoord k) (h0 x)
  -- the form is coclosed
  have hr1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => reCoord (r x) := reCoord.contMDiff.comp hr
  have h3 := hadj hr1 ht
  simp only [hdr, zero_mul, Finset.sum_const_zero, integral_zero] at h3
  have hre0 : ∀ x, codifferential he (fun i y => t y i) x = 0 := by
    have h0 := Manifold.FrameHodge.eq_zero_of_integral_inner_self he
      (d := fun x => mk (reCoord (r x)) 0)
      (Manifold.FrameHodge.contMDiff_mk_zero hr1).continuous (by
        refine (integral_congr_ae (g := fun x => -(reCoord (r x) *
          codifferential he (fun i y => t y i) x)) (ae_of_all _ fun x => ?_)).trans
            ((integral_neg _).trans (neg_eq_zero.2 h3))
        simp only [Manifold.FrameHodge.inner_mk, hre x]
        simp)
    intro x
    have h := congrArg reCoord (h0 x)
    rw [Manifold.FrameHodge.reCoord_mk, map_zero, hre x, neg_eq_zero] at h
    exact h
  have hcurl : ∀ x k, Manifold.frameCurl he (fun i y => t y i) k x = f x k := fun x k => by
    have h := hsum x k
    rwa [hd0, zero_add] at h
  refine ⟨t, ht, hre0, hcurl, (hC t ht).trans_eq ?_⟩
  simp only [hre0, hcurl, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]

end FarTopology.InstantonClosed

end
