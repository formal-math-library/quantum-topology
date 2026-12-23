import Canon.Lemmas.TopologicalTheories.InstantonClosed.KernelGap
import Canon.Lemmas.Manifold.FrameHodge.Harmonic

/-!
# Primitives of exact two-forms

On a closed three-manifold with a frame an exact two-form has a primitive in `L⁶` whose norm is
bounded by the norm of the two-form in square mean: the primitive which is coclosed and orthogonal
to the harmonic forms.

## Main result

* `Manifold.FrameHodge.exists_frameCurl_eq_eLpNorm_le`
-/

open Set MeasureTheory Quaternion Module
open SeibergWitten (imQCLM)
open scoped ContDiff ENNReal NNReal

namespace Manifold.FrameHodge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A solution of class `L²_1` with smooth right hand side is smooth. -/
theorem exists_contMDiff_of_signatureLp (he : IsLocalFrameOn I E ∞ e univ)
    (v : ↥(frameSobolevJets ℍ[ℝ] he)) {k : M → ℍ[ℝ]} (hk : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ k)
    (hv : ⇑(signatureLp he v) =ᵐ[frameVolume e] k) :
    ∃ p : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p ∧
      ⇑(SeibergWitten.jetValue he ℍ[ℝ] v) =ᵐ[frameVolume e] p ∧ ∀ x, signature he p x = k x := by
  obtain ⟨p, hp, hvp, hSp⟩ := exists_contMDiff_ae_eq_of_weak he (h := fun x => (v.1 x).1)
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp_memLp' (Lp.memLp v.1)) hk fun φ hφ => by
    rw [← integral_inner_signatureAt he v hφ]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_signatureLp he v, hv] with x h1 h2
    rw [← h1, h2]
  exact ⟨p, hp, (SeibergWitten.coeFn_jetValue he v).trans hvp, hSp⟩

/-- The exterior derivative of one-forms is symmetric. -/
theorem integral_sum_mul_frameCurl_comm (he : IsLocalFrameOn I E ∞ e univ) {a b : M → Fin 3 → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ∫ x, ∑ k, a x k * frameCurl he (fun i y => b y i) k x ∂frameVolume e =
      ∫ x, ∑ k, b x k * frameCurl he (fun i y => a y i) k x ∂frameVolume e := by
  have h := integral_inner_signature he (contMDiff_imQCLM ha) (contMDiff_imQCLM hb)
  simpa only [signature_imQCLM he (ha.mdifferentiableAt (by simp)),
    signature_imQCLM he (hb.mdifferentiableAt (by simp)), inner_eq_coord, reCoord_mk, imCoord_mk,
    reCoord_imQCLM, imCoord_imQCLM, zero_mul, mul_zero, zero_add,
    mul_comm (frameCurl he (fun i y => a y i) _ _)] using h

/-- **An exact two-form has a small primitive**: its norm in `L⁶` is bounded by the norm of the
two-form in square mean. -/
theorem exists_frameCurl_eq_eLpNorm_le (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ≥0, ∀ a : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      ∃ b : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b ∧
        (∀ k x, frameCurl he (fun i y => b y i) k x = frameCurl he (fun i y => a y i) k x) ∧
          eLpNorm b 6 (frameVolume e) ≤
            C * eLpNorm (fun x k => frameCurl he (fun i y => a y i) k x) 2 (frameVolume e) := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ]) he
  have := isLocallyFiniteMeasure_frameVolume he
  have hT := compactResolvent_signatureLp he
  obtain ⟨C₁, hC₁, h₁⟩ := FarTopology.InstantonClosed.exists_norm_le_of_orthogonal_ker hT
  obtain ⟨C₂, hC₂, h₂⟩ := hT.exists_norm_le
  obtain ⟨C₃, h₃⟩ := SobolevEmbedding.exists_eLpNorm_fst_le_jet (V := ℍ[ℝ]) hE he (p := 6) le_rfl
  refine ⟨‖imCoords‖₊ * C₃ * (C₂ * (1 + C₁)).toNNReal * ‖imQCLM‖₊, fun a ha => ?_⟩
  set β : M → Fin 3 → ℝ := fun x k => frameCurl he (fun i y => a y i) k x
  have hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β := contMDiff_frameCurl_pi he ha
  have hy := contMDiff_imQCLM hβ
  have hy2 : MemLp (fun x => imQCLM (β x)) 2 (frameVolume e) :=
    hy.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the form is orthogonal to the kernel
  obtain ⟨v, hv, hv0⟩ := hT.exists_apply_eq (y := hy2.toLp _) fun v hv => by
    obtain ⟨q, hq, hvq, hSq⟩ := exists_contMDiff_of_signatureLp he v (k := fun _ => 0)
      contMDiff_const (by rw [hv]; exact Lp.coeFn_zero ℍ[ℝ] 2 (frameVolume e))
    obtain ⟨-, hh⟩ := frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq
    rw [mem_harmonicForms] at hh
    rw [L2.inner_def, ← integral_sum_frameCurl_mul_eq_zero he ha hh.1 hh.2.1]
    refine integral_congr_ae ?_
    filter_upwards [hvq, hy2.coeFn_toLp] with x h1 h2
    rw [h1, h2, inner_eq_coord, reCoord_imQCLM, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ => by rw [imCoord_imQCLM, mul_comm]; rfl
  obtain ⟨p, hp, hvp, hSp⟩ := exists_contMDiff_of_signatureLp he v hy
    (by rw [hv]; exact hy2.coeFn_toLp)
  have hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => imCoords (p x) := imCoords.contMDiff.comp hp
  have hg : ContMDiff I 𝓘(ℝ) ∞ fun x => reCoord (p x) := reCoord.contMDiff.comp hp
  have hdg := contMDiff_frameDeriv_pi he hg
  have hsum (k : Fin 3) (x : M) : frameDeriv e k (fun y => reCoord (p y)) x +
      frameCurl he (fun i y => imCoords (p y) i) k x = β x k := by
    have h := congrArg (imCoord k) (hSp x)
    rwa [imCoord_signature he (hp.mdifferentiableAt (by simp)), imCoord_imQCLM] at h
  -- the function is locally constant
  have h0 : ∀ x, imQCLM (fun k => frameDeriv e k (fun y => reCoord (p y)) x) = 0 := by
    refine eq_zero_of_integral_inner_self he (imQCLM.continuous.comp hdg.continuous) ?_
    have hcl := fun k y => frameCurl_frameDeriv he hg k y
    have hint {u : M → Fin 3 → ℝ} (hu : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ u) : Integrable
        (fun x => ∑ k, u x k * frameDeriv e k (fun y => reCoord (p y)) x) (frameVolume e) :=
      (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hu.continuous).mul
        ((continuous_apply k).comp hdg.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h3 := integral_sub (hint hβ) (hint (contMDiff_frameCurl_pi he hb))
    rw [integral_sum_frameCurl_mul_eq_zero he ha hdg hcl,
      integral_sum_frameCurl_mul_eq_zero he hb hdg hcl, sub_zero] at h3
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h3
    simp only [inner_eq_coord, reCoord_imQCLM, imCoord_imQCLM, mul_zero, zero_add,
      ← Finset.sum_sub_distrib, ← hsum]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨_, hb, fun k x => ?_, ?_⟩
  · have h := congrArg (imCoord k) (h0 x)
    rw [imCoord_imQCLM, map_zero] at h
    simpa only [h, zero_add] using hsum k x
  have hL {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] (L : V →L[ℝ] W) (u : M → V) (r : ℝ≥0∞) :
      eLpNorm (fun x => L (u x)) r (frameVolume e) ≤ ‖L‖₊ * eLpNorm u r (frameVolume e) :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => L.le_opNNNorm _) _
  have hv1 : ‖v‖ ≤ C₂ * (1 + C₁) * ‖signatureLp he v‖ := by
    have := mul_le_mul_of_nonneg_left (h₁ v hv0) hC₂
    linarith [h₂ v]
  have hv2 : ‖v‖ₑ ≤ (C₂ * (1 + C₁)).toNNReal * ‖signatureLp he v‖ₑ := by
    have := ENNReal.ofReal_le_ofReal hv1
    rwa [ENNReal.ofReal_mul (by positivity), ofReal_norm, ofReal_norm] at this
  have hv3 : ‖v‖ₑ = eLpNorm (v.1 : M → ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 (frameVolume e) := Lp.enorm_def v.1
  rw [hv, Lp.enorm_toLp, hv3] at hv2
  calc eLpNorm (fun x => imCoords (p x)) 6 (frameVolume e)
      ≤ ‖imCoords‖₊ * eLpNorm p 6 (frameVolume e) := hL _ _ _
    _ = ‖imCoords‖₊ * eLpNorm (fun x => (v.1 x).1) 6 (frameVolume e) := by
        rw [eLpNorm_congr_ae (hvp.symm.trans (SeibergWitten.coeFn_jetValue he v))]
    _ ≤ ‖imCoords‖₊ * (C₃ * ((C₂ * (1 + C₁)).toNNReal *
          (‖imQCLM‖₊ * eLpNorm β 2 (frameVolume e)))) := by
        gcongr
        exact (h₃ v).2.trans (mul_le_mul' le_rfl (hv2.trans (mul_le_mul' le_rfl (hL _ _ _))))
    _ = _ := by
        push_cast
        ring

end Manifold.FrameHodge
