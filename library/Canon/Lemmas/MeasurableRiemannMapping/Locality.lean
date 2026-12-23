/-
The coefficient of a solution on an open set and the holomorphy of transition maps.
-/
import Canon.Lemmas.MeasurableRiemannMapping.ChainRule
import Canon.Lemmas.MeasurableRiemannMapping.Locality.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Locality of the Beltrami equation

Two normalised solutions `F` and `G` have coefficients that agree almost everywhere on an open set
`U` exactly when `G ∘ F⁻¹` is holomorphic on `F '' U`.  In one direction the smoothed coefficients
agree eventually on smaller sets, so the transition maps of the smooth solutions are holomorphic
there and converge uniformly; in the other the chain rule gives the derivatives of `G` on `U`.

## Main results

* `MeasurableRiemann.differentiableOn_symm_trans`: equal coefficients give a holomorphic
  transition map.
* `MeasurableRiemann.coefficient_ae_eq_of_differentiableOn`: the converse.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {F G : ℂ ≃ₜ ℂ} {μ ν p r : ℂ → ℂ} {U : Set ℂ}

/-- **Converse of locality.**  Where the transition map of two normalised solutions is
holomorphic, their coefficients agree almost everywhere. -/
theorem coefficient_ae_eq_of_differentiableOn (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hνm : AEStronglyMeasurable ν volume) (hνb : ∀ᵐ z, ‖ν z‖ ≤ k)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : HasWeakWirtinger F p fun z => μ z * p z)
    (G0 : G 0 = 0) (G1 : G 1 = 1) (hG : HasWeakWirtinger G r fun z => ν z * r z)
    (hU : IsOpen U) (hh : DifferentiableOn ℂ (fun w => G (F.symm w)) (F '' U)) :
    ∀ᵐ z, z ∈ U → μ z = ν z := by
  have hFqc : IsNormalisedQC k F := ⟨F0, F1, μ, p, hμm, hμb, hF⟩
  obtain ⟨a, ha⟩ := hFqc.exists_isSmoothApproximation h₀ h₁ hF
  set h : ℂ → ℂ := fun w => G (F.symm w) with hdef
  have hV : IsOpen (F '' U) := F.isOpenMap _ hU
  have local_eq : ∀ z₀ ∈ U, ∃ s > 0, ∀ᵐ z, z ∈ ball z₀ s → μ z = ν z := by
    intro z₀ hz₀
    obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hV _ (mem_image_of_mem F hz₀)
    set b : ContDiffBump (F z₀) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
    obtain ⟨s, hs, hsF⟩ := Metric.continuousAt_iff.1
      (F.continuous.continuousAt (x := z₀)) (ρ / 4) (by positivity)
    set Ψ : ℂ → ℂ := fun w => b w • h w
    have hsupp : tsupport b ⊆ F '' U := by
      rw [b.tsupport_eq]
      exact (closedBall_subset_ball (by show ρ / 2 < ρ; linarith)).trans hρV
    have hh1 : ContDiffOn ℝ 1 h (F '' U) := (hh.contDiffOn hV).restrict_scalars ℝ
    have hΨ : ContDiff ℝ 1 Ψ := contDiff_iff_contDiffAt.2 fun w => by
      by_cases hw : w ∈ F '' U
      · exact b.contDiff.contDiffAt.smul (hh1.contDiffAt (hV.mem_nhds hw))
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hw (hsupp h)] with x hx
        simp [Ψ, hx]
    have hΨc : HasCompactSupport Ψ := b.hasCompactSupport.smul_right
    obtain ⟨c1, c2⟩ := continuous_wirtinger_of_contDiff hΨ
    obtain ⟨M, hM⟩ := c1.bounded_above_of_compact_support (hΨc.mono' fun w hw =>
      by_contra fun h => hw (wirtinger_of_notMem_tsupport h).1)
    obtain ⟨N, hN⟩ := c2.bounded_above_of_compact_support (hΨc.mono' fun w hw =>
      by_contra fun h => hw (wirtinger_of_notMem_tsupport h).2)
    have hW := ha.hasWeakWirtinger_comp hΨ (M := max M N) fun w =>
      ⟨(hM w).trans (le_max_left _ _), (hN w).trans (le_max_right _ _)⟩
    set B : Set ℂ := ball z₀ s
    have hΨh : ∀ z ∈ B, Ψ =ᶠ[𝓝 (F z)] h := fun z hz => by
      filter_upwards [b.eventuallyEq_one_of_mem_ball (hsF hz)] with w hw
      simp [Ψ, hw]
    have hΨG : ∀ z ∈ B, Ψ (F z) = G z := fun z hz => by
      rw [(hΨh z hz).eq_of_nhds, hdef]
      simp
    have hΨbar : ∀ z ∈ B, wirtingerBar Ψ (F z) = 0 := fun z hz => by
      rw [(wirtinger_congr (hΨh z hz)).2]
      exact (wirtinger_of_differentiableAt (hh.differentiableAt
        (hV.mem_nhds (hρV ((hsF hz).trans (by linarith)))))).2
    have key : ∀ {f₁ f₂ : ℂ → ℂ}, (∀ K : Set ℂ, IsCompact K → MemLp f₁ 2 (volume.restrict K)) →
        (∀ K : Set ℂ, IsCompact K → MemLp f₂ 2 (volume.restrict K)) →
        (∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∫ z, f₁ z * φ z = ∫ z, f₂ z * φ z) → ∀ᵐ z, z ∈ B → f₁ z = f₂ z := by
      intro f₁ f₂ hf₁ hf₂ hint
      have h := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun z => f₁ z - f₂ z)
        (isOpen_ball (x := z₀) (ε := s)) (((locallyIntegrable_of_memLp_compacts hf₁).sub
          (locallyIntegrable_of_memLp_compacts hf₂)).locallyIntegrableOn _)
        fun φ hφ hc hs' => by
          have hc' : HasCompactSupport fun z => (φ z : ℂ) := hc.comp_left ofReal_zero
          have hφ' : ContDiff ℝ ∞ fun z => (φ z : ℂ) := ofRealCLM.contDiff.comp hφ
          have e := hint _ hφ' hc'
            ((closure_mono fun z hz => by simpa using hz).trans hs')
          have i1 := (memLp_continuous_mul hφ'.continuous hc' hf₁).2
          have i2 := (memLp_continuous_mul hφ'.continuous hc' hf₂).2
          simp only [smul_sub, real_smul]
          rw [integral_sub i1 i2, sub_eq_zero]
          simpa only [mul_comm] using e
      filter_upwards [h] with z hz hzB using sub_eq_zero.1 (hz hzB)
    have hlhs : ∀ w : ℂ → ℂ, tsupport w ⊆ B → ∫ z, Ψ (F z) * w z = ∫ z, G z * w z :=
      fun w hw => integral_congr_ae (Eventually.of_forall fun z => by
        by_cases hz : z ∈ tsupport w
        · simp only [hΨG z (hw hz)]
        · simp [image_eq_zero_of_notMem_tsupport hz])
    have hsub : ∀ φ : ℂ → ℂ, tsupport φ ⊆ B →
        tsupport (wirtinger φ) ⊆ B ∧ tsupport (wirtingerBar φ) ⊆ B := fun φ hφ =>
      ⟨(closure_minimal (fun z (hz : z ∈ support (wirtinger φ)) => by_contra fun h =>
          mem_support.1 hz (wirtinger_of_notMem_tsupport h).1) (isClosed_tsupport φ)).trans hφ,
      (closure_minimal (fun z (hz : z ∈ support (wirtingerBar φ)) => by_contra fun h =>
          mem_support.1 hz (wirtinger_of_notMem_tsupport h).2) (isClosed_tsupport φ)).trans hφ⟩
    have e1 := key hG.memLp_left hW.memLp_left fun φ hφ hc hs' => neg_injective
      (((hG.integral_left φ hφ hc).symm.trans (hlhs _ (hsub φ hs').1).symm).trans
        (hW.integral_left φ hφ hc))
    have e2 := key hG.memLp_right hW.memLp_right fun φ hφ hc hs' => neg_injective
      (((hG.integral_right φ hφ hc).symm.trans (hlhs _ (hsub φ hs').2).symm).trans
        (hW.integral_right φ hφ hc))
    refine ⟨s, hs, ?_⟩
    filter_upwards [e1, e2, IsNormalisedQC.ae_ne_zero h₀ h₁ hνm hνb G0 G1 hG]
      with z h1 h2 hne hz
    have h1' := h1 hz
    have h2' := h2 hz
    rw [hΨbar z hz, zero_mul, add_zero] at h1' h2'
    refine (mul_right_cancel₀ hne ?_).symm
    rw [h2', h1']
    ring
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [Classical.not_imp, mem_ofPred_eq] at hx
  obtain ⟨s, hs, hs'⟩ := local_eq x hx.1
  refine ⟨{z | ¬(z ∈ U → μ z = ν z)} ∩ ball x s, inter_mem_nhdsWithin _ (ball_mem_nhds _ hs), ?_⟩
  rw [ae_iff] at hs'
  refine measure_mono_null (fun z hz => ?_) hs'
  simp only [mem_inter_iff, mem_ofPred_eq, Classical.not_imp] at hz ⊢
  exact ⟨hz.2, hz.1.2⟩

end MeasurableRiemann
