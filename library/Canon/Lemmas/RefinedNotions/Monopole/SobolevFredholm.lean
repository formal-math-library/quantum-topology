/-
The derivative of the vector field on the blow-up at a critical point is a Fredholm operator with
discrete real spectrum.
-/
import Canon.Lemmas.RefinedNotions.Monopole.RealEigenvalues
import Canon.Lemmas.RefinedNotions.Monopole.SobolevSpectrum

/-!
# Fredholm operators at the critical points

The inclusions of the Sobolev completions of the tangent space are compact.  At a critical point of
the blow-up the spectrum of the derivative of the vector field is real and discrete.  So the
derivative is a Fredholm operator of index zero from `T_(k+1)` to `T_k`.

## Main results

* `RefinedNotions.Monopole.isCompactOperator_sobolevInclusion`: compact inclusions.
* `RefinedNotions.Monopole.finite_sobolevSpectrum`: the spectrum is discrete.
* `RefinedNotions.Monopole.isFredholm_sobolevDerivative`: the Fredholm property.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace RefinedNotions.Monopole

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {c : BlownUp Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

variable (he) in
/-- The smooth variations held by smooth sections. -/
def heldVariation (hc : IsConfiguration e c) :
    FrameFields he SpinorPair →ₗ[ℝ] tangentSpace he hc where
  toFun V := ⟨_, isTangent_toTangent he hc (isSmoothExtended_symm V.contMDiff).2⟩
  map_add' V W := Subtype.ext (by
    have h := toTangent_heldPair he hc ((tangentSpace he hc).add_mem
      (isTangent_toTangent he hc (isSmoothExtended_symm V.contMDiff).2)
        (isTangent_toTangent he hc (isSmoothExtended_symm W.contMDiff).2))
    rw [map_add, heldPair_toTangent, heldPair_toTangent] at h
    exact (congrArg (fun w : Extended Y => toTangent e c w.2) ((congrArg extendedSection.symm
      (FrameFields.coe_add V W)).trans (map_add extendedSection.symm _ _))).trans h)
  map_smul' r V := Subtype.ext (by
    have h := toTangent_heldPair he hc ((tangentSpace he hc).smul_mem r
      (isTangent_toTangent he hc (isSmoothExtended_symm V.contMDiff).2))
    rw [map_smul, heldPair_toTangent] at h
    exact (congrArg (fun w : Extended Y => toTangent e c w.2) ((congrArg extendedSection.symm
      (FrameFields.coe_smul r V)).trans (map_smul extendedSection.symm _ _))).trans h)

omit [T2Space Y] in
/-- The extension of the variations held by sections to the completions. -/
private theorem exists_extension {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction e.isFrame u)}
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) (hc : IsConfiguration e.toFun c)
    (k : ℕ) (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ V : FrameFields e.isFrame SpinorPair,
      tangentNorm e.toFun k (toTangent e.toFun c (extendedSection.symm ⇑V).2) ≤
        C * ‖hT.embed k V‖) :
    ∃ P : UniformSpace.Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      SobolevTangent e.isFrame u hc k, ∀ V, P (hT.embed k V) =
        toSobolev e.isFrame u hc k (heldVariation e.isFrame hc V) := by
  obtain ⟨C, -, hC⟩ := h
  exact ⟨(toSobolev e.isFrame u hc k ∘ₗ heldVariation e.isFrame hc).extendOfNorm (hT.embed k),
    LinearMap.extendOfNorm_eq (hT.denseRange_embed k)
      ⟨C, fun V => (norm_toSobolev_le _).trans (hC V)⟩⟩

include hu hu0 in
/-- **The inclusions of the completions are compact.** -/
theorem isCompactOperator_sobolevInclusion (hc : IsConfiguration e c) (k : ℕ) :
    IsCompactOperator (sobolevInclusion he u hc k) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨P, hP⟩ := exists_extension hT hc k (exists_tangentNorm_toTangent_le hu hu0 hT hc k)
  obtain ⟨B, hB0, hB⟩ := exists_norm_embed_le hu hu0 hT hc (k + 1)
  refine isCompactOperator_of_denseRange (K := P ∘L hT.inclusion) (C := B)
    (hT.isCompactOperator_inclusion.clm_comp P) (denseRange_toSobolev (k := k + 1)) fun v hv => ?_
  obtain ⟨g, hg, h⟩ := exists_tangentNorm_sub_lt (u := u) (k := k + 1) v (sub_pos.2 hv)
  rw [add_sub_cancel] at h
  have hg' := isTangent_of_isOrbitTangent hc hn hg
  have hw := (tangentSpace e.isFrame hc).sub_mem v.2 hg'
  refine ⟨hT.embed (k + 1) (pairSection e.isFrame (isSmoothField_heldPair hc hw)),
    (hB _ hw).trans (mul_le_of_le_one_right hB0 h.le), ?_⟩
  have h1 : heldVariation e.isFrame hc (pairSection e.isFrame (isSmoothField_heldPair hc hw)) =
      v - ⟨g, hg'⟩ := Subtype.ext ((congrArg (fun w : Extended Y => toTangent e.toFun c w.2)
    (extendedSection.symm_apply_apply _)).trans (toTangent_heldPair e.isFrame hc hw))
  rw [ContinuousLinearMap.comp_apply, hT.inclusion_embed, hP, sobolevInclusion_toSobolev, h1,
    map_sub, toSobolev_eq_zero (v := ⟨g, hg'⟩) hg, sub_zero]

section Spectrum

variable [ConnectedSpace Y] (hq : IsTame he u q) (hc : IsCriticalPoint he u q c) {k : ℕ}

/-- **The spectrum is real.** -/
theorem im_eq_zero_of_mem_sobolevSpectrum {z : ℂ} (hz : z ∈ sobolevSpectrum hu hu0 hq hc k) :
    z.im = 0 :=
  ((mem_sobolevSpectrum_iff hu hu0 hq hc).1 hz).im_eq_zero hu hu0 hq hc

/-- **The spectrum is discrete**: a bounded set contains finitely many of its points. -/
theorem finite_sobolevSpectrum (R : ℝ) :
    (sobolevSpectrum hu hu0 hq hc k ∩ closedBall 0 R).Finite := by
  refine ((((finite_eigenvalues hu hu0 hq hc (-R) R).image ((↑) : ℝ → ℂ))).insert 0).subset ?_
  rintro z ⟨hz, hR⟩
  refine or_iff_not_imp_left.2 fun hz0 => ?_
  have h0 := im_eq_zero_of_mem_sobolevSpectrum hu hu0 hq hc hz
  obtain ⟨v, w, hv, hw, h1, h2, h3⟩ :=
    ((mem_sobolevSpectrum_iff hu hu0 hq hc).1 hz).exists_eq hu hu0 hq hc hz0
  rw [h0, zero_smul, sub_zero] at h2
  rw [h0, zero_smul, add_zero] at h3
  refine ⟨z.re, ⟨abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hR)), ?_⟩,
    Complex.ext rfl h0.symm⟩
  by_cases hv0 : v = 0
  · exact ⟨w, hw, fun hw0 => h1 ⟨hv0, hw0⟩, h3⟩
  · exact ⟨v, hv, hv0, h2⟩

/-- **The derivative of the vector field at a critical point is a Fredholm operator** of index zero
from `T_(k+1)` to `T_k`. -/
theorem isFredholm_sobolevDerivative :
    (sobolevDerivative hu hu0 hq hc k).IsFredholm ∧
      (sobolevDerivative hu hu0 hq hc k).toLinearMap.index = 0 := by
  obtain ⟨r, hr, h⟩ := (Icc_infinite (zero_lt_one' ℝ)).exists_notMem_finite
    ((finite_sobolevSpectrum hu hu0 hq hc (k := k) 1).preimage Complex.ofReal_injective.injOn)
  refine isFredholm_of_notMem_complexSpectrum (isCompactOperator_sobolevInclusion hu hu0 hc.1 k)
    (r := r) fun h0 => h ⟨h0, mem_closedBall_zero_iff.2 ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact hr.2

end Spectrum

end RefinedNotions.Monopole
