/-
Constant phases on the triples of class `L²_1`.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.IsolatedOrbit
import Canon.Lemmas.SeibergWitten.Compactness.Cover
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole
import Canon.Lemmas.SeibergWitten.GaugeGroup.Regularity
import Canon.Lemmas.SeibergWitten.Generic.Piece
import Canon.Lemmas.SeibergWitten.Invariance.Spaces

/-!
# Constant phases and the zeros in the slice

Multiplication of the spinor by `i` generates rotations of the triples.  A rotation is the gauge
transformation by a constant, so it keeps the zeros whose function vanishes and the coordinates
of their one-forms.

## Main results

* `SeibergWitten.exists_tripleJetPhase`: the generator.
* `SeibergWitten.rotatePhase_slice_zero`: rotations keep the zeros without function.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open Manifold.SobolevEmbedding ParametrisedTransversality
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Multiplying by `i` twice changes the sign. -/
theorem spinorSMul_I_I_of_sum_sq {n : Fin 3 → ℝ} (hn : ∑ j, n j ^ 2 = 1) (ψ : ℍ[ℝ]) :
    spinorSMul n Complex.I (spinorSMul n Complex.I ψ) = -ψ := by
  rw [Fin.sum_univ_three] at hn
  simp [spinorSMul_I, mul_assoc, imQ_mul_imQ_of_unit hn]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- Two configurations with one one-form are co-closed together. -/
theorem coclosed_of_form_eq {c c' : Configuration he}
    (h : ∀ᵐ x ∂frameVolume e,
      ∑ i, (((c.1 x).2 i).2 i + frameDivergence he i x * (c.1 x).1.2 i) = 0)
    (heq : ∀ᵐ x ∂frameVolume e, (c'.1 x).1.2 = (c.1 x).1.2) :
    ∀ᵐ x ∂frameVolume e,
      ∑ i, (((c'.1 x).2 i).2 i + frameDivergence he i x * (c'.1 x).1.2 i) = 0 := by
  obtain ⟨P, hP⟩ := exists_jetComp he (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hP' : ∀ f : Configuration he, ∀ᵐ x ∂frameVolume e,
      (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2) := fun f => (hP f).mono fun x hx => hx
  have hPeq : P c' = P c := eq_of_fst_ae_eq (by
    filter_upwards [hP' c, hP' c', heq] with x h1 h2 h3
    rw [h1, h2]
    exact h3)
  have h1 := (coclosed_iff hP' c).1 h
  rw [← hPeq] at h1
  exact (coclosed_iff hP' c').2 h1

/-- Zeros without function are co-closed monopoles, for any projection to the pairs. -/
theorem isMonopole_and_coclosed_of_sliceEquation {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {J : ↥(frameSobolevJets V₈ he)} (hf : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (h0 : ∀ᵐ x ∂frameVolume e, sliceEquation he u η x (J.1 x) = 0) :
    IsMonopole he u η (p J) ∧ ∀ᵐ x ∂frameVolume e,
      ∑ i, ((((p J).1 x).2 i).2 i + frameDivergence he i x * ((p J).1 x).1.2 i) = 0 := by
  obtain ⟨ι, hι⟩ := exists_jetComp he pairToTriple
  exact isMonopole_of_sliceEquation hp (ι := ι) (fun c => (hι c).mono fun x hx => hx) hf h0

/-- Co-closed monopoles without function are zeros. -/
theorem sliceEquation_eq_zero_of_isMonopole {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {J : ↥(frameSobolevJets V₈ he)} (hf : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (hmon : IsMonopole he u η (p J)) (hdiv : ∀ᵐ x ∂frameVolume e,
      ∑ i, ((((p J).1 x).2 i).2 i + frameDivergence he i x * ((p J).1 x).1.2 i) = 0) :
    ∀ᵐ x ∂frameVolume e, sliceEquation he u η x (J.1 x) = 0 := by
  obtain ⟨ι, hι⟩ := exists_jetComp he pairToTriple
  replace hι : ∀ c : Configuration he, ∀ᵐ x ∂frameVolume e,
      (ι c).1 x = pairJetToTriple (c.1 x) := fun c => (hι c).mono fun x hx => hx
  rw [eq_comp_of_function_eq_zero hp hι hf]
  filter_upwards [hι (p J), hmon, hdiv] with x h1 h2 h3
  rw [h1, sliceEquation_pairJetToTriple, h2, h3]
  simp

/-- **The generator of the phases** on triples. -/
theorem exists_tripleJetPhase
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    ∃ Jp : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he),
      (∀ J, ∀ᵐ x ∂frameVolume e, ((Jp J).1 x).1 =
        (spinorSMul (direction he u x) Complex.I (J.1 x).1.1, 0, 0)) ∧
      ∀ J, Jp (Jp (Jp J)) = -Jp J := by
  obtain ⟨T, hT⟩ := exists_jetPhase he (contMDiff_direction he u hu.1 hu.2)
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  obtain ⟨ι, hι⟩ := exists_jetComp he pairToTriple
  let Jp := ι ∘L ((coclosedSlice he).subtypeL ∘L (T ∘L p))
  have hJp : ∀ J, ∀ᵐ x ∂frameVolume e, ((Jp J).1 x).1 =
      (spinorSMul (direction he u x) Complex.I (J.1 x).1.1, 0, 0) := fun J => by
    filter_upwards [hι ((T (p J) : coclosedSlice he) : Configuration he), hT (p J), hp J]
      with x h1 h2 h3
    show ((ι ((T (p J) : coclosedSlice he) : Configuration he)).1 x).1 = _
    rw [h1, h2, h3]
    rfl
  refine ⟨Jp, hJp, fun J => sub_eq_zero.1 (frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ ?_)⟩
  filter_upwards [Lp.coeFn_sub (Jp (Jp (Jp J))).1 (-Jp J : ↥(frameSobolevJets V₈ he)).1,
    hJp (Jp (Jp J)), hJp (Jp J), hJp J, Lp.coeFn_neg (Jp J).1] with x h1 h2 h3 h4 h5
  have h5' : ((-Jp J : ↥(frameSobolevJets V₈ he)).1) x = -((Jp J).1 x) := h5
  rw [Submodule.coe_sub, h1, Pi.sub_apply, h5', Prod.fst_sub, Prod.fst_neg, h2, h3, h4,
    spinorSMul_I_I_of_sum_sq (sum_sq_direction he u (hu.2 x))]
  simp [spinorSMul_I]

omit [T2Space M] [CompactSpace M] in
/-- The value of a rotated triple. -/
theorem coeFn_rotatePhase {Jp : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hJp : ∀ J, ∀ᵐ x ∂frameVolume e, ((Jp J).1 x).1 =
      (spinorSMul (direction he u x) Complex.I (J.1 x).1.1, 0, 0))
    (hu : ∀ x, u x ≠ 0) (c : ℂ) (J : ↥(frameSobolevJets V₈ he)) :
    ∀ᵐ x ∂frameVolume e, ((rotatePhase Jp c J).1 x).1 =
      (spinorSMul (direction he u x) c (J.1 x).1.1, (J.1 x).1.2) := by
  have he' : rotatePhase Jp c J = J + c.im • Jp J + (1 - c.re) • Jp (Jp J) := rfl
  filter_upwards [hJp J, hJp (Jp J), Lp.coeFn_add (J.1 + c.im • (Jp J).1)
      ((1 - c.re) • (Jp (Jp J)).1), Lp.coeFn_add J.1 (c.im • (Jp J).1),
    Lp.coeFn_smul c.im (Jp J).1, Lp.coeFn_smul (1 - c.re) (Jp (Jp J)).1]
    with x h1 h2 h3 h4 h5 h6
  rw [he', Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, h3,
    Pi.add_apply, h4, Pi.add_apply, h5, h6]
  simp only [Pi.smul_apply, Prod.fst_add, Prod.smul_fst, h2, h1,
    spinorSMul_I_I_of_sum_sq (sum_sq_direction he u (hu x))]
  refine Prod.ext ?_ (by simp [Prod.ext_iff])
  simp [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul]
  module

/-- **Rotations keep the zeros without function**: the rotated triple is the image of the pair by
a constant gauge transformation, a zero without function with the same one-form. -/
theorem rotatePhase_slice_zero (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {Jp : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hJp : ∀ J, ∀ᵐ x ∂frameVolume e, ((Jp J).1 x).1 =
      (spinorSMul (direction he u x) Complex.I (J.1 x).1.1, 0, 0))
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {J : ↥(frameSobolevJets V₈ he)}
    (hf : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (h0 : ∀ᵐ x ∂frameVolume e, sliceEquation he u η x (J.1 x) = 0) {c : ℂ} (hc : ‖c‖ = 1) :
    GaugeEquivalent he u (p J) (p (rotatePhase Jp c J)) ∧
      (∀ᵐ x ∂frameVolume e, ((rotatePhase Jp c J).1 x).1.2.2 = 0) ∧
      ∀ᵐ x ∂frameVolume e, sliceEquation he u η x ((rotatePhase Jp c J).1 x) = 0 := by
  set J' := rotatePhase Jp c J
  have hv : ∀ᵐ x ∂frameVolume e, (J'.1 x).1 =
      (spinorSMul (direction he u x) c (J.1 x).1.1, (J.1 x).1.2) :=
    coeFn_rotatePhase hJp hu.2 c J
  have hf' : ∀ᵐ x ∂frameVolume e, (J'.1 x).1.2.2 = 0 := by
    filter_upwards [hv, hf] with x h1 h2
    rw [h1, ← h2]
  have hgauge : GaugeEquivalent he u (p J) (p J') := by
    refine ⟨fun _ => conj c, isGaugeTransformation_of_smooth he contMDiff_const
      (fun _ => by rw [RCLike.norm_conj, hc]), hu,
      fun i => frameDeriv e i fun _ => conj c,
      fun i => isWeakFrameDeriv_frameDeriv he i contMDiff_const, ?_⟩
    filter_upwards [hv, hp J, hp J'] with x h1 h2 h3
    rw [h3, h2]
    simp only [pairOfJet, h1, tripleToPair_apply]
    refine ⟨?_, fun i => by simp [Manifold.frameDeriv_fun_const]⟩
    rw [Complex.inv_eq_conj (by rw [RCLike.norm_conj, hc]), Complex.conj_conj]
  refine ⟨hgauge, hf', ?_⟩
  obtain ⟨hmon, hdiv⟩ := isMonopole_and_coclosed_of_sliceEquation hp hf h0
  refine sliceEquation_eq_zero_of_isMonopole hp hf' ((hgauge.isMonopole_iff hE).1 hmon)
    (coclosed_of_form_eq hdiv ?_)
  filter_upwards [hp J, hp J', hv] with x h1 h2 h3
  rw [h1, h2]
  simp [pairOfJet, h3]

end SeibergWitten

end
