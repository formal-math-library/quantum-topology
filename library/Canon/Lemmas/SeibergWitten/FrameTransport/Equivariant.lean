/-
The transported equations are equivariant under the gauge group.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.Gauge
import Canon.Lemmas.SeibergWitten.FrameTransport.Symmetric
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole

/-!
# Gauge equivariance of the transported equations

A gauge transformation keeps the form row of the transported equations and multiplies their
spinor row by its conjugate.  The weight commutes with this, so it holds for the polynomial on the
configurations of the reference frame which gives the equations of the second one.

## Main results

* `SeibergWitten.coeFn_monopoleValue_gauge`: the equivariance.
-/

open MeasureTheory Set Module Quaternion Manifold Filter
open scoped Manifold ContDiff ENNReal ComplexConjugate

noncomputable section

namespace SeibergWitten

/-- The weight commutes with the complex multiples of the spinor. -/
theorem weightedRow_spinorSMul (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (n : Fin 3 → ℝ) (z : ℂ)
    (s : ℍ[ℝ] × (Fin 3 → ℝ)) :
    weightedRow A ρ (spinorSMul n z s.1, s.2) =
      (spinorSMul n z (weightedRow A ρ s).1, (weightedRow A ρ s).2) :=
  Prod.ext (spinorSMul_smul n z ρ s.1).symm rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {u u' : (x : M) → TangentSpace I x}

omit [T2Space M] [CompactSpace M] in
/-- The polynomial is the weighted map of the second frame on transported jets. -/
theorem coeFn_monopoleValue_transport (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    (hdir : direction he' u' = direction he u)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {F₀ : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hF₀ : ⇑F₀ =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x 0)
    {L : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : ∀ c, ⇑(L c) =ᵐ[frameVolume e] fun x => transportLinear he he' u' x (c.1 x))
    {Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
      fun x => transportQuadratic he e' (direction he u x) x (c.1 x).1 (h.1 x).1)
    (c : Configuration he) :
    ⇑(F₀ + L c + Q c c) =ᵐ[frameVolume e] fun x =>
      weightedRow (frameMatrix he e' x) (frameRatio he e' x)
        (seibergWittenAt he' u' η x (transportJet he e' x (c.1 x))) := by
  filter_upwards [Lp.coeFn_add (F₀ + L c) (Q c c), Lp.coeFn_add F₀ (L c), hF₀, hL c, hQ c c]
    with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) h3 h4) h5).trans ?_
  exact (transported_seibergWittenAt he he' hdir η x (hdet x) (c.1 x)).symm

/-- **The transported equations are equivariant**: at a gauge image the spinor row is multiplied
by the conjugate of the gauge transformation and the form row is unchanged. -/
theorem coeFn_monopoleValue_gauge (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hdir : direction he' u' = direction he u)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {F₀ : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hF₀ : ⇑F₀ =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x 0)
    {L : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : ∀ c, ⇑(L c) =ᵐ[frameVolume e] fun x => transportLinear he he' u' x (c.1 x))
    {Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
      fun x => transportQuadratic he e' (direction he u x) x (c.1 x).1 (h.1 x).1)
    {γ : M → ℂ} (hγ : IsGaugeTransformation he γ) {c d : Configuration he}
    (h : IsGaugeImage he u γ c d) :
    ⇑(F₀ + L d + Q d d) =ᵐ[frameVolume e] fun x =>
      (spinorSMul (direction he u x) (conj (γ x)) ((F₀ + L c + Q c c :
          Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)) x).1,
        ((F₀ + L c + Q c c : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)) x).2) := by
  obtain ⟨T, hT⟩ := exists_configurationTransport he he'
  have hγ' : IsGaugeTransformation he' γ :=
    ⟨MemFrameL2Sobolev.of_frames he he' hγ.1,
      (frameVolume_absolutelyContinuous_of_frames he he').ae_le hγ.2⟩
  have himg := IsGaugeImage.transport he he' hdir
    ((hT c).mono fun _ hx => congrArg Prod.fst hx) ((hT d).mono fun _ hx => congrArg Prod.fst hx) h
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  filter_upwards [coeFn_monopoleValue_transport he he' hdet hdir hF₀ hL hQ d,
    coeFn_monopoleValue_transport he he' hdet hdir hF₀ hL hQ c,
    hac (himg.ae_seibergWittenAt hE hu' η hγ'), hac (hT c), hac (hT d)] with x h1 h2 h3 h4 h5
  rw [h1, h2, ← h5, h3, h4, hdir, weightedRow_spinorSMul]

end SeibergWitten
