/-
The compact piece of the zeros in the co-closed slice.
-/
import Canon.Lemmas.SeibergWitten.Compactness.CompactPiece
import Canon.Lemmas.SeibergWitten.Compactness.Cover
import Canon.Lemmas.SeibergWitten.Invariance.Spaces

/-!
# The compact piece in the slice

The zeros in the slice whose harmonic coordinates are bounded form a compact set.

## Main results

* `SeibergWitten.isCompact_slice_zeros`: compactness.
-/

open scoped Manifold ContDiff Topology
open Set Quaternion Manifold MeasureTheory Module Filter
open Manifold.FrameHodge

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x}
  {u : (x : M) → TangentSpace I x} {u' : ℝ → (x : M) → TangentSpace I x}
  {n : ℕ} {h : Fin n → M → Fin 3 → ℝ}

/-- **The compact piece in the slice.** -/
theorem isCompact_slice_zeros (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)
    (hdir : ∀ t, direction (he' t) (u' t) = direction he u)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k)
    {π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] (Fin n → ℝ)}
    (hπ : ∀ J k, π J k = ∫ x, ∑ i, (J.1 x).1 i * h k x i ∂frameVolume e)
    {P : Configuration he →L[ℝ] ↥(frameSobolevJets (Fin 3 → ℝ) he)}
    (hP : ∀ f, ∀ᵐ x ∂frameVolume e, (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2))
    {L : ℝ → Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : Continuous L) (hLe : ∀ t c, ⇑(L t c) =ᵐ[frameVolume e]
      fun x => transportLinear he (he' t) (u' t) x (c.1 x))
    {Q : ℝ → Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ContDiff ℝ ∞ fun p : ℝ × Configuration he × Configuration he => Q p.1 p.2.1 p.2.2)
    (hQe : ∀ t c g, ⇑(Q t c g) =ᵐ[frameVolume e]
      fun x => transportQuadratic he (e' t) (direction he u x) x (c.1 x).1 (g.1 x).1)
    {η : ℝ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {F₀ : ℝ → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)} (hF₀ : Continuous F₀)
    (hF₀e : ∀ t, ⇑(F₀ t) =ᵐ[frameVolume e] fun x => seibergWittenAt he u (η t) x 0)
    (hzero : ∀ t (f : Configuration he) (c : Configuration (he' t)),
      (∀ᵐ x ∂frameVolume (e' t), c.1 x = transportJet he (e' t) x (f.1 x)) →
      F₀ t + L t f + Q t f f = 0 → IsMonopole (he' t) (u' t) (η t) c)
    {S : Set ℝ} (hS : IsCompact S) (R : ℝ) :
    IsCompact {z : ℝ × coclosedSlice he | z.1 ∈ S ∧ ‖π (P z.2.1)‖ ≤ R ∧
      F₀ z.1 + L z.1 z.2.1 + Q z.1 z.2.1 z.2.1 = 0} := by
  have hK := isCompact_monopoleFamily_zeros_of_coordinates he he' hdir
    (fun _ hd hc h0 => eq_zero_of_harmonicCoordinates_eq_zero hexp hπ hd hc h0) hP hE hA hu hu0
    hL hLe hQ hQe hF₀ hF₀e hzero hS R
  have hemb : Topology.IsClosedEmbedding
      (Prod.map id Subtype.val : ℝ × coclosedSlice he → ℝ × Configuration he) :=
    Topology.IsClosedEmbedding.id.prodMap (isClosed_coclosedSlice he).isClosedEmbedding_subtypeVal
  have heq : {z : ℝ × coclosedSlice he | z.1 ∈ S ∧ ‖π (P z.2.1)‖ ≤ R ∧
      F₀ z.1 + L z.1 z.2.1 + Q z.1 z.2.1 z.2.1 = 0} = Prod.map id Subtype.val ⁻¹'
      {z : ℝ × Configuration he | z.1 ∈ S ∧
        (∀ᵐ x ∂frameVolume e,
          ∑ i, (((z.2.1 x).2 i).2 i + frameDivergence he i x * (z.2.1 x).1.2 i) = 0) ∧
        ‖π (P z.2)‖ ≤ R ∧ F₀ z.1 + L z.1 z.2 + Q z.1 z.2 z.2 = 0} := by
    ext ⟨t, f⟩
    exact ⟨fun hz => ⟨hz.1, mem_coclosedSlice.1 f.2, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
  rw [heq]
  exact hemb.isCompact_preimage hK

end SeibergWitten

end
