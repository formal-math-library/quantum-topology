/-
Flows of linearised operators on manifolds with ends go over along diffeomorphisms.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.Cylinder.EndOperator
import Canon.Lemmas.Manifold.FrameIdentification.Diffeomorph
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.SmoothTriples
import Canon.Lemmas.SpectralFlow.SpectralGap.PathFlow

/-!
# The flow along a diffeomorphism

A diffeomorphism which carries one frame to another and the directions of one field to those of
another makes triples of class `L²` and `L²_1` correspond by composition.  It carries the
linearised operators with terms of order zero to those at the composed configurations and terms,
so the flow along a path of such operators does not change.

## Main results

* `SeibergWitten.Cylinder.exists_compEquiv_of_diffeomorph`: the two linear equivalences.
* `SeibergWitten.Cylinder.segmentFlow_diffeomorph`: the invariance.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I' N] [T2Space N] [SigmaCompactSpace N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {F : N ≃ₘ^∞⟮I', I⟯ M}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x}

omit [T2Space M] [T2Space N] in
/-- Composition with a diffeomorphism carrying the frame, on triples of class `L²` and `L²_1`. -/
theorem exists_compEquiv_of_diffeomorph
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) :
    ∃ (U : Lp TripleSpace 2 (frameVolume e) ≃ₗ[ℝ] Lp TripleSpace 2 (frameVolume e'))
      (V : ↥(frameSobolevJets V₈ he) ≃ₗ[ℝ] ↥(frameSobolevJets V₈ he')),
      (∀ G, U G =ᵐ[frameVolume e'] fun x => G (F x)) ∧
      (∀ J, ∀ᵐ x ∂frameVolume e', (V J).1 x = J.1 (F x)) ∧
      ∀ J, tripleIncl he' (V J) = U (tripleIncl he J) := by
  have hmp := measurePreserving_of_diffeomorph hF
  have hmp' := measurePreserving_of_diffeomorph (e := e') (e' := e) (F := F.symm)
    (mfderiv_symm_of_diffeomorph hF)
  let U₀ : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e') :=
    (Lp.compMeasurePreservingₗᵢ ℝ (E := TripleSpace) (p := 2) F hmp).toLinearMap
  let U₁ : Lp TripleSpace 2 (frameVolume e') →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (E := TripleSpace) (p := 2) F.symm hmp').toLinearMap
  have hU : ∀ G, U₀ G =ᵐ[frameVolume e'] fun x => G (F x) := fun G =>
    Lp.coeFn_compMeasurePreserving G hmp
  have hU' : ∀ G, U₁ G =ᵐ[frameVolume e] fun x => G (F.symm x) := fun G =>
    Lp.coeFn_compMeasurePreserving G hmp'
  have h1 : U₀ ∘ₗ U₁ = LinearMap.id := LinearMap.ext fun G => Lp.ext <| by
    filter_upwards [hU (U₁ G), hmp.quasiMeasurePreserving.ae (hU' G)] with x ha hb
    show U₀ (U₁ G) x = G x
    rw [ha, hb, F.symm_apply_apply]
  have h2 : U₁ ∘ₗ U₀ = LinearMap.id := LinearMap.ext fun G => Lp.ext <| by
    filter_upwards [hU' (U₀ G), hmp'.quasiMeasurePreserving.ae (hU G)] with x ha hb
    show U₁ (U₀ G) x = G x
    rw [ha, hb, F.apply_symm_apply]
  obtain ⟨R, hR⟩ := exists_sobolevJetsEquiv_of_diffeomorph (he := he) (he' := he') (V := V₈) hF
  refine ⟨LinearEquiv.ofLinearMap U₀ U₁ h1 h2, R, hU, hR, fun J => Lp.ext ?_⟩
  show tripleIncl he' (R J) =ᵐ[frameVolume e'] U₀ (tripleIncl he J)
  filter_upwards [coeFn_tripleIncl he' (R J), hR J, hU (tripleIncl he J),
    hmp.quasiMeasurePreserving.ae (coeFn_tripleIncl he J)] with x ha hb hc hd
  rw [ha, hb, hc, hd]

omit [T2Space M] in
/-- **The flow along a path does not change along a diffeomorphism** which carries the frame and
the direction, the configurations and the terms of order zero. -/
theorem segmentFlow_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ∀ x, direction he' u' x = direction he u (F x)) {c : ℝ → M → C₇} {c' : ℝ → N → C₇}
    (hc : ∀ s, MemLp (linearizationField he u (c s)) ∞ (frameVolume e))
    (hc' : ∀ s, MemLp (linearizationField he' u' (c' s)) ∞ (frameVolume e'))
    (hcc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, c' s x = c s (F x))
    {A : ℝ → M → TripleSpace →L[ℝ] TripleSpace} {A' : ℝ → N → TripleSpace →L[ℝ] TripleSpace}
    (hA : ∀ s, MemLp (A s) ∞ (frameVolume e)) (hA' : ∀ s, MemLp (A' s) ∞ (frameVolume e'))
    (hAA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, A' s x = A s (F x)) {d : ℝ} (hd : 0 < d)
    (hS : ContinuousOn (fun s => boundedLinearization he u (c s) (hc s) +
      fieldMulL (frameVolume e) (A s) (hA s) ∘L tripleIncl he) (Icc 0 1))
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he)
      (boundedLinearization he u (c s) (hc s) +
        fieldMulL (frameVolume e) (A s) (hA s) ∘L tripleIncl he) d) :
    SpectralFlow.segmentFlow (tripleIncl he') (fun s => boundedLinearization he' u' (c' s) (hc' s) +
        fieldMulL (frameVolume e') (A' s) (hA' s) ∘L tripleIncl he') 0 1 =
      SpectralFlow.segmentFlow (tripleIncl he) (fun s => boundedLinearization he u (c s) (hc s) +
        fieldMulL (frameVolume e) (A s) (hA s) ∘L tripleIncl he) 0 1 := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hmp := measurePreserving_of_diffeomorph hF
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_compEquiv_of_diffeomorph (he := he) (he' := he') hF
  refine SpectralFlow.GapResolvent.segmentFlow_path_map hd hS hgap (injective_tripleIncl he') U V
    hUV fun s hs J => ?_
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, map_add]
  congr 1
  · refine Lp.ext ?_
    filter_upwards [coeFn_boundedLinearization (hc' s) (V J), hV J,
      hU (boundedLinearization he u (c s) (hc s) J),
      hmp.quasiMeasurePreserving.ae (coeFn_boundedLinearization (hc s) J)] with x h1 h2 h3 h4
    rw [h1, h3, h4, h2, hcc s hs x, linearizationSymbol_of_identification
      (isFrameIdentification_of_diffeomorph hF) hu (fun y _ => hdir y) (mem_univ x)]
    rfl
  · refine Lp.ext ?_
    filter_upwards [coeFn_fieldMulL (hA' s) (tripleIncl he' (V J)),
      hU (fieldMulL (frameVolume e) (A s) (hA s) (tripleIncl he J)),
      hmp.quasiMeasurePreserving.ae (coeFn_fieldMulL (hA s) (tripleIncl he J)),
      hU (tripleIncl he J)] with x h1 h2 h3 h4
    rw [h1, h2, h3, hUV J, h4, hAA s hs]

end SeibergWitten.Cylinder

end
