/-
The path between the turn defects of two fields.
-/
import Canon.Lemmas.SeibergWitten.TurnDefect.Parity
import Canon.Lemmas.SpectralFlow.CompactResolvent.Congruence

/-!
# The path between two turn defects

In the coordinates `(φ, b, 2 f)` the segment of operators at the zero configuration from the
defect of one unit field to that of another has the parity of the product of the signs of the
fields, and at its ends the operators commute with the turns of the fields.

## Main results

* `SeibergWitten.exists_defectPath`: the segment, with its values and turns.
-/

open MeasureTheory Set Module Quaternion Manifold AffineMap SpectralFlow.CompactResolvent
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  {q₁ q₂ : M → Fin 3 → ℝ} (hq₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₁)
  (hq₁1 : ∀ x, q₁ x ⬝ᵥ q₁ x = 1) (hq₂ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₂)
  (hq₂1 : ∀ x, q₂ x ⬝ᵥ q₂ x = 1)

/-- The two parameter family of multiples of two defects. -/
private def twoDefects (p : ℝ × ℝ) : ↥(frameSobolevJets V₈ he) →L[ℝ]
    Lp TripleSpace 2 (frameVolume e) :=
  linearizationL hE he hu 0 + p.1 • defectL hE he hq₁ + p.2 • defectL hE he hq₂

/-- The family is continuous. -/
private theorem continuous_twoDefects : Continuous (twoDefects hE he hu hq₁ hq₂) := by
  unfold twoDefects
  exact (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

include hq₁1 hq₂1 in
/-- The family has compact resolvent. -/
private theorem compactResolvent_twoDefects (p : ℝ × ℝ) :
    SpectralFlow.CompactResolvent (tripleIncl he) (twoDefects hE he hu hq₁ hq₂ p) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := isFiniteMeasure_frameVolume he
  refine (compactResolvent_defectFamily hE he hu hq₁ hq₁1 (0, p.1)).add
    ((isCompactOperator_jetFieldMul hE he (defectField he hq₂)
      (ContinuousMap.toLp 4 (frameVolume e) ℝ (ContinuousMap.const M (1 : ℝ)))).smul p.2)
    fun a b => ?_
  simp only [smul_apply, inner_smul_left, inner_smul_right, conj_trivial]
  exact congrArg _ (inner_defectL hE he hq₂ hq₂1 a b)

include hq₁1 hq₂1 in
/-- The flow between the whole defects has the parity of the product of the signs. -/
private theorem negOnePow_segmentFlow_twoDefects :
    (SpectralFlow.segmentFlow (tripleIncl he) (twoDefects hE he hu hq₁ hq₂) (1, 0)
      (0, 1)).negOnePow = turnParity hE he hu hq₁ * turnParity hE he hu hq₂ := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hc := (continuous_twoDefects hE he hu hq₁ hq₂).continuousOn (s := univ)
  have e₁ : SpectralFlow.segmentFlow (tripleIncl he) (defectFamily hE he hu hq₁) (0, 0) (0, 1) =
      SpectralFlow.segmentFlow (tripleIncl he) (twoDefects hE he hu hq₁ hq₂) (0, 0) (1, 0) :=
    SpectralFlow.segmentFlow_congr _ fun t => by
      simp [twoDefects, defectFamily, lineMap_apply_module]
  have e₂ : SpectralFlow.segmentFlow (tripleIncl he) (defectFamily hE he hu hq₂) (0, 0) (0, 1) =
      SpectralFlow.segmentFlow (tripleIncl he) (twoDefects hE he hu hq₁ hq₂) (0, 0) (0, 1) :=
    SpectralFlow.segmentFlow_congr _ fun t => by
      simp [twoDefects, defectFamily, lineMap_apply_module]
  unfold turnParity
  rw [e₁, e₂, ← segmentFlow_add convex_univ hc
      (fun p _ => compactResolvent_twoDefects hE he hu hq₁ hq₁1 hq₂ hq₂1 p) (x := ((0 : ℝ), (0 : ℝ)))
      trivial (y := ((1 : ℝ), (0 : ℝ))) trivial (z := ((0 : ℝ), (1 : ℝ))) trivial,
    Int.negOnePow_add, ← mul_assoc, Int.units_mul_self, one_mul]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- A congruence of the point of a segment is the point of the segment of the congruences. -/
private theorem congruence_segment {X X' 𝓗 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    [CompleteSpace 𝓗] [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] [CompleteSpace 𝓗']
    (T T' : X' →L[ℝ] 𝓗') (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') (t : ℝ) :
    congruence T Φ ΦX + t • (congruence T' Φ ΦX - congruence T Φ ΦX) =
      congruence ((1 - t) • T + t • T') Φ ΦX := by
  simp only [congruence, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  module

/-- The turn of one field and the congruence of the operator with its whole defect. -/
private theorem exists_turn
    {Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hadj : ∀ y : Lp TripleSpace 2 (frameVolume e),
      ContinuousLinearMap.adjoint Φ.toContinuousLinearMap y =ᵐ[frameVolume e]
        fun x => halveFunction (y x))
    (hΦX : ∀ b, ∀ᵐ x ∂frameVolume e, (ΦX b).1 x =
      (scaleFunction 2⁻¹ (b.1 x).1, fun i => scaleFunction 2⁻¹ ((b.1 x).2 i)))
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : T = congruence (defectFamily hE he hu hq (0, 1)) Φ.toContinuousLinearMap
      ΦX.toContinuousLinearMap) :
    ∃ (J : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
      (JX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
      (∀ v, J (J v) = -v) ∧ (∀ a, tripleIncl he (JX a) = J (tripleIncl he a)) ∧
      (∀ a, T (JX a) = J (T a)) ∧ ∀ v, J v =ᵐ[frameVolume e] fun x =>
        tripleEquiv (turnPair (direction he u x, q x) (tripleEquiv.symm (v x))) := by
  obtain ⟨R, RX, hR2, hRj, hR, hRX⟩ := exists_turnTransport he hu hq hq1
  refine ⟨R.toLinearEquiv.toLinearMap, RX, hR2, hRj, fun a => ?_, hR⟩
  rw [hT]
  exact congruence_defectFamily_turn hE he hu hq hq1 hadj hΦX hR hRX (isTurned_zero he) a

include hq₁1 hq₂1 in
/-- The values and the flow of the segment of congruences. -/
private theorem negOnePow_segmentFlow_congruence
    {Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hΦj : ∀ b, tripleIncl he (ΦX b) = Φ (tripleIncl he b))
    (hseg : ∀ θ ∈ Icc (0 : ℝ) 1,
      Function.Bijective (mapSegment θ
        (ContinuousLinearMap.id ℝ (Lp TripleSpace 2 (frameVolume e))) Φ.toContinuousLinearMap) ∧
      Function.Bijective (mapSegment θ
        (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he)) ΦX.toContinuousLinearMap))
    {A C : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hAC : ∀ t : ℝ, A + t • C = congruence (twoDefects hE he hu hq₁ hq₂ (1 - t, t))
      Φ.toContinuousLinearMap ΦX.toContinuousLinearMap) :
    (SpectralFlow.segmentFlow (tripleIncl he) (fun t : ℝ => A + t • C) 0 1).negOnePow =
      turnParity hE he hu hq₁ * turnParity hE he hu hq₂ := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  refine Eq.trans ?_ (negOnePow_segmentFlow_twoDefects hE he hu hq₁ hq₁1 hq₂ hq₂1)
  refine congrArg Int.negOnePow (Eq.trans ?_ (segmentFlow_congruence_eq he hΦj hseg
    (S := twoDefects hE he hu hq₁ hq₂) (continuous_twoDefects hE he hu hq₁ hq₂)
    (compactResolvent_twoDefects hE he hu hq₁ hq₁1 hq₂ hq₂1) (1, 0) (0, 1)))
  refine SpectralFlow.segmentFlow_congr _ fun t => ?_
  show A + lineMap (0 : ℝ) 1 t • C = _
  rw [hAC, show lineMap ((1 : ℝ), (0 : ℝ)) (0, 1) t = (1 - lineMap (0 : ℝ) 1 t,
    lineMap (0 : ℝ) 1 t) by simp [lineMap_apply_module]]

/-- The point of the segment between the congruences. -/
private theorem congruence_twoDefects
    (Φ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e))
    (ΦX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)) (t : ℝ) :
    congruence (defectFamily hE he hu hq₁ (0, 1)) Φ ΦX +
        t • (congruence (defectFamily hE he hu hq₂ (0, 1)) Φ ΦX -
          congruence (defectFamily hE he hu hq₁ (0, 1)) Φ ΦX) =
      congruence (twoDefects hE he hu hq₁ hq₂ (1 - t, t)) Φ ΦX := by
  rw [congruence_segment]
  congr 1
  simp only [twoDefects, defectFamily]
  module

/-- The values of the congruences. -/
private theorem coeFn_congruence_whole
    {Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hadj : ∀ y : Lp TripleSpace 2 (frameVolume e),
      ContinuousLinearMap.adjoint Φ.toContinuousLinearMap y =ᵐ[frameVolume e]
        fun x => halveFunction (y x))
    (hΦX : ∀ b, ∀ᵐ x ∂frameVolume e, (ΦX b).1 x =
      (scaleFunction 2⁻¹ (b.1 x).1, fun i => scaleFunction 2⁻¹ ((b.1 x).2 i)))
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    (a : ↥(frameSobolevJets V₈ he)) :
    congruence (defectFamily hE he hu hq (0, 1)) Φ.toContinuousLinearMap ΦX.toContinuousLinearMap a
      =ᵐ[frameVolume e] fun x => tripleEquiv
        (scaledSymbol he u x 0 (a.1 x) + turnDefect he q x (a.1 x).1) := by
  filter_upwards [coeFn_congruence_defectFamily hE he hu hq hadj hΦX 0 a,
    Lp.coeFn_zero C₇ 4 (frameVolume e)] with x h1 h2
  rw [h1, h2]
  rfl

include hq₁1 hq₂1 in
/-- The segment of congruences. -/
private theorem exists_defectPath_of_halving
    {Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hadj : ∀ y : Lp TripleSpace 2 (frameVolume e),
      ContinuousLinearMap.adjoint Φ.toContinuousLinearMap y =ᵐ[frameVolume e]
        fun x => halveFunction (y x))
    (hΦX : ∀ b, ∀ᵐ x ∂frameVolume e, (ΦX b).1 x =
      (scaleFunction 2⁻¹ (b.1 x).1, fun i => scaleFunction 2⁻¹ ((b.1 x).2 i)))
    (hΦj : ∀ b, tripleIncl he (ΦX b) = Φ (tripleIncl he b))
    (hseg : ∀ θ ∈ Icc (0 : ℝ) 1,
      Function.Bijective (mapSegment θ
        (ContinuousLinearMap.id ℝ (Lp TripleSpace 2 (frameVolume e))) Φ.toContinuousLinearMap) ∧
      Function.Bijective (mapSegment θ
        (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he)) ΦX.toContinuousLinearMap))
    {D₁ D₂ : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hD₁ : D₁ = congruence (defectFamily hE he hu hq₁ (0, 1)) Φ.toContinuousLinearMap
      ΦX.toContinuousLinearMap)
    (hD₂ : D₂ = congruence (defectFamily hE he hu hq₂ (0, 1)) Φ.toContinuousLinearMap
      ΦX.toContinuousLinearMap) :
    ∃ (A C : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)),
      (∀ a, A a =ᵐ[frameVolume e] fun x => tripleEquiv
        (scaledSymbol he u x 0 (a.1 x) + turnDefect he q₁ x (a.1 x).1)) ∧
      (∀ a, C a =ᵐ[frameVolume e] fun x => tripleEquiv
        (turnDefect he q₂ x (a.1 x).1 - turnDefect he q₁ x (a.1 x).1)) ∧
      (∀ t : ℝ, SpectralFlow.CompactResolvent (tripleIncl he) (A + t • C)) ∧
      (SpectralFlow.segmentFlow (tripleIncl he) (fun t : ℝ => A + t • C) 0 1).negOnePow =
        turnParity hE he hu hq₁ * turnParity hE he hu hq₂ ∧
      (∃ (J : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
        (JX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
        (∀ v, J (J v) = -v) ∧ (∀ a, tripleIncl he (JX a) = J (tripleIncl he a)) ∧
        (∀ a, A (JX a) = J (A a)) ∧ ∀ v, J v =ᵐ[frameVolume e] fun x =>
          tripleEquiv (turnPair (direction he u x, q₁ x) (tripleEquiv.symm (v x)))) ∧
      ∃ (J : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
        (JX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
        (∀ v, J (J v) = -v) ∧ (∀ a, tripleIncl he (JX a) = J (tripleIncl he a)) ∧
        (∀ a, (A + C) (JX a) = J ((A + C) a)) ∧ ∀ v, J v =ᵐ[frameVolume e] fun x =>
          tripleEquiv (turnPair (direction he u x, q₂ x) (tripleEquiv.symm (v x))) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hline : ∀ t : ℝ, D₁ + t • (D₂ - D₁) = congruence (twoDefects hE he hu hq₁ hq₂ (1 - t, t))
      Φ.toContinuousLinearMap ΦX.toContinuousLinearMap := fun t => by
    rw [hD₁, hD₂]
    exact congruence_twoDefects hE he hu hq₁ hq₂ _ _ t
  have hD₁v := fun a => coeFn_congruence_whole hE he hu hadj hΦX hq₁ a
  have hD₂v := fun a => coeFn_congruence_whole hE he hu hadj hΦX hq₂ a
  rw [← hD₁] at hD₁v
  rw [← hD₂] at hD₂v
  refine ⟨D₁, D₂ - D₁, hD₁v, fun a => ?_, fun t => hline t ▸ compactResolvent_congruence
      (compactResolvent_twoDefects hE he hu hq₁ hq₁1 hq₂ hq₂1 _) Φ ΦX hΦj,
    negOnePow_segmentFlow_congruence hE he hu hq₁ hq₁1 hq₂ hq₂1 hΦj hseg hline,
    exists_turn hE he hu hadj hΦX hq₁ hq₁1 hD₁,
    exists_turn hE he hu hadj hΦX hq₂ hq₂1 (by rw [add_sub_cancel, hD₂])⟩
  filter_upwards [hD₁v a, hD₂v a, Lp.coeFn_sub (D₂ a) (D₁ a)] with x h1 h2 h3
  refine h3.trans ?_
  rw [Pi.sub_apply, h1, h2, ← map_sub]
  congr 1
  abel

include hq₁1 hq₂1 in
/-- **The segment between two defects**, with its values, its parity and the turns at its
ends. -/
theorem exists_defectPath :
    ∃ (A C : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)),
      (∀ a, A a =ᵐ[frameVolume e] fun x => tripleEquiv
        (scaledSymbol he u x 0 (a.1 x) + turnDefect he q₁ x (a.1 x).1)) ∧
      (∀ a, C a =ᵐ[frameVolume e] fun x => tripleEquiv
        (turnDefect he q₂ x (a.1 x).1 - turnDefect he q₁ x (a.1 x).1)) ∧
      (∀ t : ℝ, SpectralFlow.CompactResolvent (tripleIncl he) (A + t • C)) ∧
      (SpectralFlow.segmentFlow (tripleIncl he) (fun t : ℝ => A + t • C) 0 1).negOnePow =
        turnParity hE he hu hq₁ * turnParity hE he hu hq₂ ∧
      (∃ (J : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
        (JX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
        (∀ v, J (J v) = -v) ∧ (∀ a, tripleIncl he (JX a) = J (tripleIncl he a)) ∧
        (∀ a, A (JX a) = J (A a)) ∧ ∀ v, J v =ᵐ[frameVolume e] fun x =>
          tripleEquiv (turnPair (direction he u x, q₁ x) (tripleEquiv.symm (v x)))) ∧
      ∃ (J : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
        (JX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
        (∀ v, J (J v) = -v) ∧ (∀ a, tripleIncl he (JX a) = J (tripleIncl he a)) ∧
        (∀ a, (A + C) (JX a) = J ((A + C) a)) ∧ ∀ v, J v =ᵐ[frameVolume e] fun x =>
          tripleEquiv (turnPair (direction he u x, q₂ x) (tripleEquiv.symm (v x))) := by
  obtain ⟨Φ, ΦX, hadj, hΦX, hΦj, hseg⟩ := exists_halving (e := e) he
  exact exists_defectPath_of_halving hE he hu hq₁ hq₁1 hq₂ hq₂1 hadj hΦX hΦj hseg rfl rfl

end SeibergWitten

end
