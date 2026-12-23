/-
The linearised monopole operator of a bounded configuration on a framed manifold, compact or not.
-/
import Canon.Lemmas.Manifold.JetCutoff
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator

/-!
# The operator of a bounded configuration

On a framed three-manifold without boundary, not assumed compact, the linearised operator with
gauge fixing at a configuration whose part of order zero is essentially bounded is a bounded
operator from `L²_1` to `L²`.  It commutes with cut-offs up to the symbol of their differential.

## Main definitions

* `SeibergWitten.Cylinder.linearizationField`: the part of order zero.
* `SeibergWitten.Cylinder.boundedLinearization`: the operator.

## Main results

* `SeibergWitten.Cylinder.coeFn_boundedLinearization`: it is the pointwise operator.
* `SeibergWitten.Cylinder.coeFn_boundedLinearization_jetSmul`: the commutation with cut-offs.
-/

open scoped Manifold ContDiff ENNReal
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The part of order zero of the linearised operator at the configuration `c`. -/
def linearizationField (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : M → C₇) (x : M) : V₈ →L[ℝ] TripleSpace :=
  baseAt he u x + potentialAt (direction he u x) (c x)

variable {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} {c : M → C₇}

omit [MeasurableSpace M] [BorelSpace M] in
/-- It is continuous for a continuous configuration and a nowhere zero field. -/
theorem continuous_linearizationField
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hc : Continuous c) : Continuous (linearizationField he u c) := by
  have h1 : Continuous fun x => potentialField he hu x := map_continuous (potentialField he hu)
  have h2 : Continuous fun x => potentialField he hu x (c x) := by
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := C₇)
      (F := V₈ →L[ℝ] TripleSpace)).continuous.comp₂ h1 hc
  exact (continuous_baseAt he hu).add h2

/-- The operator `T_c` from `L²_1` to `L²`, for a configuration with essentially bounded part of
order zero. -/
def boundedLinearization (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : M → C₇) (h : MemLp (linearizationField he u c) ∞ (frameVolume e)) :
    ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  principalCLM.compLpL 2 (frameVolume e) ∘L (frameSobolevJets V₈ he).subtypeL +
    fieldMulL (frameVolume e) (linearizationField he u c) h ∘L jetValue he V₈

/-- The operator is the sum of the principal part and the part of order zero. -/
theorem coeFn_boundedLinearization_eq (h : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (J : ↥(frameSobolevJets V₈ he)) :
    boundedLinearization he u c h J =ᵐ[frameVolume e]
      fun x => principalCLM (J.1 x) + linearizationField he u c x (J.1 x).1 := by
  have hd : boundedLinearization he u c h J = principalCLM.compLp J.1 +
      fieldMulL (frameVolume e) _ h (jetValue he V₈ J) := rfl
  rw [hd]
  filter_upwards [Lp.coeFn_add (principalCLM.compLp J.1)
      (fieldMulL (frameVolume e) _ h (jetValue he V₈ J)),
    principalCLM.coeFn_compLp J.1, coeFn_fieldMulL h (jetValue he V₈ J), coeFn_jetValue he J]
    with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4]

/-- **The operator is the pointwise operator.** -/
theorem coeFn_boundedLinearization (h : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (J : ↥(frameSobolevJets V₈ he)) :
    boundedLinearization he u c h J =ᵐ[frameVolume e]
      fun x => tripleEquiv (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x)) := by
  filter_upwards [coeFn_boundedLinearization_eq h J] with x hx
  rw [hx, linearizationSymbol_eq_add, principalCLM_apply, linearizationField,
    add_apply, baseAt_apply]
  abel

variable [T2Space M]

/-- **Cut-offs commute with the operator up to the symbol of their differential.** -/
theorem coeFn_boundedLinearization_jetSmul
    (h : MemLp (linearizationField he u c) ∞ (frameVolume e)) {θ : M → ℝ}
    (hθ : IsBoundedCutoff e θ) (J : ↥(frameSobolevJets V₈ he)) :
    boundedLinearization he u c h (jetSmul he hθ J) =ᵐ[frameVolume e] fun x =>
      θ x • boundedLinearization he u c h J x +
        principalCLM ((0 : V₈), fun i => frameDeriv e i θ x • (J.1 x).1) := by
  filter_upwards [coeFn_boundedLinearization_eq h (jetSmul he hθ J),
    coeFn_boundedLinearization_eq h J, coeFn_jetSmul he hθ J] with x h1 h2 h3
  rw [h1, h2, h3]
  simp only [map_smul, smul_add]
  rw [show ((θ x • (J.1 x).1, fun i => θ x • (J.1 x).2 i + frameDeriv e i θ x • (J.1 x).1) :
      V₈ × (Fin 3 → V₈)) = θ x • J.1 x + ((0 : V₈), fun i => frameDeriv e i θ x • (J.1 x).1) by
    ext <;> simp, map_add, map_smul]
  abel

end SeibergWitten.Cylinder
