/-
The parity of the turn defect and the factorisation of the sign of a configuration.
-/
import Canon.Lemmas.SeibergWitten.TurnDefect.Operator

/-!
# The parity of a unit field

On a closed framed three-manifold the parity of the flow which adds the turn defect of a unit
field `q` to the linearised operator at zero is a sign of `q`.  The sign of a configuration is
this sign times the parity of the flow to it from any turned configuration with the whole defect.
Such configurations are glued from those of pieces, so this is how signs are compared on necks.

## Main definitions

* `SeibergWitten.turnParity`: the sign of a unit field.

## Main results

* `SeibergWitten.monopoleSign_eq_turnParity_mul`: the factorisation.
-/

open MeasureTheory Set Module Quaternion Manifold
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)

/-- **The sign of a unit field**: the parity of the flow which adds its turn defect to the
linearised operator at zero. -/
def turnParity : ℤˣ :=
  (SpectralFlow.segmentFlow (tripleIncl he) (defectFamily hE he hu hq) (0, 0) (0, 1)).negOnePow

/-- **The sign of a configuration factors through a turned configuration with defect.** -/
theorem monopoleSign_eq_turnParity_mul (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    {p : Lp C₇ 4 (frameVolume e)} (hp : IsTurned he u q p) (c : Configuration he) :
    monopoleSign he u c = ((turnParity hE he hu hq *
      (SpectralFlow.segmentFlow (tripleIncl he) (defectFamily hE he hu hq) (p, 1)
        (jetValueFour hE he C₇ c, 0)).negOnePow : ℤˣ) : ℤ) := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
  have hS := (continuous_defectFamily hE he hu hq).continuousOn (s := univ)
  have hcr := fun z (_ : z ∈ univ) => compactResolvent_defectFamily hE he hu hq hq1 z
  have hev := even_segmentFlow_defectFamily hE he hu hq hq1 (isTurned_zero (q := q) he) hp
  have h0 : SpectralFlow.segmentFlow (tripleIncl he) (linearizationL hE he hu) 0
      (jetValueFour hE he C₇ c) = SpectralFlow.segmentFlow (tripleIncl he)
        (defectFamily hE he hu hq) (0, 0) (jetValueFour hE he C₇ c, 0) := by
    unfold SpectralFlow.segmentFlow
    simp [AffineMap.lineMap_apply_module]
  rw [monopoleSign_eq_negOnePow_segmentFlow hE he hu c, h0,
    ← SpectralFlow.CompactResolvent.segmentFlow_add convex_univ hS hcr trivial
      (y := ((0 : Lp C₇ 4 (frameVolume e)), (1 : ℝ))) trivial trivial,
    ← SpectralFlow.CompactResolvent.segmentFlow_add convex_univ hS hcr
      (x := ((0 : Lp C₇ 4 (frameVolume e)), (1 : ℝ))) trivial (y := (p, 1)) trivial trivial,
    Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_even _ hev, one_mul]
  rfl

end SeibergWitten

end
