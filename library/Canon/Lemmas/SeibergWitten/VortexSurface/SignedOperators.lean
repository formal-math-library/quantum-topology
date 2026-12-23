/-
Linearised monopole equations along a path with a signed system of unknowns and equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedSystem

/-!
# The operators of a signed system

A signed system gives further unknowns and equations for the linearised monopole equations over a
cylinder. Nearby data have these too, and the operators are invertible with the same relative sign.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.HasSignedOperators`
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot SeibergWitten SeibergWitten.LargeField

/-- The equations along the path `z` with the unknowns and equations of a signed system are
invertible, with uniform bounds. Their relative sign is `ς`, and the weight `χ` is positive on the
velocity of the path. -/
def HasSignedOperators {D : SliceDatum}
    {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
      WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
    (hG : IsComplexField D.pairs slicePairSymbol (structureOf G)) (v : D.Slice → Fin 3 → ℝ)
    (r δ a s₀ : ℝ) (φ : ℝ → D.Slice → ℍ[ℝ]) (χ : ℝ → D.Slice → ℝ)
    (c F F' F₁ : FunctionBorder D.Slice) (ς : ℤ) (z : ℝ → MonopoleFloer.Field D.Slice) : Prop :=
  ∀ (hz : IsSmoothFamily z) (B : ℝ →ᵇ D.ZeroTerm),
    (∀ t, B t = D.limitTerm (isSmoothField_slice hz t)) → ∃ K,
      let before s s' := D.vortexLine r a (deformedPath hG δ (timeSwitch (-s') (-s)) B) φ
        ((translationBorder v χ).before F F' s s') 0
      let after s s' := D.vortexLine r a (deformedPath hG δ (timeSwitch (-s') s) B) φ
        (F₁.after (c.double (-v)) F' s s') 0
      (∀ s s', s₀ ≤ s → s₀ ≤ s' →
        ((after s s').IsInvertible ∧ ∀ J, ‖J‖ ≤ K * ‖after s s' J‖) ∧
          (s + s₀ ≤ s' → (before s s').IsInvertible ∧ ∀ J, ‖J‖ ≤ K * ‖before s s' J‖)) ∧
      sign (before s₀ (2 * s₀)) (after s₀ (2 * s₀)) = ς ∧
      0 < ∫ p : ℝ × D.Slice, ⟪extendedSection (0, timeDeriv 1 z p.1) p.2,
        borderField r φ (fun t y => χ t y • imQ (v y)) p.1 p.2⟫
          ∂(volume.prod (frameVolume D.frame))

end FurtherProofs.MonopoleKnot.SliceDatum
