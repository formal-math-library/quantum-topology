/-
Glued fields of given words on the two pieces.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Restriction
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates

/-!
# Contractions with regular coefficients

The contraction along a seam of series of two pieces, on residual variables and the restrictions of
fields of the glued manifold, is regular if its coefficients are regular functionals of the fields,
also when multiplied by any function of the total degree of those sent to the first piece.  The
latter makes the notion stable under the signs of Koszul in sums over divisions of lists.

## Main definitions

* `QuantisationTheory.BVBFV.GluedRegular.leftKind`, `QuantisationTheory.BVBFV.GluedRegular.rightKind`
* `QuantisationTheory.BVBFV.GluedRegular.HasRegularContraction`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {ι : Type}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}

/-- A glued field of given kind, restricted to the first piece. -/
def leftKind : (c : FieldKind ι) → KindForms n P.N P.aPart c →ₗ[ℝ] KindForms n P₁.N P₁.aPart c
  | (true, _, q) => G.restrictLeft G.outer_aPart_left q
  | (false, _, q) => G.restrictLeft G.outer_bPart_left q

/-- A glued field of given kind, restricted to the second piece. -/
def rightKind : (c : FieldKind ι) → KindForms n P.N P.aPart c →ₗ[ℝ] KindForms n P₂.N P₂.aPart c
  | (true, _, q) => G.restrictRight G.outer_aPart_right q
  | (false, _, q) => G.restrictRight G.outer_bPart_right q

/-- On fields of the first piece followed by fields of the second every coefficient of `w`, times
any function of the total degree of the former, is regular. -/
def HasRegularContraction
    (w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point →
      StateRing) : Prop :=
  ∀ (r₁ : List ((Bool × ι × c₁.gaugeData.Res) × ℝ))
    (r₂ : List ((Bool × ι × c₂.gaugeData.Res) × ℝ))
    (k₁ k₂ : ℕ) (c : Fin (k₁ + k₂) → WordKind ι) (K : ℕ) (e : ℤ) (s : ℕ → ℂ),
    IsLogSum P.boundaryOrientation c fun q β =>
      s (∑ a : Fin k₁, q (Fin.castAdd k₂ a)) * (PowerSeries.coeff K (w
        (variableList r₁ (fun a => (c (Fin.castAdd k₂ a)).inDegree (q (Fin.castAdd k₂ a)))
          fun a => leftKind G _ (β (Fin.castAdd k₂ a)))
        (variableList r₂ (fun a => (c (Fin.natAdd k₁ a)).inDegree (q (Fin.natAdd k₁ a)))
          fun a => rightKind G _ (β (Fin.natAdd k₁ a))))).coeff e

end QuantisationTheory.BVBFV.GluedRegular

end
