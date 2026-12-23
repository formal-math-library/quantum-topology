/-
The variation along the derivative of a form with the conditions on the parts of the boundary.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.BoundaryProductLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.Variation

/-!
# The variation along `d λ` with the conditions on the parts

For a form `λ` smooth on the two-point space that pulls back to zero over the parts of the
boundary, the cut-off forms are smooth with the same conditions, so the derivatives of these are
limits of differentials of products: the variation of the states along `d λ` less the faces with
the mark is exact.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_edgeVariation_sub_markedFaceSum_of_parts`
-/

open Set
open scoped Manifold ContDiff
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction (m + 1) P.M ι} {lam : P.PairForm m} {A : Type} [Fintype A] {e : A → P.M → ℝ}

/-- **The variation less the faces with the mark is exact** for a form with the conditions on the
parts of the boundary. -/
theorem exists_primitive_edgeVariation_sub_markedFaceSum_of_parts
    (he : ∀ a, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞ (e a))
    (hinj : ∀ x x', (∀ a, e a x = e a x') → x = x') (hlam : IsSmoothOnTwoPoints P lam)
    (hparts : VanishesOnParts P univ lam) (W : ResidualSpace P) (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData) :
    ∃ ξ : List (W.gaugeData.variables ι).Point → StateRing,
      ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (edgeWindow V W.gaugeData) ξ ∧
        ∀ l K c, seriesCoefficient K c (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ξ l) =
          (edgeVariation V W.gaugeData
              (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) K l).coeff c -
            (markedFaceSum V W.gaugeData lam K l).coeff c :=
  exists_primitive_edgeVariation_sub_markedFaceSum he hinj hlam W hcme hV hhidden fun ε =>
    isProductLimit_extDeriv_of_parts (isSmoothForm_cutoffForm e he ε hlam)
      (hparts.fun_smul (pairCutoff e ε))

end QuantisationTheory.BVBFV
