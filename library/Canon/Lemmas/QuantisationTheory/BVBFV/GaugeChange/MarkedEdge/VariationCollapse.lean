/-
The variation along the derivative of a form is a collapse on the state, up to exact terms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.FaceSum
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.KernelTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.PartsVariation

/-!
# The variation of a state along `d λ`

For a form `λ` of one degree less with the conditions on the parts, the variation of the state
along `d λ` is the collapse of degree zero with `λ` on an edge, a field of boundary variables
alone, applied to the state, plus the faces of clusters of bulk vertices with the mark, plus an
exact term.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_edgeVariation_sub_collapse`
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

/-- **The variation along `d λ` is the collapse on the state and the faces inside, up to an exact
term**, to any order `N` of the vertex variable. -/
theorem exists_primitive_edgeVariation_sub_collapse
    (he : ∀ a, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞ (e a))
    (hinj : ∀ x x', (∀ a, e a x = e a x') → x = x') (hlam : IsSmoothOnTwoPoints P lam)
    (hparts : VanishesOnParts P univ lam) (W : ResidualSpace P) (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData) :
    ∃ ξ : List (W.gaugeData.variables ι).Point → StateRing,
      ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (edgeWindow V W.gaugeData) ξ ∧
        ∀ N, ∀ K ≤ N, ∀ l c,
          (edgeVariation V W.gaugeData
              (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) K l).coeff c =
            seriesCoefficient K c (collapseField (liftKernel W.gaugeData
                (markedKernel V (W.gaugeData.boundaryData W.gaugeData.eta) lam
                  P.boundaryOrientation N))
              (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) l) +
            (markedInteriorSum V W.gaugeData lam K l).coeff c +
            seriesCoefficient K c (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
              constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
                derivation (residualDifferential W ι) ξ l) := by
  obtain ⟨ξ, h₁, h₂, h₃, h₄, h₅⟩ := exists_primitive_edgeVariation_sub_markedFaceSum_of_parts
    he hinj hlam hparts W hcme hV hhidden
  refine ⟨ξ, h₁, h₂, h₃, h₄, fun N K hKN l c => ?_⟩
  rw [h₅ l K c, markedFaceSum_eq_collapse hlam rfl (isStokesGaugeData W) (isBoundaryAdapted W) hKN,
    collapseField_markedKernel_eq_lift, seriesCoefficient, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply]
  ring

end QuantisationTheory.BVBFV
