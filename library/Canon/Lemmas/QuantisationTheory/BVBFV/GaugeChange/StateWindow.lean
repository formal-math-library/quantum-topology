/-
The powers of `ħ` of the state.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.SameVariables
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Coefficientwise

/-!
# The powers of `ħ` of the state lie in a finite window

At a given order and list there are finitely many graphs, so finitely many powers of `ħ`.

## Main definitions

* `QuantisationTheory.BVBFV.stateWindow`: the powers of `ħ` of the graphs of an order on a list.

## Main results

* `QuantisationTheory.BVBFV.seriesCoefficient_feynmanState_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)

open Classical in
/-- The powers of `ħ` of the graphs of an order on a list. -/
def stateWindow (l : List (G.variables ι).Point) (K : ℕ) : Finset ℤ :=
  Finset.univ.biUnion fun τ : Fin K → V.Monomial =>
    Finset.univ.image fun P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length => graphExponent P

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The window does not see the forms of gauge data. -/
theorem stateWindow_withForms (η) (χ : ∀ _, _) (χ' : ∀ _, _) (l : List (G.variables ι).Point)
    (K : ℕ) : stateWindow V (G.withForms η χ χ') l K = stateWindow V G l K :=
  rfl

variable {V G} [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- **The powers of `ħ` of the state lie in its window.** -/
theorem seriesCoefficient_feynmanState_eq_zero {l : List (G.variables ι).Point} {K : ℕ} {e : ℤ}
    (he : e ∉ stateWindow V G l K) :
    seriesCoefficient K e (feynmanState V G oM oN l) = 0 := by
  classical
  simp only [seriesCoefficient, coeff_feynmanState, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P _ => ?_, smul_zero]
  rw [graphWeight_eq, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  intro h
  exact he (Finset.mem_biUnion.2 ⟨τ, Finset.mem_univ _, Finset.mem_image.2
    ⟨P, Finset.mem_univ _, h⟩⟩)

end QuantisationTheory.BVBFV
