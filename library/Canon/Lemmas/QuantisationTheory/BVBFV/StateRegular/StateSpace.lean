/-
The normalised states lie in the space of states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.Feynman
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.Orders

/-!
# Normalised states as states

At each order in `ħ` the state is a finite sum of integrals of graphs, each one term of a regular
functional of the fields.  So every normalised state is a state, once the derivations of its
orders are regular with them.

## Main results

* `QuantisationTheory.BVBFV.isLogSum_orderCoefficient`: the orders of the state.
* `QuantisationTheory.BVBFV.mem_stateSpace_normalisedState`: **normalised states are states.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {W : ResidualSpace P}

/-- **Every order of the state is a regular functional of the fields.** -/
theorem isLogSum_orderCoefficient (hn : 1 ≤ n) (hV : ∀ t, 3 ≤ V.arity t)
    {f : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hf : IsValueAtOne (W.state V) f) (r : List ((Bool × ι × W.Res) × ℝ)) {k : ℕ}
    (c : Fin k → WordKind ι) (e : ℤ) :
    IsLogSum P.boundaryOrientation c (orderCoefficient f r c e) :=
  orderCoefficient_state_mem V hV W (logSums _ c) (isLogSum_coeff_feynmanState hn V W c) hf r e

/-- **Normalised states are states**, once the derivations of regular orders are regular. -/
theorem mem_stateSpace_normalisedState (hn : 1 ≤ n) (hV : ∀ t, 3 ≤ V.arity t)
    (hderiv : ∀ (f : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ),
      IsValueAtOne (W.state V) f →
      (∀ (r : List ((Bool × ι × W.Res) × ℝ)) (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
        IsLogSum P.boundaryOrientation c (orderCoefficient f r c e)) →
      ∀ (r : List ((Bool × ι × W.Res) × ℝ)) (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
        IsLogSum P.boundaryOrientation c (orderCoefficient (fieldDerivation f) r c e))
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : IsNormalisedState V W ψ) :
    ψ ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation :=
  mem_stateSpace_of_isLogSum hV hψ fun f hf r k c e =>
    ⟨isLogSum_orderCoefficient hn hV hf r c e,
      hderiv f hf (fun r _ c e => isLogSum_orderCoefficient hn hV hf r c e) r k c e⟩

end QuantisationTheory.BVBFV

end
