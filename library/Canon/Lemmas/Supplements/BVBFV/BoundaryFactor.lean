/-
The boundary operator acts on the dependence on boundary fields only.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.ChangeOfData

/-!
# The boundary operator as an operator on boundary fields

On functionals of residual and boundary fields the boundary operator `Ω` of a BF-like theory is
`Ω ⊗ 1`, the extension of its action on functionals of boundary fields alone.

## Main results

* `Supplements.BVBFV.onBoundaryFields_boundaryOperator`
* `Supplements.BVBFV.onBoundaryFields_eq_boundaryOperator`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV StatementNotions.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} [Fintype ι] [Fintype ρ] {deg : ρ → ℕ}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} (W : ResidualSpace P)
  {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}

/-- **The boundary operator is `Ω ⊗ 1`** on functionals of residual and boundary fields. -/
theorem onBoundaryFields_boundaryOperator (hn : n ≠ 0)
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    onBoundaryFields (W.boundaryOperator V) F = W.boundaryOperator V F := by
  set G := coordinateData P deg W.propagator
  rw [W.boundaryOperator_eq_of_mem V hF 0 0, onBoundaryFields_eq W.propagator W.propagator]
  refine funext fun l => Eq.trans ?_ (boundaryOperator_eq_extend_eta G P.isClopen_aPart
    V.toInteraction P.boundaryOrientation G.eta hn hF l).symm
  refine congrArg (_ * ·) (congrFun ?_ _)
  exact W.boundaryOperator_eq_of_mem V (ρ := Empty)
    (mem_formalFunctionals_inclusion_append G hF _) _ _

/-- So is the extension of every operator that agrees with it on functionals of boundary fields. -/
theorem onBoundaryFields_eq_boundaryOperator (hn : n ≠ 0)
    {Ω : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (h : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing,
      Ω F = W.boundaryOperator V F)
    (hF : F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) :
    onBoundaryFields Ω F = W.boundaryOperator V F :=
  (onBoundaryFields_congr h hF).trans (onBoundaryFields_boundaryOperator W hn hF.1)

end Supplements.BVBFV
