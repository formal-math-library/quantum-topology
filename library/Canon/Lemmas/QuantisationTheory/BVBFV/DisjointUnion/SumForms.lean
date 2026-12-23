/-
Forms on a disjoint union, without a gluing.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnionExistence

/-!
# Forms on a disjoint union

For the disjoint union itself the forms made along a gluing with empty seam are those given on the
two summands.

## Main definitions

* `QuantisationTheory.BVBFV.DisjointUnion.sumChi`, `QuantisationTheory.BVBFV.DisjointUnion.sumChiDual`:
  the forms of the residual fields of the two summands, extended by zero.

## Main results

* `QuantisationTheory.BVBFV.DisjointUnion.sumChi_eq`,
  `QuantisationTheory.BVBFV.DisjointUnion.sumChiDual_eq`,
  `QuantisationTheory.BVBFV.DisjointUnion.unionPairForm_unionGluing`: they are those made along the
  gluing.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.DisjointUnion

variable {n : ℕ} {P₁ P₂ : PolarisedManifold n}

instance : IsEmpty (unionGluing P₁ P₂).S := isEmpty_unionGluing_seam P₁ P₂

/-- The folding map of the disjoint union is the identity, and so is its inverse. -/
theorem coe_symm_foldDiffeomorph : ⇑(foldDiffeomorph (unionGluing P₁ P₂)).symm = id :=
  funext (foldDiffeomorph (unionGluing P₁ P₂)).symm_apply_apply

/-- The form made along the gluing is the one given on the summands. -/
theorem unionForm_unionGluing {q : ℕ}
    (α : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (β : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    unionForm (unionGluing P₁ P₂) α β = sumPieces α β := by
  rw [unionForm, coe_symm_foldDiffeomorph]
  exact Manifold.pullback_id _

/-- So is the form on pairs of points. -/
theorem unionPairForm_unionGluing {q : ℕ} (η₁ : P₁.PairForm q) (η₂ : P₂.PairForm q) :
    unionPairForm (unionGluing P₁ P₂) η₁ η₂ = sumPairs η₁ η₂ := by
  have h : Prod.map (foldDiffeomorph (unionGluing P₁ P₂)).symm
      (foldDiffeomorph (unionGluing P₁ P₂)).symm =
        (id : (P₁.M ⊕ P₂.M) × (P₁.M ⊕ P₂.M) → (P₁.M ⊕ P₂.M) × (P₁.M ⊕ P₂.M)) := by
    rw [coe_symm_foldDiffeomorph]
    exact Prod.map_id
  rw [unionPairForm]
  exact (congrArg (fun f => Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f (sumPairs η₁ η₂)) h).trans (Manifold.pullback_id _)

variable (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂)

/-- The forms of the `A`-fields of two manifolds on their disjoint union, each extended by zero to
the other manifold. -/
def sumChi : ∀ r : W₁.Res ⊕ W₂.Res,
    Manifold.relativeForms (𝓡∂ (n + 1)) (P₁.disjointUnion P₂).M (𝓡 n) (P₁.disjointUnion P₂).incl
      (P₁.disjointUnion P₂).aPart (Sum.elim W₁.deg W₂.deg r)
  | Sum.inl r => ⟨sumPieces (W₁.chi r).1 0, unionForm_unionGluing (W₁.chi r).1 0 ▸
      (unionChi (unionGluing P₁ P₂) W₁ W₂ (Sum.inl r)).2⟩
  | Sum.inr r => ⟨sumPieces 0 (W₂.chi r).1, unionForm_unionGluing 0 (W₂.chi r).1 ▸
      (unionChi (unionGluing P₁ P₂) W₁ W₂ (Sum.inr r)).2⟩

/-- The forms of the `B`-fields of two manifolds on their disjoint union, each extended by zero to
the other manifold. -/
def sumChiDual : ∀ r : W₁.Res ⊕ W₂.Res,
    Manifold.relativeForms (𝓡∂ (n + 1)) (P₁.disjointUnion P₂).M (𝓡 n) (P₁.disjointUnion P₂).incl
      (P₁.disjointUnion P₂).bPart (n + 1 - Sum.elim W₁.deg W₂.deg r)
  | Sum.inl r => ⟨sumPieces (W₁.chiDual r).1 0, unionForm_unionGluing (W₁.chiDual r).1 0 ▸
      (unionChiDual (unionGluing P₁ P₂) W₁ W₂ (Sum.inl r)).2⟩
  | Sum.inr r => ⟨sumPieces 0 (W₂.chiDual r).1, unionForm_unionGluing 0 (W₂.chiDual r).1 ▸
      (unionChiDual (unionGluing P₁ P₂) W₁ W₂ (Sum.inr r)).2⟩

/-- They are the forms made along the gluing. -/
theorem sumChi_eq : sumChi W₁ W₂ = unionChi (unionGluing P₁ P₂) W₁ W₂ := by
  funext r
  rcases r with r | r <;> exact Subtype.ext (unionForm_unionGluing _ _).symm

/-- They are the forms made along the gluing. -/
theorem sumChiDual_eq : sumChiDual W₁ W₂ = unionChiDual (unionGluing P₁ P₂) W₁ W₂ := by
  funext r
  rcases r with r | r <;> exact Subtype.ext (unionForm_unionGluing _ _).symm

end QuantisationTheory.BVBFV.DisjointUnion
