import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Assembly

/-!
# The ranks of the sectors of the tensor powers

Two sums of simples with the same weights and the same weight multiplicities of the summands have
sectors of the same dimensions in their tensor powers.

## Main results

* `Canon.WeightRepresentation.Summands.finrank_colourSector_eq`
-/

noncomputable section

open Module

namespace Canon.WeightRepresentation.Summands

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q q' : kˣ}
  {Z : WeightRepresentation D.weightLattice q} {Z' : WeightRepresentation D.weightLattice q'}
  {R : Type} [Fintype R] (S : Summands Z R) (S' : Summands Z' R)

/-- Sectors of sums of the same simples have the same dimension. -/
theorem finrank_colourSector_eq
    (h : (∀ r s, r ≠ s → ∀ x, (S.proj r).toLinearMap ((S.incl s).toLinearMap x) = 0) ∧
      ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z)
    (h' : (∀ r s, r ≠ s → ∀ x, (S'.proj r).toLinearMap ((S'.incl s).toLinearMap x) = 0) ∧
      ∀ z, ∑ r, (S'.incl r).toLinearMap ((S'.proj r).toLinearMap z) = z)
    (hwt : S.wt = S'.wt)
    (hrank : ∀ r μ, finrank k ((S.rep r).weightSpace μ) = finrank k ((S'.rep r).weightSpace μ))
    {n : ℕ} (col : Fin n → I → ℤ) (μ : I → ℤ) :
    finrank k (S.colourSector col μ) = finrank k (S'.colourSector col μ) := by
  classical
  choose s hs using fun r => (S.rep r).exists_weights
  have hs' : ∀ r, ∀ μ ∉ s r, finrank k ((S.rep r).weightSpace μ) = 0 := fun r μ hμ => by
    rw [hs r μ hμ, finrank_bot]
  obtain ⟨b, hb⟩ := S.exists_adapted_basis h.1 h.2 (fun _ _ => rfl) hs'
  obtain ⟨b', hb'⟩ := S'.exists_adapted_basis h'.1 h'.2 (fun r μ => (hrank r μ).symm) hs'
  rw [colourSector, colourSector, finrank_labelledSpan b _ hb, finrank_labelledSpan b' _ hb', hwt]

end Canon.WeightRepresentation.Summands

end
