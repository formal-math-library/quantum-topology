/-
Lagrangian subspaces made of one kind of fields on each of two pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Symplectic
import Canon.FieldTheoryResults.BVBFV.ResidualFrame

/-!
# Lagrangian subspaces made of one kind of fields on each piece

On two pieces, the residual fields with `A` zero on the second piece and `B` zero on the first are
orthogonal to each other.  So a Lagrangian subspace of the orthogonal of the reduced space that
consists of such fields contains all of them that are orthogonal to the reduced space.

## Main results

* `Supplements.mem_iff_of_isLagrangianFrame`: the elements of such a Lagrangian subspace.
-/

open BVBFV FieldTheoryResults.BVBFV

noncomputable section

namespace Supplements

variable {n : ℕ} {ι ρ₁ ρ₂ ρ : Type} [Fintype ι] [Fintype ρ₁] [Fintype ρ₂] {deg : ρ₁ ⊕ ρ₂ → ℕ}

/-- Fields with `A` zero on the second piece and `B` zero on the first are orthogonal. -/
theorem coordinatePairing_eq_zero_of_oneKind {v w : Bool × ι × (ρ₁ ⊕ ρ₂) → ℝ}
    (hv : (∀ i r, v (true, i, Sum.inr r) = 0) ∧ ∀ i r, v (false, i, Sum.inl r) = 0)
    (hw : (∀ i r, w (true, i, Sum.inr r) = 0) ∧ ∀ i r, w (false, i, Sum.inl r) = 0) :
    coordinatePairing n deg v w = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
  cases r with
  | inl r => rw [hv.2, hw.2, zero_mul, mul_zero, add_zero, mul_zero]
  | inr r => rw [hv.1, hw.1, zero_mul, mul_zero, add_zero, mul_zero]

/-- **A Lagrangian subspace of fields with `A` zero on the second piece and `B` zero on the first**
contains all such fields that are orthogonal to the embedded space. -/
theorem mem_iff_of_isLagrangianFrame {M : Bool × ι × ρ → Bool × ι × (ρ₁ ⊕ ρ₂) → ℝ}
    {L : Submodule ℝ (Bool × ι × (ρ₁ ⊕ ρ₂) → ℝ)} {m : ℕ} {de : Fin m → ℤ}
    {e f : Fin m → Bool × ι × (ρ₁ ⊕ ρ₂) → ℝ} (h : IsLagrangianFrame n deg M L de e f)
    (hL : ∀ v ∈ L, (∀ i r, v (true, i, Sum.inr r) = 0) ∧ ∀ i r, v (false, i, Sum.inl r) = 0)
    {v : Bool × ι × (ρ₁ ⊕ ρ₂) → ℝ} :
    v ∈ L ↔ (∀ i r, v (true, i, Sum.inr r) = 0) ∧ (∀ i r, v (false, i, Sum.inl r) = 0) ∧
      ∀ x, coordinatePairing n deg v (M x) = 0 := by
  obtain ⟨rfl, -, horth, hdual, hspan⟩ := h
  have key := QuantisationTheory.BVBFV.mem_lagrangian_iff horth hspan hdual v
  refine ⟨fun hv => ⟨(hL v hv).1, (hL v hv).2, (key.1 hv).1⟩, fun hv => key.2 ⟨hv.2.2, fun r => ?_⟩⟩
  exact coordinatePairing_eq_zero_of_oneKind ⟨hv.1, hv.2.1⟩
    (hL _ (Submodule.subset_span (Set.mem_range_self r)))

end Supplements
