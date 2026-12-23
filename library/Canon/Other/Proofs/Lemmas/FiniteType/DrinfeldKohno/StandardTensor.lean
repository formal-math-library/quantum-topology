import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.EnvelopingPower
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Casimir

/-!
# Existence of the standard Casimir tensor

In finite type the Lie algebra of a Cartan datum has a standard Casimir tensor, and a standard
Casimir tensor is a quasitriangular tensor, so the Knizhnik–Zamolodchikov connection that it
defines is flat.

## Main results

* `Canon.FiniteType.exists_isStandardCasimir`
* `Canon.FiniteType.IsStandardCasimir.isQuasitriangularTensor`
-/

noncomputable section

open scoped TensorProduct

namespace Canon.FiniteType

open SerreAlgebra

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I}

/-- In finite type there is a standard Casimir tensor. -/
theorem exists_isStandardCasimir (hD : D.IsFiniteType) :
    ∃ t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ, IsStandardCasimir D t := by
  have hd : ∀ i, (D.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (D.d_pos i).ne'
  obtain ⟨B, hsymm, hinv, hB⟩ := exists_invariantForm (k := ℂ) hD (fun i => (D.d i : ℂ)⁻¹)
    fun i j => by
      have h := congrArg (Int.cast : ℤ → ℂ) (D.symmetrizable i j)
      push_cast at h
      field_simp [hd i, hd j]
      linear_combination -h
  obtain ⟨t, ht, -, -, -⟩ := exists_casimirTensor.{0} hD hsymm hinv
    (w := fun i => (D.d i : ℂ)⁻¹) hB fun i => inv_ne_zero (hd i)
  exact ⟨t, B, hsymm, hinv, fun i => by
    change (D.d i : ℂ) * B (genE ℂ _ i) (genF ℂ _ i) = 1
    rw [hB i, mul_inv_cancel₀ (hd i)], ht⟩

/-- The standard Casimir tensor is symmetric and invariant. -/
theorem IsStandardCasimir.isQuasitriangularTensor (hD : D.IsFiniteType)
    {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} (ht : IsStandardCasimir D t) :
    IsQuasitriangularTensor t where
  symm := (standardCasimir_spec hD ht).1
  invariant x := by
    rw [← (standardCasimir_spec hD ht).2.1 x]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => rw [lie_add, map_add, map_add, ha, hb]; abel

end Canon.FiniteType
