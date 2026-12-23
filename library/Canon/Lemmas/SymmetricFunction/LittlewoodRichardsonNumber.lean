/-
The Littlewood–Richardson coefficients are non-negative.
-/
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Canon.Lemmas.TopologicalVertex.SkewExpansion

/-!
# The Littlewood–Richardson coefficients are numbers of the Hecke algebras

The coefficient `c^γ_(αβ)` of a Schur function in a product of two is the rank, in the
representation of shape `γ`, of the product of primitive idempotents of shapes `α` and `β` on
strands side by side (`HeckeAlgebraB.ContentRep.lrNumber`).  So it is a natural number.

## Main results

* `SymmetricFunction.lrCoeff_eq_lrNumber`: the coefficients are these ranks.
* `SymmetricFunction.lrCoeff_nonneg`: they are not negative.
-/

open Finset

namespace SymmetricFunction

variable {α β γ : YoungDiagram}

/-- **The Littlewood–Richardson coefficients are ranks.** -/
theorem lrCoeff_eq_lrNumber (h : α.card + β.card = γ.card) :
    lrCoeff α β γ = HeckeAlgebraB.ContentRep.lrNumber α β γ := by
  classical
  have key : schur ℤ α * schur ℤ β = ∑ A ∈ LMOV.diagramsOfSize (α.card + β.card),
      (HeckeAlgebraB.ContentRep.lrNumber α β A : ℤ) • schur ℤ A := by
    refine MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
    simp only [map_mul, map_sum, map_zsmul, TopologicalVertex.map_intCast_schur,
      LMOV.Congruence.schur_mul_schur_eq_sum_lrNumber rfl rfl]
    exact sum_congr rfl fun A _ => by rw [natCast_zsmul, Nat.cast_smul_eq_nsmul]
  rw [lrCoeff, key]
  simp only [map_sum, map_zsmul, ← schurBasis_apply, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, sum_ite_eq', LMOV.mem_diagramsOfSize.2 h.symm, if_true]

/-- **The Littlewood–Richardson coefficients are not negative.** -/
theorem lrCoeff_nonneg (α β γ : YoungDiagram) : 0 ≤ lrCoeff α β γ := by
  by_cases h : α.card + β.card = γ.card
  · rw [lrCoeff_eq_lrNumber h]
    exact Int.natCast_nonneg _
  · exact (not_ne_iff.1 fun h0 => h (TopologicalVertex.card_add_card_of_lrCoeff_ne_zero h0)).ge

end SymmetricFunction
