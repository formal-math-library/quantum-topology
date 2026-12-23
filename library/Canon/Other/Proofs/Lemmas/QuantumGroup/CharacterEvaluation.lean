import Canon.Other.Proofs.Lemmas.QuantumGroup.AlternatingCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Linkage
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylFiltrationCharacter

/-!
# Weyl's formula at the points of the monodromy characters

The sum of the character of a weight over the weights of a module is the value of the formal
character, so on a Weyl module it is, after multiplying by the alternating sum at `ρ`, the
alternating sum at the highest weight plus `ρ`, whatever the parameter.

## Main statements

* `Canon.LusztigSpecialisation.weightedCharacterSum_mul_alternatingCharacter`
-/

noncomputable section

open Finsupp Module

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I) {k : Type*} [Field k]

/-- The evaluation of the group ring of the weights at the character of `x`. -/
def characterEval (s : kˣ) (x : I → ℤ) : AddMonoidAlgebra ℤ (I → ℤ) →+* k :=
  (AddMonoidAlgebra.lift ℤ k (I → ℤ) (D.monodromyCharacter s x)).toRingHom

variable {D}

/-- The value of a group ring element is the sum of its coefficients times the character. -/
lemma characterEval_apply (s : kˣ) (x : I → ℤ) (f : AddMonoidAlgebra ℤ (I → ℤ)) :
    D.characterEval s x f =
      f.coeff.sum fun μ c => (c : k) * D.monodromyCharacter s x (.ofAdd μ) := by
  simp only [characterEval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_apply]
  exact Finsupp.sum_congr fun μ _ => by simp [Algebra.smul_def]

/-- The value of an alternating sum of the group ring. -/
lemma IsFiniteType.characterEval_alternatingSum (h : D.IsFiniteType) (s : kˣ) (x y : I → ℤ) :
    D.characterEval s x (D.alternatingSum y) = D.alternatingCharacter s x y := by
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  rw [alternatingSum, alternatingCharacter, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    map_sum]
  exact Finset.sum_congr rfl fun w _ => by simp [characterEval_apply]

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ : kˣ}
  {W : Type} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] [FiniteDimensional k W]

/-- The weighted sum of a character is the value of the formal character. -/
lemma weightedCharacterSum_eq_characterEval (s : kˣ) (x : I → ℤ) :
    weightedCharacterSum D ζ W s x = D.characterEval s x (formalCharacter D ζ W) := by
  rw [CartanDatum.characterEval_apply, weightedCharacterSum, Finsupp.sum,
    finsum_eq_sum_of_support_subset _ (s := (formalCharacter D ζ W).coeff.support) fun μ hμ => by
      simp only [Function.mem_support] at hμ
      refine Finsupp.mem_support_iff.2 fun h0 => hμ ?_
      rw [formalCharacter_coeff, Nat.cast_eq_zero] at h0
      rw [h0, Nat.cast_zero, zero_mul]]
  exact Finset.sum_congr rfl fun μ _ => by rw [formalCharacter_coeff]; simp

/-- Weyl's formula: the weighted sum over a Weyl module times the alternating sum at `ρ` is the
alternating sum at the highest weight plus `ρ`. -/
theorem weightedCharacterSum_mul_alternatingCharacter (hD : D.IsFiniteType) (n : I → ℕ)
    (s : kˣ) (x : I → ℤ) :
    weightedCharacterSum D ζ (WeylModule D ζ n) s x *
        D.alternatingCharacter s x D.weylVector =
      D.alternatingCharacter s x ((fun i => (n i : ℤ)) + D.weylVector) := by
  have := finite_weylModule_of_isFiniteType (ζ := ζ) hD n
  rw [weightedCharacterSum_eq_characterEval, formalCharacter_weylModule hD,
    ← hD.characterEval_alternatingSum, ← map_mul,
    (hD.weylCharacter_spec (l := fun i => (n i : ℤ)) fun i => Int.natCast_nonneg _).2.2,
      hD.characterEval_alternatingSum]

end LusztigSpecialisation

end Canon

end
