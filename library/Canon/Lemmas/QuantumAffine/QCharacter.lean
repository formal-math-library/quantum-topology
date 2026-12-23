import Canon.Lemmas.QuantumAffine.QCharacterGlue
import Canon.Lemmas.RootSystem.SemisimpleCoprime

/-!
# The monomials of q-characters

The monomials of a q-character are those with a nonzero eigenspace, and in finite type the
strings at the neighbours of a node are short.
-/

open Module

namespace QuantumGroup

/-- In finite type a string at a neighbour of `i` is shorter than `q_i`. -/
theorem CartanDatum.IsFiniteType.shortStrings {I : Type*} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} (hC : C.IsFiniteType) :
    _root_.QuantumAffine.ShortStrings C.cartan C.d := by
  intro i j hji hneg
  have h4 := hC.cartan_mul_cartan_lt_four hji
  have hsym := C.symm j i
  have hd := C.d_pos i
  have hd' : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  have hneg' : C.cartan i j < 0 := by nlinarith [C.cartan_nonpos i j (Ne.symm hji)]
  rcases eq_or_lt_of_le (show C.cartan i j ≤ -1 by omega) with h1 | h1
  · rw [h1] at hsym
    nlinarith
  · have h2 : C.cartan j i = -1 := by nlinarith
    rw [h2]
    simpa using hd

namespace QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

variable [FiniteDimensional ℂ V]

/-- The support of the q-character: the monomials with a nonzero eigenspace. -/
theorem coeff_qCharacter_ne_zero_iff (h1 : IsTypeOne C q V) (hq : ¬ IsOfFinOrder q)
    (m : I × ℂˣ →₀ ℤ) : (qCharacter C q V).coeff m ≠ 0 ↔
      (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).lSpace (monomialEigen C.d q m) ≠ ⊥ := by
  rw [coeff_qCharacter h1 hq, Ne, Nat.cast_eq_zero, Submodule.finrank_eq_zero]

end QuantumAffine

end QuantumGroup
