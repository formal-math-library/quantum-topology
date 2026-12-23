import Canon.DerivedGeometry.DifferentialOperator
import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Mathlib.Tactic.NoncommRing

/-!
# Operators twisted by the exponential of a function

Conjugation of differential operators by the exponential of a function `ψ` keeps functions and
carries a derivation `D` to `D + D ψ`. The exponential itself is not needed: the commutator with
`ψ` lowers the order, so it has an exponential on the operators.

## Main definitions

* `DerivedGeometry.expTwist`: the automorphism `P ↦ exp (-ψ) P exp ψ`.

## Main results

* `DerivedGeometry.expTwist_mulOperator`, `DerivedGeometry.expTwist_derivation`: its values on
  functions and on derivations.
-/

noncomputable section

open Module.End (locExp locExpEquiv truncExp)

section Conjugation

variable (k : Type*) {D : Type*} [Field k] [Ring D] [Algebra k D]

/-- The commutator with an element of an algebra. -/
def commutatorWith (a : D) : Module.End k D :=
  LinearMap.mulRight k a - LinearMap.mulLeft k a

theorem commutatorWith_apply (a P : D) : commutatorWith k a P = P * a - a * P :=
  rfl

theorem commutatorWith_of_commute {a P : D} (h : Commute P a) : commutatorWith k a P = 0 := by
  rw [commutatorWith_apply, h.eq, sub_self]

variable {k} [CharZero k]

/-- **Conjugation by an exponential**: the automorphism `P ↦ exp (-a) P exp a` of an algebra, for an
element `a` whose commutator is locally nilpotent. -/
def expConj (a : D) (h : ∀ P, ∃ n, (commutatorWith k a ^ n) P = 0) : D ≃ₐ[k] D :=
  AlgEquiv.ofLinearEquiv (locExpEquiv (commutatorWith k a) h)
    (by
      have h₁ : (commutatorWith k a ^ 1) 1 = 0 := by
        rw [pow_one, commutatorWith_of_commute k (Commute.one_left a)]
      refine (Module.End.locExp_apply_eq_truncExp h h₁ le_rfl).trans ?_
      simp [Module.End.truncExp_apply])
    fun P Q => by
      obtain ⟨N, hN⟩ := h P
      obtain ⟨M, hM⟩ := h Q
      obtain ⟨K, hK⟩ := h (P * Q)
      let I := N + M + K
      have := Module.End.truncExp_bilin_sub_mem (LinearMap.mul k D) (DA := commutatorWith k a)
        (DV := commutatorWith k a) (DW := commutatorWith k a)
        (fun P Q => by
          simp only [LinearMap.mul_apply', commutatorWith_apply]
          noncomm_ring) P Q ⊥ I fun i j hij => by
            rcases le_or_gt N i with hi | hi
            · simp [Module.End.pow_map_zero_of_le hi hN]
            · simp [Module.End.pow_map_zero_of_le (show M ≤ j by omega) hM]
      rw [Submodule.mem_bot, sub_eq_zero] at this
      show locExp _ h (P * Q) = locExp _ h P * locExp _ h Q
      rw [Module.End.locExp_apply_eq_truncExp h hN (show N ≤ I by omega),
        Module.End.locExp_apply_eq_truncExp h hM (show M ≤ I by omega),
        Module.End.locExp_apply_eq_truncExp h hK (show K ≤ I by omega)]
      exact this.symm

variable {a : D} (h : ∀ P, ∃ n, (commutatorWith k a ^ n) P = 0) {P : D}

/-- An element that commutes with `a` is not changed. -/
theorem expConj_of_commute (hP : Commute P a) : expConj a h P = P := by
  have h₁ : (commutatorWith k a ^ 1) P = 0 := by
    rw [pow_one, commutatorWith_of_commute k hP]
  refine (Module.End.locExp_apply_eq_truncExp h h₁ le_rfl).trans ?_
  simp [Module.End.truncExp_apply]

/-- An element whose commutator commutes with `a` changes by its commutator. -/
theorem expConj_of_commute_commutator (hP : Commute (P * a - a * P) a) :
    expConj a h P = P + (P * a - a * P) := by
  have h₂ : (commutatorWith k a ^ 2) P = 0 := by
    rw [pow_two, Module.End.mul_apply, commutatorWith_apply k a P, commutatorWith_of_commute k hP]
  refine (Module.End.locExp_apply_eq_truncExp h h₂ le_rfl).trans ?_
  simp [Module.End.truncExp_apply, Finset.sum_range_succ, commutatorWith_apply]

end Conjugation

namespace DerivedGeometry

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- The commutator with a function is locally nilpotent on operators. -/
theorem exists_commutatorWith_pow_eq_zero (ψ : A) (P : differentialOperators k A) :
    ∃ n, (commutatorWith k (mulOperator (k := k) ψ) ^ n) P = 0 := by
  obtain ⟨P, n, hP⟩ := P
  refine ⟨n + 1, ?_⟩
  induction n generalizing P with
  | zero =>
    rw [zero_add, pow_one]
    refine Subtype.ext (LinearMap.ext fun a => ?_)
    show P (ψ • a) - ψ • P a = 0
    rw [hP, sub_self]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih _ (hP ψ)

variable [CharZero k]

/-- **Conjugation of operators by the exponential of a function.** -/
def expTwist (ψ : A) : differentialOperators k A ≃ₐ[k] differentialOperators k A :=
  expConj (mulOperator (k := k) ψ) (exists_commutatorWith_pow_eq_zero ψ)

/-- Functions are not changed. -/
@[simp]
theorem expTwist_mulOperator (ψ a : A) :
    expTwist ψ (mulOperator (k := k) a) = mulOperator a :=
  expConj_of_commute _ ((Commute.all a ψ).map mulOperator)

/-- A derivation `D` becomes `D + D ψ`. -/
theorem expTwist_derivation (ψ : A) {P : differentialOperators k A} {D : Derivation k A A}
    (hP : ∀ a, (P : Module.End k A) a = D a) :
    expTwist ψ P = P + mulOperator (k := k) (D ψ) := by
  have h : P * mulOperator ψ - mulOperator ψ * P = mulOperator (k := k) (D ψ) := by
    refine Subtype.ext (LinearMap.ext fun a => ?_)
    show (P : Module.End k A) (ψ * a) - ψ * (P : Module.End k A) a = D ψ * a
    rw [hP, hP, D.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  refine (expConj_of_commute_commutator _ ?_).trans (congrArg (P + ·) h)
  rw [h]
  exact (Commute.all _ _).map mulOperator

end DerivedGeometry

end
