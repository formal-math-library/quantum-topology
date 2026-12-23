import Canon.Lemmas.MainEquivalence.Coefficients.TwistedInverseImage
import Canon.Lemmas.FurtherProofs.LaszloLoops.TensorExp

/-!
# Twists by sums of functions

Functions commute, so the twist of operators, and of modules over them, by the exponential of a sum
of functions is the composite of the twists.

## Main results

* `DerivedGeometry.expTwist_add`: the twist of operators by a sum is the composite.
* `DerivedGeometry.SmoothCrystals.twistAdd`: the same for modules.
-/

noncomputable section

universe u

open CategoryTheory

section Conjugation

variable {k D : Type*} [Field k] [Ring D] [Algebra k D] {a b : D}

/-- The commutators with commuting elements commute. -/
theorem Commute.commutatorWith (h : Commute a b) :
    Commute (commutatorWith k a) (commutatorWith k b) := by
  refine LinearMap.ext fun P => ?_
  have h' : P * (b * a) = P * (a * b) := by rw [h.eq]
  have h'' : b * a * P = a * b * P := by rw [h.eq]
  rw [Module.End.mul_apply, Module.End.mul_apply, commutatorWith_apply, commutatorWith_apply,
    commutatorWith_apply, commutatorWith_apply, sub_mul, mul_sub, sub_mul, mul_sub, mul_assoc P b a,
    mul_assoc P a b, ← mul_assoc b a P, ← mul_assoc a b P, h', h'', mul_assoc, mul_assoc,
    mul_assoc a P b]
  abel

variable (k a b) in
/-- The commutator with a sum. -/
theorem commutatorWith_add :
    commutatorWith k (a + b) = commutatorWith k a + commutatorWith k b := by
  refine LinearMap.ext fun P => ?_
  rw [LinearMap.add_apply, commutatorWith_apply, commutatorWith_apply, commutatorWith_apply,
    mul_add, add_mul]
  abel

/-- Conjugation by the exponential of a sum of commuting elements. -/
theorem expConj_add [CharZero k] (h : Commute a b)
    (ha : ∀ P, ∃ n, (commutatorWith k a ^ n) P = 0)
    (hb : ∀ P, ∃ n, (commutatorWith k b ^ n) P = 0)
    (hab : ∀ P, ∃ n, (commutatorWith k (a + b) ^ n) P = 0) (P : D) :
    expConj (a + b) hab P = expConj a ha (expConj b hb P) :=
  (LinearMap.congr_fun (LaszloLoops.locExp_congr (commutatorWith_add k a b) hab
    (commutatorWith_add k a b ▸ hab)) P).trans
      (LaszloLoops.locExp_add_apply h.commutatorWith ha hb _ P)

end Conjugation

namespace DerivedGeometry

/-- The twist by a sum is the composite of the twists. -/
theorem expTwist_add {k A : Type*} [Field k] [CommRing A] [Algebra k A] [CharZero k] (ψ ψ' : A)
    (P : differentialOperators k A) : expTwist (ψ + ψ') P = expTwist ψ (expTwist ψ' P) := by
  have key := expConj_add (k := k) ((Commute.all ψ ψ').map (mulOperator (k := k)))
    (exists_commutatorWith_pow_eq_zero ψ) (exists_commutatorWith_pow_eq_zero ψ')
    (map_add (mulOperator (k := k)) ψ ψ' ▸ exists_commutatorWith_pow_eq_zero (ψ + ψ')) P
  refine Eq.trans ?_ key
  delta expTwist
  congr 2
  exact map_add _ _ _

namespace SmoothCrystals

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]

/-- Twists compose to the twist by the sum. -/
def twistAdd (ψ ψ' : R) : twist (k := k) ψ ⋙ twist ψ' ≅ twist (ψ + ψ') :=
  (ModuleCat.restrictScalarsComp' _ _ _ (RingHom.ext fun P => expTwist_add ψ ψ' P)).symm

end SmoothCrystals

end DerivedGeometry
