import Canon.Lemmas.LambdaLattice.Conjugate
import Canon.Lemmas.Subfactor.Chirality.CupVectors

/-!
# The phase of the conjugate lattice

A capless element of a lattice is a capless element of the conjugate lattice, with the same cup
insertions; if the phase there is `ω`, it is `conj ω` in the conjugate.

* `LambdaLattice.IsCapless.conjugate`, `LambdaLattice.star_cupSide_conjugate`: the two statements.
-/

open scoped ComplexConjugate
open ConjugateSpace

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The conjugate lattice has the same words in the Jones projections. -/
theorem asc_conjugate (i m : ℕ) : L.conjugate.asc i m = toConj (L.asc i m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show L.conjugate.asc i m * toConj (L.e (i + m + 1)) = _
    rw [ih]
    rfl

/-- The conjugate lattice has the same box with a string on its left. -/
theorem cupSide_conjugate (n : ℕ) (x : 𝔄) :
    L.conjugate.cupSide n (toConj x) = toConj (L.cupSide n x) := by
  rw [cupSide, cupSide, asc_conjugate, toConj_smul, map_pow, Complex.conj_ofReal]
  rfl

variable {L} {n : ℕ} {x : 𝔄}

/-- A capless element is capless in the conjugate lattice. -/
theorem IsCapless.conjugate (h : L.IsCapless n x) : L.conjugate.IsCapless n (toConj x) where
  mem := h.mem
  star_eq := congrArg toConj h.star_eq
  mul_e j h₁ h₂ := congrArg toConj (h.mul_e j h₁ h₂)
  cond_right := congrArg toConj h.cond_right
  cond_left := congrArg toConj h.cond_left

/-- The phase in the conjugate lattice is the conjugate phase. -/
theorem star_cupSide_conjugate {ω : ℂ} (h : star (L.cupSide n x) = ω • L.cupSide n x) :
    star (L.conjugate.cupSide n (toConj x)) = conj ω • L.conjugate.cupSide n (toConj x) := by
  rw [cupSide_conjugate, ← toConj_smul, ← h]
  rfl

end LambdaLattice
