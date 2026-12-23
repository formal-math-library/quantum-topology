import Canon.Lemmas.QuantumGroup.HighestWeight.SignTwist
import Canon.Published3.QuantumGroup.SignCharacter

/-!
# The sign characters of a quantum group

The one-dimensional representations of a quantum group that send each `K_i` to a sign are indexed
by truth values or by units of the integers. The two families agree, and the classification of the
characters by truth values is the inverse of the official family.

## Main results

* `Published3.Links.SignCharacter.signCharacter_eq`: the characters agree.
* `Published3.Links.SignCharacter.characterEquiv_symm_apply`: the classification of the characters.
-/

namespace Published3.Links.SignCharacter

open _root_.QuantumGroup

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- **Sign characters agree**: the character for the truth values `b` is the official character for
the signs that are `1` where `b` is true. -/
theorem signCharacter_eq (b : I → Bool) :
    Uq.signCharacter k q C b = signCharacter k q C fun i => if b i then 1 else -1 := by
  refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [Uq.signCharacter_E, signCharacter, Uq.lift_E]
  · rw [Uq.signCharacter_F, signCharacter, Uq.lift_F]
  · rw [Uq.signCharacter_K_single, signCharacter, Uq.lift_K]
    by_cases h : b i <;> simp [h]

/-- **Classifications of the characters agree**: when `q` is not a root of unity and `2 ≠ 0`, the
character that corresponds to the truth values `b` is the official sign character. -/
theorem characterEquiv_symm_apply (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h2 : (2 : k) ≠ 0)
    (b : I → Bool) :
    (Uq.characterEquiv (C := C) hq h2).symm b =
      signCharacter k q C fun i => if b i then 1 else -1 :=
  signCharacter_eq b

end Published3.Links.SignCharacter
