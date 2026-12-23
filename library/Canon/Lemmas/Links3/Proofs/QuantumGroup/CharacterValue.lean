import Canon.Bridge.Proofs.QuantumGroup.Modules
import Canon.Other.Proofs.Lemmas.QuantumGroup.Linkage
import Canon.Published3.QuantumGroup.RestrictedCharacter

/-!
# Values of characters at a root of unity

The proofs of the linkage principle evaluate the character of a module at the character
`η ↦ s ^ (2 g L (x | η))` of the weight lattice.  This is the value of the official formal
character.

## Main result

* `Published3.Links.CharacterValue.weightedCharacterSum_eq`
-/

open QuantumGroup

namespace Published3.Links.CharacterValue

variable {I : Type} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  (ζ : kˣ) (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Module (Canon.LusztigSpecialisation C.toOther ζ) V]
  [IsScalarTower k (Canon.LusztigSpecialisation C.toOther ζ) V]

/-- **The value of a character.**  The weighted sum of the proofs over the weights of a module is
the value of its official formal character at the character of the weight lattice which the proofs
attach to `s` and `x`. -/
theorem weightedCharacterSum_eq (s : kˣ) (x : I → ℤ) :
    Canon.LusztigSpecialisation.weightedCharacterSum C.toOther ζ V s x =
      AddMonoidAlgebra.lift ℤ k (I → ℤ) (C.toOther.monodromyCharacter s x)
        (QuantumGroup.restrictedCharacter (RestrictedUq.otherRep C ζ V)) := by
  have hcoeff : ∀ η, (QuantumGroup.restrictedCharacter (RestrictedUq.otherRep C ζ V)).coeff η =
      (Module.finrank k (Canon.LusztigSpecialisation.weightSpace C.toOther ζ V η) : ℤ) := by
    intro η
    rw [QuantumGroup.restrictedCharacter, RestrictedUq.coeff_character,
      RestrictedUq.weightSpace_otherRep]
  rw [AddMonoidAlgebra.lift_apply]
  refine (finsum_eq_sum_of_support_subset _ fun η hη =>
    Finsupp.mem_support_iff.2 fun h0 => hη ?_).trans (Finset.sum_congr rfl fun η _ => ?_)
  · rw [hcoeff, Nat.cast_eq_zero] at h0
    simp only [h0, Nat.cast_zero, zero_mul]
  · rw [hcoeff]
    simp

end Published3.Links.CharacterValue
