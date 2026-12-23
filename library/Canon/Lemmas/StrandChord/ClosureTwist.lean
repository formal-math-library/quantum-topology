/-
The closure of a braid to a knot does not depend on the associator.
-/
import Canon.Lemmas.StrandChord.BraidRepTwist
import Canon.Lemmas.StrandChord.ClosureHilbert90
import Canon.Lemmas.StrandChord.TwistInduction

/-!
# Twists under the closure along a permutation

The images of a braid for two associators differ by a twist `x ↦ P⁻¹ * x * τ(P)`, `τ` the
permutation of the braid.  The closure along `τ` is a twisted trace, so it does not see the twist,
also after multiplication by a central element.

## Main result

* `StrandChord.BraidRep.closurePerm_component_braidRep_mul_congr`
-/

namespace StrandChord.BraidRep

open CompletedChordAlgebra Braid

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ Φ' : CompletedChordAlgebra R (Fin 3)} {n : ℕ}

/-- The closure along the permutation of a braid of the image of the braid times a central
element is the same for all associators. -/
theorem closurePerm_component_braidRep_mul_congr (h : IsAssociator R Φ) (h' : IsAssociator R Φ')
    {c : CompletedChordAlgebra R (Fin n)} (hc : ∀ x, Commute c x)
    (β : BraidGroup n) (x₀ : Fin n) (d : ℕ) :
    ChordAlgebra.closurePerm R (BraidGroup.toPerm n β) x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
          ((braidRep h' n β).left.val * c)) =
      ChordAlgebra.closurePerm R (BraidGroup.toPerm n β) x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
          ((braidRep h n β).left.val * c)) := by
  obtain ⟨F, hsym, -, -, rfl⟩ := exists_symmetric_twist R h h'
  rw [left_braidRep_twist h F hsym h' n β, Units.val_mul, Units.val_mul]
  obtain ⟨P, hP⟩ : ∃ P, P = nestProd R F n n := ⟨_, rfl⟩
  rw [← hP]
  have e : ((permAut R (Fin n) (BraidGroup.toPerm n β) P).val :
      CompletedChordAlgebra R (Fin n)) = permute R (BraidGroup.toPerm n β) P.val := rfl
  rw [e]
  have e2 : (P⁻¹).val * (braidRep h n β).left.val * permute R (BraidGroup.toPerm n β) P.val * c =
      ((P⁻¹).val * ((braidRep h n β).left.val * c)) * permute R (BraidGroup.toPerm n β) P.val := by
    simp only [mul_assoc, (hc _).eq]
  rw [e2, closurePerm_component_mul_permute, ← mul_assoc, Units.mul_inv, one_mul]

end StrandChord.BraidRep
