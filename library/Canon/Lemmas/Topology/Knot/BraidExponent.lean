import Canon.Topology.Knot.Braid.Group

/-!
# The exponent sum on Artin's braid group

The homomorphism `B_n → ℤ` that sends every Artin generator to `1`, for the braid group given
by the Coxeter presentation of type `A_{n-1}`.
-/

namespace BraidGroup

variable {n : ℕ}

/-- The exponent-sum homomorphism `B_n → ℤ`: every Artin generator `σ_i` goes to `1`. Both sides
of a braid relation are words of the same length, so the assignment respects the relations. -/
def exponentHom (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) (by
    rintro r ⟨⟨i, i'⟩, rfl⟩
    have h : ∀ l : List (Fin (n - 1)),
        FreeGroup.lift (fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ))
          (l.map FreeGroup.of).prod = Multiplicative.ofAdd (1 : ℤ) ^ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp [ih, pow_succ']
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv, h,
      CoxeterSystem.length_alternatingWord]
    rw [(CoxeterMatrix.A (n - 1)).symmetric i' i, mul_inv_cancel])

/-- The exponent sum of an Artin generator is `1`. -/
theorem exponentHom_sigma (i : Fin (n - 1)) :
    exponentHom n (sigma i) = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of _

end BraidGroup
