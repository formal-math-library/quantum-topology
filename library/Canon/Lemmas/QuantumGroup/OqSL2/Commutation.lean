/-
The scalar by which the generators `a` and `b` of `O_q(SL(2))` commute.
-/
import Canon.Lemmas.QuantumGroup.OqSL2.Basic

/-!
# The commutation scalar of `a` and `b` in `O_q(SL(2))`

In `QuantumGroup.OqSL2 R q` the generators satisfy `b a = q a b`, and the ordered monomial `a b`
is a vector of the monomial basis.  Hence the parameter can be read off the algebra: an identity
`a b = r b a` holds only for the scalars `r` with `r q = 1`.
-/

namespace QuantumGroup

namespace OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- If `a b = r b a` in `O_q(SL(2))` for a scalar `r`, then `r q = 1`: the monomial `a b` is a
basis vector, and `b a = q a b`. -/
theorem mul_eq_one_of_a_mul_b_eq_smul {r : R} (h : (a * b : OqSL2 R q) = r • (b * a)) :
    r * q = 1 := by
  have hv : monomialBasis R q (Sum.inl (0, 1, 1)) = a * b := by
    simp [monomialBasis_inl]
  rw [b_mul_a, Units.smul_def, smul_smul, ← hv] at h
  have h1 := congrArg (fun x => (monomialBasis R q).repr x (Sum.inl (0, 1, 1))) h
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at h1
  exact h1.symm

end OqSL2

end QuantumGroup
