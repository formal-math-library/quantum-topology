import Canon.Lemmas.QuantumTorus.MutationEquiv
import Canon.Lemmas.QuantumTorus.FractionField

/-!
# Quantum mutation on the skew field of fractions of a quantum torus

The automorphism `TwistedBasis.mutationEquiv` for the quantum torus `Skein.QuantumTorus R t ω`
itself: for a direction `(v, s)` for a unit `q` (`Skein.DilogTwist.IsDirection`) and an additive
functional positive on `v`, the automorphism of `Skein.QuantumTorus.FractionField R t ω` with
`e k ↦ F_(s k) (e v) * e k`.

## Main definitions and results

* `Skein.QuantumTorus.mutationEquiv`: the automorphism.
* `Skein.QuantumTorus.mutationEquiv_e`: its values on the generators.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {t : Rˣ} {Λ : Type*} [AddCommGroup Λ]
  [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

omit [IsDomain R] [UniqueSums Λ] in
/-- The basis vector of the quantum torus at `0` is the unit. -/
theorem basis_zero : basis (R := R) t ω 0 = 1 := by
  rw [basis_apply, e_zero]

omit [IsDomain R] [UniqueSums Λ] in
/-- In a direction `(v, s)` the basis vectors commute with the one at `v` up to
`q ^ (2 * s k)`. -/
theorem basis_mul_basis_comm {q : Rˣ} {v : Λ} {s : Λ →+ ℤ}
    (hd : DilogTwist.IsDirection t q ω v s) (k : Λ) :
    basis (R := R) t ω k * basis t ω v =
      ((q ^ (2 * s k) : Rˣ) : R) • (basis t ω v * basis t ω k) := by
  rw [basis_apply, basis_apply, e_mul_e_comm, hd.2 k]

/-- The mutation of the skew field of fractions of a quantum torus in the direction `(v, s)`:
the automorphism with `e k ↦ F_(s k) (e v) * e k`. -/
noncomputable def mutationEquiv (q : Rˣ) (v : Λ) (s : Λ →+ ℤ)
    (hd : DilogTwist.IsDirection t q ω v s) (ℓ : Λ →+ ℤ) (hℓ : 0 < ℓ v) :
    FractionField R t ω ≃ₐ[R] FractionField R t ω :=
  TwistedBasis.mutationEquiv (basis t ω) (fun u w => ((t ^ ω u w : Rˣ) : R)) basis_mul_basis
    basis_zero q v s (basis_mul_basis_comm hd) ℓ hℓ hd.1

/-- The mutation sends `e k` to `F_(s k) (e v) * e k`. -/
theorem mutationEquiv_e (q : Rˣ) (v : Λ) (s : Λ →+ ℤ) (hd : DilogTwist.IsDirection t q ω v s)
    (ℓ : Λ →+ ℤ) (hℓ : 0 < ℓ v) (k : Λ) :
    mutationEquiv q v s hd ℓ hℓ (toFractionField t ω (e t ω k)) =
      dilogRatio q (toFractionField t ω (e t ω v)) (s k) * toFractionField t ω (e t ω k) := by
  have h := TwistedBasis.mutationEquiv_basis (basis t ω) (fun u w => ((t ^ ω u w : Rˣ) : R))
    basis_mul_basis basis_zero q v s (basis_mul_basis_comm hd) ℓ hℓ hd.1 k
  rw [basis_apply, basis_apply] at h
  exact h

end QuantumTorus

end Skein
