import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Rationality.Basic
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# Gaussian binomial coefficients

The proof of the Melvin–Morton expansion has Gaussian binomial coefficients of its own,
`Canon.MelvinMorton.gaussian Q n k`, at any element `Q` of a commutative ring.  The official
`qBinomial` takes a unit `Q`, and an integer in place of `n`.

## Main results

* `Published3.Links.gaussian_eq_qBinomial`: the two agree at every unit.
* `Published3.Links.gaussian_eq_eval`: at any element the value is that of one polynomial, which is
  the official Gaussian binomial coefficient at the variable.
-/

namespace Published3.Links

open Canon.MelvinMorton Polynomial

variable {R : Type*} [CommRing R]

/-- **Gaussian binomial coefficients agree** at every unit `q` and for all natural numbers `n` and
`k`. -/
theorem gaussian_eq_qBinomial (q : Rˣ) : ∀ n k : ℕ, gaussian (q : R) n k = qBinomial q n k
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    have h₁ := gaussian_eq_qBinomial q n k
    have h₂ := gaussian_eq_qBinomial q n (k + 1)
    rw [gaussian, h₁, h₂, ← Units.val_pow_eq_pow_val]
    rfl

/-- At any element `Q` of a commutative ring, a unit or not, the coefficient is the value at `Q` of
a polynomial with integral coefficients.  As a Laurent polynomial in `T` this polynomial is the
official Gaussian binomial coefficient at the unit `T`. -/
theorem gaussian_eq_eval (n k : ℕ) : ∃ p : ℤ[X],
    toLaurent p = qBinomial (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit n k ∧
      ∀ Q : R, gaussian Q n k = aeval Q p := by
  refine ⟨gaussian X n k, ?_, fun Q => ?_⟩
  · rw [← gaussian_eq_qBinomial, map_gaussian, toLaurent_X, IsUnit.unit_spec]
  · exact ((map_gaussian (aeval Q : ℤ[X] →ₐ[ℤ] R).toRingHom X n k).trans
      (congrArg (gaussian · n k) (aeval_X Q))).symm

end Published3.Links
