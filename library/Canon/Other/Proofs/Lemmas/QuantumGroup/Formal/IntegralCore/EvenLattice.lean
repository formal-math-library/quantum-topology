import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Lattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenMonomials

/-!
# The even monomials without Cartan exponent

The monomials without Cartan exponent are those of the PBW basis.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 5.5.

## Main results

* `Canon.FormalQuantumGroup.evenMonomial_cartan_zero`: the monomials without Cartan exponent.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

section Monomials

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]

omit [CharZero k] in
/-- The binomial of exponent `0` is `1`. -/
@[simp] theorem evenCartanSeries_zero {A : Type*} [Ring A] [Algebra k A] (c : k) (y : A) :
    evenCartanSeries c y 0 = 1 := by
  simp [evenCartanSeries, pochhammerQuotient, expSeries_zero_eq_one]

omit [DecidableEq I] [CharZero k] in
/-- The product of binomials of exponent `0` is `1`. -/
@[simp] theorem evenCartanMonomial_zero (a : I → I → ℤ) (d : I → kˣ) (M : Matrix I I k) :
    evenCartanMonomial a d M 0 = 1 := by
  simp [evenCartanMonomial, Finset.noncommProd_eq_pow_card _ _ _ (1 : FormalQuantumGroup a d)]

omit [CharZero k] in
/-- The monomials without Cartan exponent are the PBW monomials. -/
theorem evenMonomial_cartan_zero (D : CartanDatum I) (d : I → kˣ) (w : List I)
    (m n : Fin w.length → ℕ) : evenMonomial D d w (m, 0, n) = pbwMonomial D d w m 0 n := by
  simp [evenMonomial, pbwMonomial]

end Monomials

end Canon.FormalQuantumGroup

end
