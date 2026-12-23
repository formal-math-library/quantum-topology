import Canon.Lemmas.QuantumAffine.Action
import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# Two definitions of the eigenvalues of a monomial

For a monomial in the variables `Y_{i,a}^{±1}`, `QuantumAffine.monomialEigen` gives the eigenvalues
of all Cartan modes in one family, over any field and for any symmetrisers;
`QuantumGroup.QuantumAffine.lWeightEigenvalue` gives the eigenvalue of the mode `φ^s_{i,sn}` for a
Cartan datum over the complex numbers.

## Main result

* `monomialEigen_eq`: over the complex numbers the two families are the same.
-/

namespace Published3.Links.QuantumAffine

variable {I : Type*} (C : QuantumGroup.CartanDatum I) (q : ℂˣ)

/-- The eigenvalue of `φ⁺_{i,n}` attached to a monomial is the same in both definitions. -/
theorem monomialEigen_inl (m : I × ℂˣ →₀ ℤ) (i : I) (n : ℕ) :
    _root_.QuantumAffine.monomialEigen C.d q m (.inl (i, n)) =
      QuantumGroup.QuantumAffine.lWeightEigenvalue C q m 1 i n := by
  rw [QuantumGroup.QuantumAffine.lWeightEigenvalue, if_pos rfl]
  rfl

/-- The eigenvalue of `φ⁻_{i,-n}` attached to a monomial is the same in both definitions. -/
theorem monomialEigen_inr (m : I × ℂˣ →₀ ℤ) (i : I) (n : ℕ) :
    _root_.QuantumAffine.monomialEigen C.d q m (.inr (i, n)) =
      QuantumGroup.QuantumAffine.lWeightEigenvalue C q m (-1) i n := by
  rw [QuantumGroup.QuantumAffine.lWeightEigenvalue, if_neg (by decide)]
  rfl

/-- **The eigenvalues of a monomial agree**: over the complex numbers,
`QuantumAffine.monomialEigen` is the family of all `lWeightEigenvalue`, those of the sign `1` first
and those of the sign `-1` second. -/
theorem monomialEigen_eq (m : I × ℂˣ →₀ ℤ) :
    _root_.QuantumAffine.monomialEigen C.d q m =
      Sum.elim (fun x => QuantumGroup.QuantumAffine.lWeightEigenvalue C q m 1 x.1 x.2)
        (fun x => QuantumGroup.QuantumAffine.lWeightEigenvalue C q m (-1) x.1 x.2) := by
  funext x
  rcases x with ⟨i, n⟩ | ⟨i, n⟩
  · exact monomialEigen_inl C q m i n
  · exact monomialEigen_inr C q m i n

end Published3.Links.QuantumAffine
