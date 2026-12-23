import Canon.Lemmas.QHolonomic.CoefficientOperators
import Canon.Published3.QHolonomic.WeylFiltration

/-!
# Monomials of the `q`-Weyl algebra

The monomial `Q ^ a E ^ b` with a given pair `(a, b)` of exponent vectors,
`QHolonomic.QWeylAlgebra.monomial`, is the official monomial `Published3.QWeyl.monomial`: both
multiply the powers of the `Q i` and then the powers of the `E i`, and the order of the indices does
not matter.

## Main result

* `Published3.Links.qWeylMonomial_eq`: the two monomials agree.
-/

namespace Published3.Links

/-- A product over a finite set of commuting elements, taken along a list of the members. -/
private theorem noncommProd_eq_prod_toList {ι A : Type*} [Monoid A] (s : Finset ι) (f : ι → A) (h) :
    s.noncommProd f h = (s.toList.map f).prod := by
  classical
  have hs : s = s.toList.toFinset := s.toList_toFinset.symm
  rw [← Finset.noncommProd_toFinset s.toList f (by rwa [← hs]) s.nodup_toList]
  exact Finset.noncommProd_congr hs (fun _ _ => rfl) _

/-- **Monomials of the `q`-Weyl algebra agree**: `QHolonomic.QWeylAlgebra.monomial` with the pair of
exponent vectors `p` is the official monomial `Published3.QWeyl.monomial`. -/
theorem qWeylMonomial_eq {R ι : Type*} [CommRing R] [Fintype ι] (q : R) (p : (ι → ℕ) × (ι → ℕ)) :
    QHolonomic.QWeylAlgebra.monomial q p = QWeyl.monomial q p.1 p.2 :=
  congrArg₂ (· * ·) (noncommProd_eq_prod_toList _ _ _).symm (noncommProd_eq_prod_toList _ _ _).symm

end Published3.Links
