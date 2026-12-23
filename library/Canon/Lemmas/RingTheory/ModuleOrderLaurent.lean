/-
Existence of orders of modules over the integral Laurent polynomials.
-/
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# Orders of modules over `ℤ[T;T⁻¹]`

The ring `ℤ[T;T⁻¹]` is a unique factorisation domain, so greatest common divisors exist in it and
every module over it has an order in the sense of `Module.IsOrderB`.
-/

open scoped LaurentPolynomial

namespace Module

/-- Every module over the ring of integral Laurent polynomials has an order. -/
theorem exists_isOrder_laurent_int (M : Type*) [AddCommGroup M] [Module ℤ[T;T⁻¹] M] :
    ∃ d : ℤ[T;T⁻¹], IsOrderB ℤ[T;T⁻¹] M d := by
  obtain ⟨g⟩ := LaurentPolynomial.nonempty_gcdMonoid_int
  exact exists_isOrder

end Module
