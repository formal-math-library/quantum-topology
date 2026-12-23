import Mathlib.RingTheory.LocalRing.Defs
import Canon.ClassicalLanglands.LogDerivative
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Line bundles glued on two affine lines

Let `U`, `V` be affine opens with `Γ(U) = k[t]`, `Γ(V) = k[s]` that meet where `t` is invertible,
`s t = 1` there, as the charts of the projective line do. A line bundle with frames on `U` and `V`
that differ by `c tᵈ`, `d ≠ 0`, has non-zero first Chern class: with `∂/∂t = -s² ∂/∂s` the residue
of `d dt / t` at `t = 0` is `d`.
-/

noncomputable section

open DerivedGeometry LaurentPolynomial

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

section Laurent

variable {k : Type*} [Field k]

/-- On an operator that satisfies the Leibniz rule the logarithmic derivative is `v g / g`. -/
theorem logDerivative_of_leibniz {A : Type*} [CommRing A] [Algebra k A] [CharZero k] (g : Aˣ)
    (P : differentialOperators k A) (hP : ∀ a b, P.1 (a * b) = a * P.1 b + b * P.1 a) :
    logDerivative g P = ↑g⁻¹ * P.1 g := by
  let v : Derivation k A A := Derivation.mk' P.1 fun a b => (hP a b).trans (by simp)
  have h1 : P.1 1 = 0 := v.map_one_eq_zero
  rw [logDerivative_apply, Module.End.logOneAdd_eq_sum (n := 2)
    (conjugationDefect_pow_eq_zero (P := P.1) g
      (Derivation.isDifferentialOperatorLE_one v))]
  simp [Finset.sum_range_succ, conjugationDefect_apply, pow_succ, hP, h1, mul_add, ← mul_assoc]

end Laurent

end SatakePackage.ClassicalLanglands
