import Canon.NumberTheory.LocalField.DivisionAlgebra
import Mathlib.Algebra.BrauerGroup.Defs
import Mathlib.RingTheory.SimpleRing.Basic

noncomputable section

open Module WithZero

universe u

namespace BrauerGroup

variable {K : Type u} [Field K]

open scoped Classical in
/-- The *local invariant map* `inv_K : Br(K) → ℚ/ℤ` of a field `K` with a normalised discrete
valuation `v` (Milne: `K` a nonarchimedean local field). It sends the class `x` to the invariant
`inv_K(D) = ord(α) mod ℤ` of a central division algebra `D` of class `x`. Here
`α ∈ Dˣ` induces by conjugation the Frobenius of a maximal subfield `L ⊆ D` unramified over `K`,
and `ord` is the extension of the normalised valuation of `K` to `D` (`Valuation.hasseInvariant`).
`D` is a `CSA` representative with `∀ a, IsUnit a ∨ a = 0`, of least `K`-dimension among such,
made a division ring by `DivisionRing.ofIsUnitOrEqZero`. The trivial class `[K]` is sent to `0`; for a non-surjective `v` every
value is `0`; the `else` value `0` (no division representative) is never reached.
Original citation: Milne (2020), Class Field Theory, §4.
See more: Sharifi, Algebraic Number Theory, §9.1, Definition 9.1.2; Wikipedia, Hasse invariant of an
algebra.
Catalogue: nt-con-local-invariant-map. -/
def localInvariant (v : Valuation K ℤᵐ⁰) (x : BrauerGroup.{u, u} K) :
    ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  if h : ∃ n : ℕ, ∃ D : CSA.{u, u} K,
      (∀ a : D, IsUnit a ∨ a = 0) ∧ Quotient.mk _ D = x ∧ finrank K D = n then
    letI := DivisionRing.ofIsUnitOrEqZero (Nat.find_spec h).choose_spec.1
    v.hasseInvariant (Nat.find_spec h).choose
  else 0

end BrauerGroup
