import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.CMField

/-- A commutative ring `R` has *property UF_ℓ* if whenever `a * b = z ^ ℓ` with `a` and `b`
coprime, each of `a` and `b` is an `ℓ`-th power up to a unit of `R`. Coprimality is
`IsCoprime a b` (the ideal `(a, b)` is the unit ideal). ⸢Up to units⸣ is `Associated (c ^ ℓ) a`.
Property UF (unique factorisation) implies property UF_ℓ for every `ℓ`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Introduction, p. 5, prose (The work of
Kummer).
Catalogue: nt-def-property-uf. -/
def PropertyUF (R : Type*) [CommRing R] (ℓ : ℕ) : Prop :=
  ∀ a b z : R, IsCoprime a b → a * b = z ^ ℓ →
    (∃ c : R, Associated (c ^ ℓ) a) ∧ ∃ c : R, Associated (c ^ ℓ) b

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The *plus part* `h⁺` of the class number of a number field `K`: the class number of the
maximal real subfield `K⁺ = NumberField.maximalRealSubfield K`. For `K = ℚ(ζ_ℓ)` this is
`h_ℓ⁺`, the class number of `ℚ(ζ_ℓ)⁺ = ℚ(ζ_ℓ + ζ_ℓ⁻¹)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Introduction, pp. 5-6, prose (The work
of Kummer).
Catalogue: nt-def-relative-class-number. -/
noncomputable def classNumberPlus : ℕ :=
  classNumber (maximalRealSubfield K)

/-- The *relative class number* (the *minus part*) `h⁻ = h / h⁺` of a CM field `K`, where `h`
is the class number of `K` and `h⁺` that of its maximal real subfield. The division is exact
because `h⁺ ∣ h` for CM fields, so `h = h⁺ · h⁻`. For `K = ℚ(ζ_ℓ)`, `ℓ` an odd prime, this is
`h_ℓ⁻`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Introduction, pp. 5-6, prose (The work
of Kummer).
Catalogue: nt-def-relative-class-number. -/
noncomputable def relativeClassNumber [IsCMField K] : ℕ :=
  classNumber K / classNumberPlus K

/-- Unfolding `h⁺`: it is the class number of the maximal real subfield of `K`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Introduction, pp. 5-6, prose (The work
of Kummer).
Catalogue: nt-def-relative-class-number. -/
@[simp]
theorem classNumberPlus_eq : classNumberPlus K = classNumber (maximalRealSubfield K) := rfl

/-- Unfolding `h⁻`: it is `h / h⁺`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Introduction, pp. 5-6, prose (The work
of Kummer).
Catalogue: nt-def-relative-class-number. -/
@[simp]
theorem relativeClassNumber_eq [IsCMField K] :
    relativeClassNumber K = classNumber K / classNumberPlus K := rfl

end NumberField
