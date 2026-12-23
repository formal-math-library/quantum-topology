import Mathlib.Algebra.Ring.Int.Defs

/-- `(x, y, z)` is a solution of Fermat's equation `x^ℓ + y^ℓ = z^ℓ` in the *first case*: the
exponent `ℓ` does not divide `xyz` (in particular `xyz ≠ 0`, so the solution is nontrivial). The
source takes `ℓ` prime; the predicate is stated for every `ℓ : ℕ`.
See more: darmon-diamond-taylor-flt, Introduction, p. 4, prose (The work of Sophie Germain).
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
def IsFermatFirstCase (ℓ : ℕ) (x y z : ℤ) : Prop :=
  x ^ ℓ + y ^ ℓ = z ^ ℓ ∧ ¬ (ℓ : ℤ) ∣ x * y * z

/-- `(x, y, z)` is a solution of Fermat's equation `x^ℓ + y^ℓ = z^ℓ` in the *second case*: it is
nontrivial (`xyz ≠ 0`) and the exponent `ℓ` divides `xyz`. The trivial solutions, with a zero
entry, are in neither case. The source takes `ℓ` prime; the predicate is stated for every `ℓ : ℕ`.
See more: darmon-diamond-taylor-flt, Introduction, p. 4, prose (The work of Sophie Germain).
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
def IsFermatSecondCase (ℓ : ℕ) (x y z : ℤ) : Prop :=
  x ^ ℓ + y ^ ℓ = z ^ ℓ ∧ x * y * z ≠ 0 ∧ (ℓ : ℤ) ∣ x * y * z

/-- *The first case of Fermat's Last Theorem holds for the exponent `ℓ`*: the equation
`x^ℓ + y^ℓ = z^ℓ` has no integer solution with `ℓ ∤ xyz`. The source takes `ℓ` prime; the
proposition is stated for every `ℓ : ℕ`.
See more: darmon-diamond-taylor-flt, Introduction, p. 4, prose (The work of Sophie Germain).
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
def FermatLastTheoremFirstCaseFor (ℓ : ℕ) : Prop :=
  ∀ x y z : ℤ, ¬ IsFermatFirstCase ℓ x y z

/-- *The second case of Fermat's Last Theorem holds for the exponent `ℓ`*: the equation
`x^ℓ + y^ℓ = z^ℓ` has no integer solution with `xyz ≠ 0` and `ℓ ∣ xyz`. The source takes `ℓ`
prime; the proposition is stated for every `ℓ : ℕ`.
See more: darmon-diamond-taylor-flt, Introduction, p. 4, prose (The work of Sophie Germain).
Catalogue: nt-def-first-case-of-fermat-s-last-theorem. -/
def FermatLastTheoremSecondCaseFor (ℓ : ℕ) : Prop :=
  ∀ x y z : ℤ, ¬ IsFermatSecondCase ℓ x y z
