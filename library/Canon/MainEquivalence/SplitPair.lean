import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical

/-!
# Split pairs

Let `α` be the simple roots of a reductive group with a torus whose characters are `M`. A bundle
under the torus on a curve, with a rational frame, is a divisor with values in the coweights. A
covector of the stack of bundles at the induced bundle that only sees the simple roots is a family
of rational differentials; their zeros as sections of the line bundles are effective divisors.

## Main definitions

* `CurveField.SplitPair`: the divisor and the differentials.
* `CurveField.SplitPair.zeros`: the zeros of the differentials as sections.
* `CurveField.SplitPair.IsEquivalent`: another rational frame of the same bundle.
* `CurveField.SplitPair.degree`: the degree of the bundle for a character.
-/

noncomputable section

open AlgebraicSet KaehlerDifferential

namespace CurveField

variable (k K : Type*) [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [CharZero k]
  [IsCurveField k K] {M ι : Type*} [AddCommGroup M] (α : ι → M)

/-- A bundle under a torus with a rational frame and, for each simple root `α i`, a nonzero rational
differential that is a regular section of its line bundle. -/
structure SplitPair where
  /-- The divisor of the frame, with values in the coweights. -/
  divisor : Place k K →₀ (M →+ ℤ)
  /-- The differentials. -/
  form : ι → Ω[K⁄k]
  form_ne_zero : ∀ i, form i ≠ 0
  nonneg : ∀ i y, 0 ≤ formDivisor (form i) y + divisor y (α i)

namespace SplitPair

variable {k K α}

/-- The zeros of a split pair at a place. -/
def zeros (p : SplitPair k K α) (i : ι) (y : Place k K) : ℤ :=
  formDivisor (p.form i) y + p.divisor y (α i)

/-- Two split pairs are equivalent if they belong to two rational frames of one bundle. -/
def IsEquivalent (p q : SplitPair k K α) : Prop :=
  ∃ g : Multiplicative M →* Kˣ,
    (∀ y m, q.divisor y m = p.divisor y m + ord y (g (.ofAdd m) : K)) ∧
      ∀ i, p.form i = (g (.ofAdd (α i)) : K) • q.form i

/-- The degree of the bundle of a split pair for a character, with the sign of the divisor. -/
def degree (p : SplitPair k K α) (ρ : M) : ℤ :=
  p.divisor.sum fun _ l => l ρ

end SplitPair

end CurveField

end
