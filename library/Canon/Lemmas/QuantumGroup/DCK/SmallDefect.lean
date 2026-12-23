/-
Values of the torus part on a highest weight vector that are nearly those of a Steinberg vector.
-/
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# Characters of the torus part with small defect

Let `ζ` be a root of unity of order `l` and `χ` a function on the root lattice, the values of the
elements `K_μ` on a highest weight vector. A root `β` is integral for `χ` if the square of `χ(β)`
is an `l`-th root of unity (`IsIntegralRoot`). For `χ = ζ ^ (-ρ)` all roots are integral, and the
square of `χ(β)` is `ζ ^ (-2 (ρ, β))`. The function has a small defect (`HasSmallDefect`) if its
squares at the integral roots differ from these by the power `a (β, β)` with `|a| ≤ 1`.

* `CartanDatum.rhoForm`: the form with the half sum of the positive roots;
* `CartanDatum.negativeSum`: the sum of the negative ones among the numbers `(β, y)`.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

/-- The form with the half sum of the positive roots: its value at the simple root `α_i` is
`d_i`. -/
def CartanDatum.rhoForm {I : Type*} (C : CartanDatum I) : (I →₀ ℤ) →+ ℤ :=
  liftAddHom fun i => AddMonoidHom.mulRight (C.d i : ℤ)

/-- The value of `rhoForm` at a simple root. -/
@[simp]
theorem CartanDatum.rhoForm_single {I : Type*} (C : CartanDatum I) (i : I) (n : ℤ) :
    C.rhoForm (single i n) = n * C.d i := by
  simp [CartanDatum.rhoForm]

/-- The sum of the numbers `min (β, y) 0` over the roots `β` of a word. -/
def CartanDatum.negativeSum {I : Type*} (C : CartanDatum I) (u : List I) (y : I →₀ ℤ) : ℤ :=
  ∑ r : Fin u.length, min (C.latticeForm (C.wordRoot u r) y) 0

/-- A root at which the square of `χ` is an `l`-th root of unity. -/
def IsIntegralRoot {I k : Type*} [Fintype I] [DecidableEq I] [Field k] (C : CartanDatum I) (l : ℕ)
    (χ : (I →₀ ℤ) → k) (β : I →₀ ℤ) : Prop :=
  ⇑β ∈ C.roots ∧ χ β ^ (2 * l) = 1

/-- **The additive function `A` is a small defect of `χ`**: at the integral roots `β` of `χ` its
square is the power of `ζ` with the exponent `a (β, β) - 2 (ρ, β)`, where `a` is `0`, `1` or `-1`,
and not `1` if `β` is positive, and where `a (β, β)` is the value of `A` at `β`. -/
def IsSmallDefect {I k : Type*} [Fintype I] [DecidableEq I] [Field k] (C : CartanDatum I) (ζ : kˣ)
    (l : ℕ) (χ : (I →₀ ℤ) → k) (A : (I →₀ ℤ) →+ ℚ) : Prop :=
  ∀ β, IsIntegralRoot C l χ β → ∃ a : ℤ, |a| ≤ 1 ∧ (0 ≤ β → a ≤ 0) ∧
    A β = a * C.latticeForm β β ∧
    χ β ^ 2 = ((ζ ^ (a * C.latticeForm β β - 2 * C.rhoForm β) : kˣ) : k)

/-- **The function `χ` has a small defect.** -/
def HasSmallDefect {I k : Type*} [Fintype I] [DecidableEq I] [Field k] (C : CartanDatum I)
    (ζ : kˣ) (l : ℕ) (χ : (I →₀ ℤ) → k) : Prop :=
  ∃ A, IsSmallDefect C ζ l χ A

end QuantumGroup

end
