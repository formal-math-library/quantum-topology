/-
The Chebyshev polynomials `S_n` form a basis of the polynomial ring over a field.
-/
import Canon.Lemmas.Skein.Chebyshev
import Mathlib.Algebra.Polynomial.Sequence

/-!
# The Chebyshev basis of the polynomial ring

The Chebyshev polynomial `S_n` (Mathlib's `Polynomial.Chebyshev.S`) is monic of degree `n`, so
over a field the polynomials `S_0, S_1, …` form a basis of the polynomial ring.  A linear
functional can therefore be prescribed on them, and is determined by its values on them:

* `WRT.exists_linearMap_apply_S`: for every sequence `c` of scalars there is a linear functional
  `τ` with `τ S_i = c i` for all `i`;
* `WRT.linearMap_ext_S`: two linear functionals that agree on every `S_i` are equal.

In skein theory the functional with `τ S_i = μ_i ^ ε * S_i(-A² - A⁻²)`, where
`μ_i = (-1)^i A^(i(i+2))`, is the Kauffman bracket of the unknot with framing `ε`.
-/

open Polynomial

namespace WRT

variable (K : Type*) [Field K]

/-- The Chebyshev polynomials `S_0, S_1, …` as a sequence of polynomials of degrees
`0, 1, …`. -/
noncomputable def chebyshevSSequence : Polynomial.Sequence K where
  elems' i := Chebyshev.S K i
  degree_eq' i := by
    rw [degree_eq_natDegree (Chebyshev.monic_S_natCast K i).ne_zero,
      Chebyshev.natDegree_S_natCast K i]

/-- The leading coefficient of each Chebyshev polynomial `S_i` is a unit. -/
theorem isUnit_leadingCoeff_chebyshevSSequence (i : ℕ) :
    IsUnit (chebyshevSSequence K i).leadingCoeff := by
  have h : (chebyshevSSequence K i).leadingCoeff = 1 := Chebyshev.monic_S_natCast K i
  rw [h]
  exact isUnit_one

/-- The basis `S_0, S_1, …` of the polynomial ring over a field. -/
noncomputable def chebyshevSBasis : Module.Basis ℕ K K[X] :=
  (chebyshevSSequence K).basis (isUnit_leadingCoeff_chebyshevSSequence K)

/-- The vector of index `i` of `chebyshevSBasis` is the Chebyshev polynomial `S_i`. -/
theorem chebyshevSBasis_apply (i : ℕ) : chebyshevSBasis K i = Chebyshev.S K i :=
  (chebyshevSSequence K).basis_eq_self (isUnit_leadingCoeff_chebyshevSSequence K) i

variable {K}

/-- For every sequence `c` of scalars there is a linear functional `τ` on the polynomial ring
with `τ S_i = c i` for all `i`. -/
theorem exists_linearMap_apply_S (c : ℕ → K) :
    ∃ τ : K[X] →ₗ[K] K, ∀ i : ℕ, τ (Chebyshev.S K i) = c i :=
  ⟨(chebyshevSBasis K).constr K c, fun i => by
    rw [← chebyshevSBasis_apply K i, Module.Basis.constr_basis]⟩

/-- Two linear functionals on the polynomial ring that agree on every Chebyshev polynomial `S_i`
are equal. -/
theorem linearMap_ext_S {τ τ' : K[X] →ₗ[K] K}
    (h : ∀ i : ℕ, τ (Chebyshev.S K i) = τ' (Chebyshev.S K i)) : τ = τ' :=
  (chebyshevSBasis K).ext fun i => by
    rw [chebyshevSBasis_apply K i]
    exact h i

end WRT
