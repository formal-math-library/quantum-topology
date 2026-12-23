import Canon.LinearAlgebra.QuadraticForm.Isometry
import Canon.NumberTheory.ClassFieldTheory.HilbertSymbol
import Mathlib.LinearAlgebra.QuadraticForm.Signature

open Finset

/-- The *(quadratic) Hilbert symbol* `(a, b) ∈ {±1}` of `a, b ∈ K^×`. It is `1` if the form
`X² - aY² - bZ²` represents `0` (by a nonzero vector; equivalently `aY² + bZ²` represents `1`) and
`-1` otherwise. Milne states it for a local field `K`; here `K` is any field.
Original citation: Milne (2020), Class Field Theory, p. 252.
See more: Clark, Quadratic forms over discrete valuation fields, §4.1.
Catalogue: nt-def-hilbert-symbol-3. -/
noncomputable def quadraticHilbertSymbol {K : Type*} [Field K] (a b : Kˣ) : ℤˣ :=
  open scoped Classical in
  if (QuadraticMap.weightedSumSquares K ![(1 : K), -(a : K), -(b : K)]).Represents 0 then 1
  else -1

namespace QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The Hasse invariant `S = ∏_{1 ≤ i ≤ j ≤ n} (aᵢ, aⱼ) = ∏ᵢ (aᵢ, dᵢ)`, with `dᵢ = a₁⋯aᵢ`, of the
diagonal form `a₁X₁² + ⋯ + aₙXₙ²` with `aᵢ ∈ K^×`. The diagonal terms `(aᵢ, aᵢ)` are included.
The empty form (`n = 0`) has `S = 1`.
Original citation: Milne (2020), Class Field Theory, p. 253.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847.
Catalogue: nt-def-hasse-invariant. -/
noncomputable def hasseInvariantOfWeights {n : ℕ} (a : Fin n → Kˣ) : ℤˣ :=
  ∏ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2), quadraticHilbertSymbol (a p.1) (a p.2)

/-- Serre's invariant `ε = ∏_{1 ≤ i < j ≤ n} (aᵢ, aⱼ) = ∏ᵢ (aᵢ, dᵢ₋₁)`, with `d₀ = 1`, of the
diagonal form `a₁X₁² + ⋯ + aₙXₙ²` with `aᵢ ∈ K^×`. Unlike Milne's `S`, the diagonal terms are
excluded, so `S = ε · ∏ᵢ (aᵢ, aᵢ)`. Forms with `n ≤ 1` have `ε = 1`.
Original citation: Milne (2020), Class Field Theory, Remark 6.6.
See more: Clark, Quadratic forms over discrete valuation fields, §4.2; Cassou-Noguès, Chinburg, Morin,
Taylor, On the trace form of Galois algebras, arXiv:1707.05049.
Catalogue: nt-def-serre-s-invariant-q-and-its-relation-to-the-hasse-invariant. -/
noncomputable def serreInvariantOfWeights {n : ℕ} (a : Fin n → Kˣ) : ℤˣ :=
  ∏ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), quadraticHilbertSymbol (a p.1) (a p.2)

open scoped Classical in
/-- The discriminant `d(q) = a₁⋯aₙ ∈ K^×/K^×²` of a quadratic form `q ∼ a₁X₁² + ⋯ + aₙXₙ²` with
`aᵢ ∈ K^×`. It is computed on a diagonalization chosen by `Classical.choice`. This is the
unsigned discriminant, with no factor `(-1)^{n(n-1)/2}`. The form on the zero space has `d = 1`.
A form with no diagonalization by units (outside the usual definition) gets `1`.
Original citation: Milne (2020), Class Field Theory, p. 253.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847.
Catalogue: nt-def-hasse-invariant. -/
noncomputable def discrClass (Q : QuadraticForm K V) :
    Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range :=
  if h : ∃ n, ∃ a : Fin n → Kˣ, Q.Equivalent (weightedSumSquares K a) then
    QuotientGroup.mk (∏ i, h.choose_spec.choose i)
  else 1

open scoped Classical in
/-- The Hasse invariant `S(q) = ∏_{i ≤ j} (aᵢ, aⱼ) ∈ {±1}` of a quadratic form
`q ∼ a₁X₁² + ⋯ + aₙXₙ²` with `aᵢ ∈ K^×`. It is computed on the diagonalization chosen for
`discrClass`; see Milne's Proposition 6.7. Over `ℝ` and `ℂ` (Milne) it is the same
formula with the Hilbert symbol of `ℝ` or `ℂ`, so `S(q) = 1` over `ℂ`. A form with no
diagonalization by units (outside the usual definition) gets `1`.
Original citation: Milne (2020), Class Field Theory, p. 253.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847.
Original citation: Milne (2020), Class Field Theory, p. 256.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847.
Catalogue: nt-def-hasse-invariant, nt-def-hasse-invariant-2. -/
noncomputable def hasseInvariant (Q : QuadraticForm K V) : ℤˣ :=
  if h : ∃ n, ∃ a : Fin n → Kˣ, Q.Equivalent (weightedSumSquares K a) then
    hasseInvariantOfWeights h.choose_spec.choose
  else 1

open scoped Classical in
/-- Serre's invariant `ε(q) = ∏_{i < j} (aᵢ, aⱼ) ∈ {±1}` of a quadratic form
`q ∼ a₁X₁² + ⋯ + aₙXₙ²` with `aᵢ ∈ K^×`. It is computed on the diagonalization chosen for
`discrClass`. It is related to the Hasse invariant by `S(q) = ε(q) · (-1, d(q))`. A form with no
diagonalization by units (outside the usual definition) gets `1`.
Original citation: Milne (2020), Class Field Theory, Remark 6.6.
See more: Clark, Quadratic forms over discrete valuation fields, §4.2; Cassou-Noguès, Chinburg, Morin,
Taylor, On the trace form of Galois algebras, arXiv:1707.05049.
Catalogue: nt-def-serre-s-invariant-q-and-its-relation-to-the-hasse-invariant. -/
noncomputable def serreInvariant (Q : QuadraticForm K V) : ℤˣ :=
  if h : ∃ n, ∃ a : Fin n → Kˣ, Q.Equivalent (weightedSumSquares K a) then
    serreInvariantOfWeights h.choose_spec.choose
  else 1

variable (K) in
/-- A system `(n, d, s)` with `n ∈ ℕ`, `d ∈ K^×/K^×²` and `s ∈ {±1}` is *realizable* if some
quadratic form `q` has `n(q) = n`, `d(q) = d` and `S(q) = s`. The form is taken on `Kⁿ`, where
`n(q) = n` says that `q` is nondegenerate.
Original citation: Milne (2020), Class Field Theory, p. 256.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847.
Catalogue: nt-def-realizable-system-of-invariants-of-a-quadratic-form. -/
def IsRealizable (n : ℕ) (d : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) (s : ℤˣ) : Prop :=
  ∃ q : QuadraticForm K (Fin n → K), q.rank = n ∧ q.discrClass = d ∧ q.hasseInvariant = s

/-- Over `ℝ`, a system `(n, d, s, t)` with `t ∈ ℕ` is *realizable* if some quadratic form `q` has
`n(q) = n`, `d(q) = d`, `S(q) = s` and index of negativity `t` (Mathlib's `sigNeg`, the largest
dimension of a subspace on which `q` is negative definite). The form is taken on `ℝⁿ`.
Original citation: Milne (2020), Class Field Theory, p. 256.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847.
Catalogue: nt-def-realizable-system-of-invariants-of-a-quadratic-form. -/
def IsRealizableReal (n : ℕ) (d : ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range) (s : ℤˣ)
    (t : ℕ) : Prop :=
  ∃ q : QuadraticForm ℝ (Fin n → ℝ),
    q.rank = n ∧ q.discrClass = d ∧ q.hasseInvariant = s ∧ sigNeg q = t

end QuadraticMap
