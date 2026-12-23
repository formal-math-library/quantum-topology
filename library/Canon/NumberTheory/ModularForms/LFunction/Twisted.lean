import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Basic

open Complex
open UpperHalfPlane hiding I
open scoped Real

namespace LSeries

/-- The exponential series `f(x) = Σ_{n ≥ 1} aₙ e^{-nx}` attached to a sequence `a₁, a₂, …`
(the value `a 0` is ignored), as a function of a real variable `x`. It is the function the
source pairs with the Dirichlet series `φ(s) = Σ_{n ≥ 1} aₙ n^{-s}` under the Mellin transform:
for `aₙ = O(nᴹ)` it converges for `x > 0`, and Mathlib's `mellin (expSeries a) s` is
`Γ(s) φ(s)` for `re s > max(0, M + 1)`; conversely `expSeries a` is recovered from `Γ(s) φ(s)` by
`mellinInv c` for `c > max(0, M + 1)`. Where the series does not converge its value is `0`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 102.
See more: Ressler, A Hecke correspondence theorem for automorphic integrals, arXiv:0808.1270; Conrey
and Farmer, An extension of Hecke's converse theorem, arXiv:math/9502209.
Catalogue: nt-def-mellin-transform-2. -/
noncomputable def expSeries (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else a n * (Real.exp (-n * x) : ℂ)

/-- The Fourier series `f(z) = Σ_{n ≥ 1} aₙ e^{2πinz}` (`q = e^{2πiz}`) attached to a sequence
`a₁, a₂, …` (the value `a 0` is ignored), as a function on the upper half-plane. For
`aₙ = O(nᴹ)` it converges on `ℍ`; on the imaginary axis `f(iy) = expSeries a (2πy)`, so that `f`
and `L(s) = LSeries a s` are Mellin transforms of each other in the usual sense. Where the
series does not converge its value is `0`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §9.
See more: Steiner, Near counterexamples to Weil's converse theorem, arXiv:1606.06923, §1; Darmon,
Diamond and Taylor, Fermat's Last Theorem; Ribet and Stein, Modular Forms, Hecke Operators, and
Modular Abelian Varieties (2003), Definition 12.1.1.
Catalogue: nt-con-completed-l-function. -/
noncomputable def qSeries (a : ℕ → ℂ) (z : ℍ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else a n * cexp (2 * π * I * n * z)

/-- The completed L-function `Λ(s) = (2π)^{-s} Γ(s) L(s)` of a sequence `a₁, a₂, …`, where
`L(s) = Σ_{n ≥ 1} aₙ n^{-s}` is Mathlib's `LSeries a s`. It is a standard normalisation, with
no power of the level: `Λ(s) = Γ_ℂ(s) L(s) / 2` for Mathlib's `Gammaℂ s = 2 (2π)^{-s} Γ(s)`. For
`aₙ = O(nᴹ)`, `Λ` is the Mellin transform of `y ↦ f(iy)` for `f = qSeries a`, for
`re s > max(0, M + 1)`; outside the half-plane of convergence `L` takes Mathlib's junk value.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §9.
See more: Steiner, Near counterexamples to Weil's converse theorem, arXiv:1606.06923, §1; Darmon,
Diamond and Taylor, Fermat's Last Theorem; Ribet and Stein, Modular Forms, Hecke Operators, and
Modular Abelian Varieties (2003), Definition 12.1.1.
Catalogue: nt-con-completed-l-function. -/
noncomputable def completed (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  (2 * π) ^ (-s) * Gamma s * LSeries a s

/-- The completed twisted L-function `Λ_χ(s) = (m/2π)^s Γ(s) L_χ(s)` of a sequence `a₁, a₂, …` and
a Dirichlet character `χ` mod `m` (`m > 0`), where `L_χ(s) = Σ_{n ≥ 1} aₙ χ(n) n^{-s}` is
`LSeries (fun n ↦ a n * χ n) s`; `χ(n) = 0` for `gcd(n, m) > 1`, since `χ` is a `MulChar` on
`ZMod m`. Equivalently `Λ_χ(s) = m^s Λ(s)` for the completed L-function `Λ` of the twisted
sequence `n ↦ aₙ χ(n)`. One usually takes `χ` primitive; the construction is made for every `χ`,
and primitivity is a hypothesis of the functional equation that uses it. The exponent of
`m/2π` is `+s`, the one that makes the functional equation carry `N^{k-s}`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §9.
See more: Farmer, A converse theorem for degree 2 elements of the Selberg class, arXiv:2110.00311, §1.
Catalogue: nt-con-twisted-l-function. -/
noncomputable def completedTwist {m : ℕ} [NeZero m] (a : ℕ → ℂ) (χ : DirichletCharacter ℂ m)
    (s : ℂ) : ℂ :=
  ((m : ℂ) / (2 * π)) ^ s * Gamma s * LSeries (fun n ↦ a n * χ n) s

end LSeries
