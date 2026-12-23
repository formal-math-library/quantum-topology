import Canon.NumberTheory.ModularForms.Cusps
import Mathlib.Analysis.Complex.Periodic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

open Matrix Filter
open scoped MatrixGroups UpperHalfPlane CongruenceSubgroup

noncomputable section

namespace ModularCurve

/-- The open modular curve `Y(N) = Γ(N) \ ℍ`: the set of orbits of the principal congruence
subgroup `Γ(N)` acting on `ℍ`, with the quotient topology. The usual `N` is positive; for
`N = 0`, `Γ(0)` is trivial and `Y(0)` is a copy of `ℍ`. The complex structure is recorded by
`ModularCurve.Y.IsHolomorphicOn`.

Original citation: Milne, Modular Functions and Modular Forms, p. 6.
See more: Darmon, Diamond, Taylor, Fermat's Last Theorem, §1.2.
Catalogue: nt-con-modular-curve-y-n. -/
abbrev Y (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient Γ(N) ℍ

/-- The quotient map `p : ℍ → Y(N)`, `z ↦ Γ(N) z`.

Original citation: Milne, Modular Functions and Modular Forms, p. 6.
See more: Darmon, Diamond, Taylor, Fermat's Last Theorem, §1.2.
Catalogue: nt-con-modular-curve-y-n. -/
abbrev Y.mk (N : ℕ) : ℍ → Y N :=
  Quotient.mk _

/-- A function `f` on `Y(N)` is holomorphic on `U ⊆ Y(N)` if `f ∘ p` is holomorphic on
`p⁻¹(U) ⊆ ℍ ⊆ ℂ`, `p : ℍ → Y(N)` the quotient map. This is the usual description of the
complex structure of `Y(N)`: the unique one whose holomorphic functions on an open `U` are those
`f` with `f ∘ p` holomorphic on `p⁻¹(U)`. Usually `U` is open; the definition is stated for
any `U`.

Original citation: Milne, Modular Functions and Modular Forms, p. 6.
See more: Darmon, Diamond, Taylor, Fermat's Last Theorem, §1.2.
Catalogue: nt-con-modular-curve-y-n. -/
def Y.IsHolomorphicOn {N : ℕ} (f : Y N → ℂ) (U : Set (Y N)) : Prop :=
  DifferentiableOn ℂ (f ∘ Y.mk N ∘ UpperHalfPlane.ofComplex)
    ((↑) '' (Y.mk N ⁻¹' U : Set ℍ))

/-- The compact modular curve `X(N) = Γ(N) \ ℍ*`: the quotient of the extended upper half-plane
`ℍ* = ℍ ∪ ℙ¹(ℚ)` (with the Satake topology) by `Γ(N)` acting by linear fractional
transformations, with the quotient topology. It is `Y(N)` together with the finitely many cusps
`Γ(N) \ ℙ¹(ℚ)`; `X(1)` has a single cusp. The usual `N` is positive; for `N = 0` this is
`ℍ*` itself, which is not compact. Its complex structure is not constructed here.

Original citation: Milne, Modular Functions and Modular Forms, p. 6.
See more: Darmon, Diamond, Taylor, Fermat's Last Theorem, §1.2.
Catalogue: nt-con-modular-curve-x-n. -/
abbrev X (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient Γ(N) ExtendedUpperHalfPlane

/-- The quotient map `ℍ* → X(N)`.

Original citation: Milne, Modular Functions and Modular Forms, p. 6.
See more: Darmon, Diamond, Taylor, Fermat's Last Theorem, §1.2.
Catalogue: nt-con-modular-curve-x-n. -/
abbrev X.mk (N : ℕ) : ExtendedUpperHalfPlane → X N :=
  Quotient.mk _

end ModularCurve

namespace UpperHalfPlane

/-- A modular function of level `N ≥ 1`: a function `f : ℍ → ℂ` which is meromorphic on `ℍ`,
invariant under `Γ(N)` (`f (γ • z) = f z` for all `γ ∈ Γ(N)`), and meromorphic at every cusp:
for every `g ∈ SL(2, ℤ)` (so at the cusp `g ∞`), writing `f (g z) = F(q_N)` with
`q_N = e^{2πiz/N}` (which is possible because `f ∘ g` is invariant under
`g⁻¹ Γ(N) g = Γ(N) ∋ (1 N; 0 1)`), the function `F` is meromorphic at `q_N = 0`, i.e. has a
Laurent expansion in `q_N` with finitely many negative powers near `0`.
`F(q) = f (g • z)` for `z = (N / 2πi) log q` (`Function.Periodic.invQParam`). As for Mathlib's
`MeromorphicAt`, the value of `f` at a pole is irrelevant to meromorphy, but invariance is asked
at every point. For `N = 1`, `q_1 = q = e^{2πiz}` is the source's parameter.

Original citation: Milne, Modular Functions and Modular Forms, p. 7.
See more: Sutherland, 18.783 Elliptic Curves (Fall 2023), Lecture 19, Definitions 19.1, 19.2;
Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 6, Definition 6.5; Scholl, Modular forms,
Part III lecture notes (2016).
Catalogue: nt-def-modular-function. -/
structure IsModularFunction (N : ℕ) [NeZero N] (f : ℍ → ℂ) : Prop where
  /-- `f` is meromorphic on the upper half-plane. -/
  meromorphicOn : MeromorphicOn (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  /-- `f` is invariant under `Γ(N)`. -/
  smul_eq : ∀ γ ∈ Γ(N), ∀ z : ℍ, f (γ • z) = f z
  /-- At every cusp `g ∞`, `f ∘ g` is meromorphic in `q_N = e^{2πiz/N}` at `q_N = 0`. -/
  meromorphicAt_cusp : ∀ g : SL(2, ℤ),
    MeromorphicAt (fun q : ℂ => f (g • ofComplex (Function.Periodic.invQParam N q))) 0

end UpperHalfPlane
