import Canon.NumberTheory.PAdicHodge.Sen.CyclotomicTower
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification

open NumberField

namespace IntermediateField

variable (p : ℕ) (Ω : Type*) [Field Ω] [CharZero Ω]

/-- The field `ℚ_∞ = ℚ(μ_{p^∞})`: the subfield of `Ω` generated over `ℚ` by every root of unity
of `p`-power order, that is, every `x` with `x ^ p ^ n = 1` for some `n`. It is the union of the
layers `ℚ(μ_{p^n})`. This reuses `IntermediateField.pPowCyclotomic p ℚ Ω` (the `p`-power
cyclotomic extension) and declares nothing new. Defined for every `p : ℕ` (no primality
hypothesis); the junk values are `⊤` at `p = 0` and `⊥` at `p = 1`.

Original citation: Washington, Introduction to Cyclotomic Fields.
See more: Rodrigues Jacinto, Williams, An introduction to p-adic L-functions, arXiv:2309.15692, §9
(F_∞); §13.2 (M_n, M_∞) (after Mazur and Wiles, 1984); Sharifi, Group and Galois Cohomology;
Sharifi, Abstract Algebra, Definition 6.6.2.
Catalogue: nt-def-maximal-abelian-pro-p-extension. -/
@[nolint unusedArguments]
abbrev adjoinPPowRootsOfUnity [IsAlgClosed Ω] : IntermediateField ℚ Ω :=
  pPowCyclotomic p ℚ Ω

variable {Ω} in
/-- A subfield `E` of `Ω` is *unramified outside `p`* when every number field `F ⊆ E` has
ramification index `1` over `ℤ` at every prime ideal `P` of `𝓞 F` above every rational prime
`ℓ ≠ p`. Number fields have finite residue fields, so `e = 1` is unramifiedness. When `E`
contains `ℚ_∞ = ℚ(μ_{p^∞})`, this says exactly that `E/ℚ_∞` is unramified at every prime not
above `p`, because `ℚ_∞/ℚ` is unramified outside `p`. Defined for every `p : ℕ` (no primality
hypothesis); the usual meaning is the one at prime `p`.

Original citation: Washington, Introduction to Cyclotomic Fields.
See more: McCallum, Greenberg's conjecture and units in multiple Z_p-extensions, arXiv:math/0007209;
Rodrigues Jacinto, Williams, An introduction to p-adic L-functions, arXiv:2309.15692, §13.2 (after
Mazur and Wiles, 1984).
Catalogue: nt-def-maximal-abelian-pro-p-extension. -/
def IsUnramifiedOutside (E : IntermediateField ℚ Ω) : Prop :=
  ∀ F : IntermediateField ℚ Ω, F ≤ E → FiniteDimensional ℚ F →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      ∀ P : Ideal (𝓞 F), P.IsPrime → P.LiesOver (Ideal.span {(ℓ : ℤ)}) →
        P.ramificationIdx ℤ = 1

variable [IsAlgClosed Ω]

/-- A finite layer of `M_∞`. `L ⊆ Ω` is a finite Galois extension of `ℚ_∞ = ℚ(μ_{p^∞})` with
commutative Galois group, of degree a power of `p`, and unramified at every prime not above
`p`. Defined for every `p : ℕ` (no primality hypothesis), over the junk base field
`adjoinPPowRootsOfUnity p Ω` (`Ω` at `p = 0`, `ℚ` at `p = 1`) when `p` is not prime.

Original citation: Washington, Introduction to Cyclotomic Fields.
See more: Rodrigues Jacinto, Williams, An introduction to p-adic L-functions, arXiv:2309.15692, §9
(F_∞); §13.2 (M_n, M_∞) (after Mazur and Wiles, 1984); Sharifi, Group and Galois Cohomology;
Sharifi, Abstract Algebra, Definition 6.6.2.
Catalogue: nt-def-maximal-abelian-pro-p-extension. -/
def IsAbelianPUnramifiedOutside (L : IntermediateField (adjoinPPowRootsOfUnity p Ω) Ω) : Prop :=
  FiniteDimensional (adjoinPPowRootsOfUnity p Ω) L ∧
    IsAbelianGalois (adjoinPPowRootsOfUnity p Ω) L ∧
    (∃ k : ℕ, Module.finrank (adjoinPPowRootsOfUnity p Ω) L = p ^ k) ∧
    IsUnramifiedOutside p (L.restrictScalars ℚ)

/-- The maximal abelian pro-`p` extension `M_∞` of `ℚ_∞` unramified outside `p`: the
compositum in `Ω` of all finite abelian extensions of `ℚ_∞` of `p`-power degree that are
unramified at every prime not above `p`. The Iwasawa module `X_∞` is
`Gal(M_∞/ℚ_∞)`, with Mathlib's Krull topology. Its `ℤ_p[[Gal(ℚ_∞/ℚ)]]`-module structure is not
built here. Defined for every `p : ℕ` (no primality hypothesis); the usual meaning is the one
at prime `p`, and at `p = 0` or `p = 1` the value is junk.

Original citation: Washington, Introduction to Cyclotomic Fields.
See more: McCallum, Greenberg's conjecture and units in multiple Z_p-extensions, arXiv:math/0007209;
Rodrigues Jacinto, Williams, An introduction to p-adic L-functions, arXiv:2309.15692, §13.2 (after
Mazur and Wiles, 1984).
Catalogue: nt-def-maximal-abelian-pro-p-extension. -/
def maximalAbelianProPExtension : IntermediateField (adjoinPPowRootsOfUnity p Ω) Ω :=
  ⨆ (L : IntermediateField (adjoinPPowRootsOfUnity p Ω) Ω)
    (_ : IsAbelianPUnramifiedOutside p Ω L), L

end IntermediateField
