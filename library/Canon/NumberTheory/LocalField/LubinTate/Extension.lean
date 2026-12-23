import Canon.RingTheory.FormalGroup.FormalAModule.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.TopologicallyNilpotent

noncomputable section

variable {A : Type*} [CommRing A]

namespace FormalGroup

/-- A formal group law `F` over `A` is a *Lubin–Tate formal group law* for `ϖ ∈ A`: `F = F_f` for a
Lubin–Tate series `f ∈ ℰ_ϖ` (`f(X) ≡ ϖX` modulo degree `2`, `f(X) ≡ X^q` modulo `ϖ`), i.e. some
`f ∈ ℰ_ϖ` is an endomorphism of `F`, `f(F(X, Y)) = F(f(X), f(Y))`. For `A = 𝒪_K` these are the
laws with an endomorphism whose linear term is a prime element and which reduces to the
Frobenius `T ↦ T^q` modulo `𝔪`; e.g. `X + Y + XY` over `ℤ_p` for `ϖ = p`, via `(1 + T)^p - 1`.
Original citation: Milne (2020), Class Field Theory, p. 33–34.
See more: Yoshida, Local class field theory via Lubin-Tate theory, arXiv:math/0606108, (3.2.1);
Proposition 3.5(i), case L = K; Sharifi, Algebraic Number Theory, Definition 9.7.14.
Catalogue: nt-def-lubin-tate-formal-group-law. -/
def IsLubinTate (F : FormalGroup A) (ϖ : A) : Prop :=
  ∃ f : F.Hom F, f.toPowerSeries ∈ PowerSeries.lubinTateSeries ϖ

variable {B : Type*} [CommRing B] [Algebra A B] [TopologicalSpace B]

/-- The sum `α +_F β = F(α, β) = ∑_d F_d α^{d₀} β^{d₁}` of the series `F` at `α, β ∈ B`, the
coefficients mapped to `B` (`0` when the sum does not converge). For `B = K^al` (or `ℂ_K`),
`|α|, |β| < 1` and `F = F_f` this is the addition of the Lubin–Tate module `Λ_f`.
Original citation: Milne (2020), Class Field Theory, §3.
See more: Anschütz, Lecture notes on Lubin-Tate spaces, paragraph before Definition 1.25.
Catalogue: nt-con-lubin-tate-module. -/
def tsumAdd (F : FormalGroup A) (α β : B) : B :=
  ∑' d : Fin 2 →₀ ℕ, algebraMap A B (MvPowerSeries.coeff d F.toPowerSeries) * α ^ d 0 * β ^ d 1

end FormalGroup

/-- The value `f(α) = ∑ₙ fₙ αⁿ` of the power series `f ∈ A[[T]]` at `α ∈ B`, the coefficients mapped
to `B` (`0` when the sum does not converge). For `B = K^al` (or `ℂ_K`), `|α| < 1` and
`f = [a]_f` this is the action `a · α` of `a ∈ A` on the Lubin–Tate module `Λ_f`.
Original citation: Milne (2020), Class Field Theory, §3.
See more: Anschütz, Lecture notes on Lubin-Tate spaces, paragraph before Definition 1.25.
Catalogue: nt-con-lubin-tate-module. -/
def PowerSeries.tsumEval {B : Type*} [CommRing B] [Algebra A B] [TopologicalSpace B]
    (f : PowerSeries A) (α : B) : B :=
  ∑' n, algebraMap A B (PowerSeries.coeff n f) * α ^ n

namespace LubinTate

/-- The underlying set `{α ∈ K^al : |α| < 1}` of the Lubin–Tate module `Λ_f`, inside a field `Ω`
over `K` (`K^al`, or `ℂ_K`): the `α ∈ Ω` algebraic over `K` with `αⁿ → 0`. Its `A`-module
structure is `α +_f β = F_f(α, β)` (`FormalGroup.tsumAdd`) and `a · α = [a]_f(α)`
(`PowerSeries.tsumEval`); up to canonical isomorphism it does not depend on `f ∈ ℰ_π` (`Λ_π`).
Original citation: Milne (2020), Class Field Theory, §3.
See more: Anschütz, Lecture notes on Lubin-Tate spaces, paragraph before Definition 1.25.
Catalogue: nt-con-lubin-tate-module. -/
def disc (K : Type*) [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω] [TopologicalSpace Ω] :
    Set Ω :=
  {α | IsAlgebraic K α ∧ IsTopologicallyNilpotent α}

end LubinTate

namespace FormalAModule

variable (M : FormalAModule A A) (K : Type*) [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω]
  [Algebra A Ω] [TopologicalSpace Ω]

/-- The `n`-th level Lubin–Tate torsion module `Λ_n = Λ_f[ϖ^n]`: the points `α ∈ Λ_f`
(`α ∈ K^al`, `|α| < 1`) killed by `[ϖ^n]_f`, where `M` is `F_f` with the series `[a]_f` (so
`[ϖ]_M = f`). Since `[ϖ^n]_f = f ∘ ⋯ ∘ f`, these are the roots of `f^{(n)}` of absolute value
`< 1`; for `f` a polynomial, all roots of `f^{(n)}` in `K^al`. `Λ_0 = {0}`.
Original citation: Milne (2020), Class Field Theory, §3.
See more: Anschütz, Lecture notes on Lubin-Tate spaces, Definition 1.25.
Catalogue: nt-con-n-th-level-lubin-tate-torsion-module. -/
def lubinTateTorsion (ϖ : A) (n : ℕ) : Set Ω :=
  {α | α ∈ LubinTate.disc K Ω ∧ (M.smul (ϖ ^ n)).tsumEval α = 0}

/-- The Lubin–Tate extension of level `n`, `K_{π,n} = K(Λ_n) ⊆ Ω`: the subfield generated over
`K` by the `ϖ^n`-torsion `Λ_n` of the Lubin–Tate module of `M = F_f`; for `f` a polynomial, the
splitting field of `f^{(n)}` over `K` (Fargues–Scholze's `E_n = E(G[π^n])`). `K_{π,0} = K`.
Original citation: Milne (2020), Class Field Theory, Theorem 3.6.
See more: Anschütz, Lecture notes on Lubin-Tate spaces, Definition 1.25.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 59, prose,
unnumbered.
Catalogue: nt-con-lubin-tate-extension-finite-level. -/
def lubinTateField (ϖ : A) (n : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K (M.lubinTateTorsion K Ω ϖ n)

/-- The Lubin–Tate extension `K_π` of `K` attached to `ϖ`: the compositum of the
finite-level extensions `K_{π,n} = K(Λ_n)` (an increasing union, since `Λ_n ⊆ Λ_{n+1}`).
Original citation: Milne (2020), Class Field Theory.
See more: Yoshida, Local class field theory via Lubin-Tate theory, arXiv:math/0606108, Definition 5.3,
case x = π (L = K); Anschütz, Lecture notes on Lubin-Tate spaces.
Catalogue: nt-con-lubin-tate-extension-2. -/
def lubinTateExtension (ϖ : A) : IntermediateField K Ω :=
  ⨆ n, M.lubinTateField K Ω ϖ n

end FormalAModule
