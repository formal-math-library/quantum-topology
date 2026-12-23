import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.DirichletDensity

noncomputable section

open Filter Topology NumberField IsDedekindDomain

/-- The infinite product `Π_{n ≥ 0} (1 + b_n)` converges to `a`: the partial products
`Π_{n < m} (1 + b_n)` tend to `a` as `m → ∞`, and `a ≠ 0`.
Original citation: Milne (2020), Class Field Theory, p. 188.
See more: Lebl, Guide to Cultivating Complex Analysis, Definition 8.1.1; Lebl, Tasty Bits of Several
Complex Variables.
Catalogue: nt-def-convergent-infinite-product. -/
def Complex.HasConvergentProd (b : ℕ → ℂ) (a : ℂ) : Prop :=
  a ≠ 0 ∧ Tendsto (fun m : ℕ => ∏ n ∈ Finset.range m, (1 + b n)) atTop (𝓝 a)

/-- The infinite product `Π_{n ≥ 0} (1 + b_n)` converges: its partial products tend to a nonzero
limit.
Original citation: Milne (2020), Class Field Theory, p. 188.
See more: Lebl, Guide to Cultivating Complex Analysis, Definition 8.1.1; Lebl, Tasty Bits of Several
Complex Variables.
Catalogue: nt-def-convergent-infinite-product. -/
def Complex.ProdConverges (b : ℕ → ℂ) : Prop :=
  ∃ a, Complex.HasConvergentProd b a

/-- The infinite product `Π_{n ≥ 0} (1 + b_n)` converges absolutely: `b_n ≠ -1` for all `n`, and
`Π_{n ≥ 0} (1 + |b_n|)` converges.
Original citation: Milne (2020), Class Field Theory, p. 188.
See more: Lebl, Guide to Cultivating Complex Analysis, Definition 8.1.1; Lebl, Tasty Bits of Several
Complex Variables.
Catalogue: nt-def-convergent-infinite-product. -/
def Complex.ProdConvergesAbsolutely (b : ℕ → ℂ) : Prop :=
  (∀ n, b n ≠ -1) ∧ Complex.ProdConverges (fun n => (‖b n‖ : ℂ))

/-- Milne's relation `f(s) ≍ g(s)` as `s ↓ 1`: for some `ε > 0`, the difference `f(s) - g(s)` is
bounded for real `s` with `1 < s < 1 + ε`.
Original citation: Milne (2020), Class Field Theory, §4.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-not-the-relation-f-s-g-s-as-s-1-bounded-difference-near-s-1. -/
def Asymptotics.IsBoundedDiffNhdsGTOne {E : Type*} [SeminormedAddCommGroup E] (f g : ℝ → E) :
    Prop :=
  ∃ ε > 0, ∃ C : ℝ, ∀ s ∈ Set.Ioo 1 (1 + ε), ‖f s - g s‖ ≤ C

/-- The upper Dirichlet density `dens.sup X` of a set `X` of rational primes: the `limsup` as
`s → 1⁺` (`s` real) of `Σ_{p ∈ X} p^{-s} / Σ_p p^{-s}`. It lies in `[0, 1]`. The source
normalises by `log(1/(s-1))`, which is asymptotic to the denominator.
See more: deligne-serre-poids-1, §5.4, formula (5.4.1).
Catalogue: nt-def-upper-dirichlet-density-of-a-set-of-primes. -/
def Nat.Primes.upperDirichletDensity (X : Set Nat.Primes) : ℝ :=
  limsup (fun s : ℝ => (∑' p : X, (((p : Nat.Primes) : ℕ) : ℝ) ^ (-s)) /
    ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s)) (𝓝[>] 1)

/-- The set `S ⊆ ℕ` has natural density `c`: `#{n ∈ S : 0 < n ≤ N} / N → c` as `N → ∞`, i.e. the
number of elements of `S` up to `x` is `cx + o(x)`.
See more: deligne-serre-poids-1, §9(c), unnumbered parenthetical remark after Proposition 9.7.
See more: stein-ent, p. 15, prose.
Catalogue: nt-def-natural-density. -/
def Set.HasNatDensity (S : Set ℕ) (c : ℝ) : Prop :=
  Tendsto (fun N : ℕ => ((S ∩ Set.Ioc 0 N).ncard : ℝ) / N) atTop (𝓝 c)

/-- The set `S` of (finite) primes of the number field `K` has natural density `δ`: the quotient
`#{p ∈ S : Np ≤ N} / #{p : Np ≤ N}` tends to `δ` as `N → ∞`, where `Np = |𝒪_K/p|`.
Original citation: Milne, Algebraic Number Theory (course notes), Definition 8.30.
See more: Sutherland, 18.785 Number Theory I, Lecture 21 (Fall 2021), §21.4, prose before Proposition
21.12; Kedlaya, Notes on class field theory, Remark 2.4.14.
Original citation: Milne (2020), Class Field Theory, p. 194.
See more: Sutherland, 18.785 Number theory I, Lecture 21 (Fall 2021), §21.4, after Definition 21.11;
Kedlaya, Notes on class field theory, Remark 2.4.14.
Catalogue: nt-def-natural-density-of-a-set-of-primes-of-a-number-field. -/
def NumberField.Set.HasNaturalDensity {K : Type*} [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ => ({v ∈ S | Ideal.absNorm v.asIdeal ≤ N}.ncard : ℝ) /
    {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N}.ncard) atTop (𝓝 δ)

end
