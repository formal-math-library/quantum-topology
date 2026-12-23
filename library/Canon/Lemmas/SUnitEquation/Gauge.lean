import Canon.Lemmas.SUnitEquation.Basic

/-!
# Boxes and minimal chains

The geometry of numbers of the lattice of `S`-integral points, for systems of linear forms with
integer coefficients, one system for each place in `S` or infinite.

* `SUnitEquation.InBox L A t x`: the point `x` has `S`-integral coordinates and
  `|L_{v,i}(x)|_v ≤ t * A v i` for every place `v` and every row `i`.
* `SUnitEquation.MinimalChain L A`: a basis `x_1, …, x_M` of `S`-integral points chosen greedily,
  each of least gauge outside the span of the previous ones, with the gauges `μ_1, …, μ_M`
  (the successive minima of the box).
* `SUnitEquation.MinimalChain.flag c k`: the span of the first `k` points.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι]

/-- The point `x` lies in the box `A` enlarged by the factor `t`: its coordinates are
`S`-integers and `|L_{v,i}(x)|_v ≤ t * A v i` for every place `v` and every row `i`. -/
def InBox (L : Place K S → Matrix ι ι ℤ) (A : Place K S → ι → ℝ) (t : ℝ) (x : ι → K) : Prop :=
  (∀ i, IsSInteger K S (x i)) ∧ ∀ v i, formAbv L v i x ≤ t * A v i

/-- A minimal chain of the box `A` for the forms `L`: linearly independent `S`-integral points
`pt 0, pt 1, …`, as many as there are coordinates, and reals `mu 0, mu 1, …` such that `pt k`
lies in the box enlarged by `mu k`, and no `S`-integral point outside the span of the points
before `pt k` lies in the box enlarged by a factor less than `mu k`. -/
structure MinimalChain (L : Place K S → Matrix ι ι ℤ) (A : Place K S → ι → ℝ) where
  /-- The points of the chain. -/
  pt : Fin (Fintype.card ι) → ι → K
  /-- The successive minima. -/
  mu : Fin (Fintype.card ι) → ℝ
  inBox : ∀ k, InBox L A (mu k) (pt k)
  linearIndependent : LinearIndependent K pt
  le_of_notMem : ∀ (k : Fin (Fintype.card ι)) (x : ι → K) (t : ℝ), InBox L A t x →
    x ∉ Submodule.span K (pt '' {j | j < k}) → mu k ≤ t

/-- The span of the first `k` points of a minimal chain. -/
def MinimalChain.flag {L : Place K S → Matrix ι ι ℤ} {A : Place K S → ι → ℝ}
    (c : MinimalChain L A) (k : ℕ) : Submodule K (ι → K) :=
  Submodule.span K (c.pt '' {j | (j : ℕ) < k})

end SUnitEquation
