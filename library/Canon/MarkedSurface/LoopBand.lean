/-
The bands of a simple loop on a marked surface: the averages of the diagrams that join parallel
copies of the loop by the permutations of their ends.
-/
import Canon.MarkedSurface.LoopBangle
import Canon.MarkedSurface.LoopBracelet
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The bands of a simple loop

Let `L` be a simple loop of a marked surface `Σ = (S, M)` and `k` an integer.  Cut a short
interval `I` out of `L` and take `k` parallel copies of the arc that is left, inside a thin
annular neighbourhood of `L`.  On each side of the gap there are `k` ends.  For a permutation
`σ` of `k` letters, join the `j`-th end on the first side to the `σ j`-th end on the second side
by an arc across the gap, in such a way that no arc crosses itself and two arcs cross at most
once.  This gives a diagram `D_σ`, and the `k`-th band of `L` is the average

`Band_k(L) = (1 / k!) ∑_σ ⟨D_σ⟩`

of the classes of these `k!` diagrams, an element of `Sk(Σ) ⊗ ℚ`.  For `k = 0` there is no copy
and a single permutation, whose diagram is empty: the band is `1`.

Here a diagram is recorded by its image, a subset of `S`, and the annular neighbourhood by a
parametrisation `φ` by the annulus `Circle × [-1, 1]`, in which `L` is the core `Circle × {0}`.
The interval `I` is the part of the core over the arc of the circle of the angles of absolute
value less than `θ`; the parallel copies are the parts of the level circles `Circle × {t j}`
over the complementary arc; the joining arcs run in the part of the annulus over the closed arc
of the angles of absolute value at most `θ`, which is a closed disc around `I`.

## Main definitions

* `MarkedSurface.IsBandDiagram M L φ θ t σ D`: the subset `D` is a diagram `D_σ` of `L`.
* `MarkedSurface.bandAverage M D`: the average of the classes of a family of diagrams indexed
  by the permutations of `k` letters.
* `MarkedSurface.IsBand M L k x`: the element `x` of `Sk(Σ) ⊗ ℚ` is a `k`-th band of the simple
  loop `L`.
-/

open Set
open scoped Real TensorProduct

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The subset `D` of `S` is a *band diagram* `D_σ` of the loop `L` of the marked surface
`(S, M)`, in the annulus parametrised by `φ`, for the gap of half-width `θ`, the heights
`t 0, …, t (k - 1)` and the permutation `σ` of the `k` strands.

The map `φ` parametrises an annular neighbourhood of `L` without marked points, with `L` as the
core; the gap is the interval of `L` over the angles of absolute value less than `θ`, where
`0 < θ < π`; the heights satisfy `-1 < t 0 < … < t (k - 1) < 1`.  The strands are the parts of
the level circles `Circle × {t j}` over the arc of the circle of the angles of absolute value at
least `θ`; their ends are the points over the angles `-θ` and `θ`.  There are `k` joining arcs
`γ 0, …, γ (k - 1)`, each the image of the unit interval under a continuous injective map (so
that no arc crosses itself), such that

* `γ j` runs from the end of the strand `j` over the angle `-θ` to the end of the strand `σ j`
  over the angle `θ`;
* `γ j` stays in the part of the closed annulus over the arc of the angles of absolute value at
  most `θ`, and meets the strands only at its two end points;
* two different joining arcs have at most one common point, where they cross transversally.

Then `D` is the union of the strands and of the joining arcs, and it is a curve diagram. -/
def IsBandDiagram (M L : Set S) (φ : Circle × ℝ → S) (θ : ℝ) {k : ℕ} (t : Fin k → ℝ)
    (σ : Equiv.Perm (Fin k)) (D : Set S) : Prop :=
  IsAnnularNeighbourhood M L φ ∧ 0 < θ ∧ θ < π ∧ StrictMono t ∧ (∀ j, t j ∈ Ioo (-1 : ℝ) 1) ∧
    IsCurveDiagram M D ∧ ∃ γ : Fin k → unitInterval → S,
      (∀ j, Continuous (γ j) ∧ Function.Injective (γ j) ∧
        γ j 0 = φ (Circle.exp (-θ), t j) ∧ γ j 1 = φ (Circle.exp θ, t (σ j)) ∧
        (∀ s, γ j s ∈ φ '' {q | |(q.1 : ℂ).arg| ≤ θ ∧ q.2 ∈ Icc (-1 : ℝ) 1}) ∧
        ∀ s, γ j s ∈ φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} → s = 0 ∨ s = 1) ∧
      (∀ i j, i ≠ j → (range (γ i) ∩ range (γ j)).Subsingleton ∧
        Transverse M (range (γ i)) (range (γ j))) ∧
      D = φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} ∪ ⋃ j, range (γ j)

/-- The average of the classes of a family `D` of diagrams indexed by the permutations of `k`
letters: the element `(1 / k!) ∑ σ, ⟨D σ⟩` of `Sk(Σ) ⊗ ℚ`, written as the sum of the tensors
`⟨D σ⟩ ⊗ (1 / k!)`. -/
noncomputable def bandAverage (M : Set S) {k : ℕ} (D : Equiv.Perm (Fin k) → Set S) :
    SkeinAlgebra M ⊗[ℤ] ℚ :=
  ∑ σ, SkeinAlgebra.mk M (D σ) ⊗ₜ[ℤ] (k.factorial : ℚ)⁻¹

/-- The element `x` of `Sk(Σ) ⊗ ℚ` is a *`k`-th band* `Band_k(L)` of the simple loop `L` of the
marked surface `Σ = (S, M)`.

Take an annular neighbourhood of `L` without marked points, parametrised by `φ` with `L` as the
core; a gap, the short interval `I` of `L` over the angles of absolute value less than `θ`,
where `0 < θ < π`; and `k` parallel copies of the arc `L \ I`, the strands at `k` heights
`t 0 < … < t (k - 1)` strictly between `-1` and `1`.  For each of the `k!` permutations `σ` let
`D σ` be a band diagram: the strands, with the `j`-th end on one side of the gap joined to the
`σ j`-th end on the other side by arcs across the gap that do not cross themselves and cross one
another at most once.  Then `x` is the average of the classes of these diagrams,
`x = (1 / k!) ∑ σ, ⟨D σ⟩`.

For `k = 0` there is no strand and no joining arc, the diagram of the only permutation is empty,
and the band is `⟨∅⟩ = 1`.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4
Convention: `IsBand M L k x` is a relation: `x` is the average for some choice of annulus, gap, heights and arcs; uniqueness is not claimed. For `k = 0` there are no copies, each `D σ` is empty and `x = ⟨∅⟩ = 1`; the annulus is asked for then too: every simple loop of an oriented surface has one. -/
def IsBand (M L : Set S) (k : ℕ) (x : SkeinAlgebra M ⊗[ℤ] ℚ) : Prop :=
  IsSimpleLoop M L ∧ ∃ (φ : Circle × ℝ → S) (θ : ℝ) (t : Fin k → ℝ)
    (D : Equiv.Perm (Fin k) → Set S), (∀ σ, IsBandDiagram M L φ θ t σ (D σ)) ∧
      x = bandAverage M D

end MarkedSurface
