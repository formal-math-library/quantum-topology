/-
The canonical homology orientation of a closed oriented 3-manifold (Turaev).
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.HomologyOrientationB
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Manifold.FundamentalCycle

/-!
# The canonical homology orientation of a closed oriented 3-manifold

A homology orientation of a space is an orientation of its total real homology.  A closed
oriented 3-manifold `M` has a canonical one, `ω_M`: take any basis of `H_0(M; ℝ)` and any basis
of `H_1(M; ℝ)`, and let the Poincaré dual bases follow, in `H_2(M; ℝ)` and in `H_3(M; ℝ)`.  For a
connected manifold this is the orientation of a basis `([pt], h, h^*, [M])`, where `h` is a basis
of `H_1(M; ℝ)` and `h^*` the dual basis of `H_2(M; ℝ)`.  Turaev's torsion of a closed oriented
3-manifold with a complex spin structure is taken with respect to this homology orientation.

Duality is stated with singular chains: the Poincaré dual of the class of a real cocycle `β` is
its cap product with the fundamental class, and the intersection number of a class `x` with this
dual is the value of `β` on `x`.

## Main definitions

* `Manifold.IsCanonicalHomologyOrientation o ω`: `ω` is the canonical homology orientation of
  the closed oriented 3-manifold `(M, o)`.

Its helpers, in the namespace `Manifold.IsCanonicalHomologyOrientation`:

* `IsCapClass μ β y`: the real homology class `y` is the cap product of the class of the
  cocycle `β` with the class of the integral cycle `μ`.
* `IsDualFamily o x y`: the family `y` of classes of `H_p(M; ℝ)` is Poincaré dual to the family
  `x` of classes of `H_q(M; ℝ)`.
* `IsSelfDualBasis o h`: in the graded basis `h` of `H_*(M; ℝ)`, the bases of `H_2` and `H_3`
  are Poincaré dual to those of `H_1` and `H_0`.
-/

open scoped Manifold
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

namespace IsCanonicalHomologyOrientation

/-- The class `y` of `H_p(M; ℝ)` is the cap product `[β] ∩ [μ]` of the class of the real singular
`q`-cocycle `β` with the class of the integral singular `(p + q)`-chain `μ`, which is meant to be
a cycle: `y` is the class of a real singular `p`-cycle `c` on which every real `p`-cochain `φ`
takes the value of the cup product `φ ∪ β` on `μ`. -/
def IsCapClass {p q : ℕ} (μ : singularChain M (p + q)) (β : singularCocyclesB ℝ M ℝ q)
    (y : (singularChainComplexB ℝ M).homology p) : Prop :=
  ∃ c : (singularChainComplexB ℝ M).cycles p,
    ((singularChainComplexB ℝ M).homologyπ p).hom c = y ∧
      ∀ φ : singularCochain M ℝ p,
        singularChainEval ℝ p φ (((singularChainComplexB ℝ M).iCycles p).hom c) =
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℝ ℝ) p q φ (β : singularCochain M ℝ q)) μ

/-- The family `y` of classes of `H_p(M; ℝ)` is Poincaré dual to the family `x` of classes of
`H_q(M; ℝ)`, on the manifold `M` of dimension `p + q` with the orientation `o`: there are a
fundamental cycle `μ` of `M` and real singular `q`-cocycles `β j` such that

* `y j` is the Poincaré dual of the class of `β j`, its cap product with the fundamental class;
* the class of `β j` takes the value `1` on `x j` and the value `0` on `x i` for `i ≠ j`.

The value of `β j` on `x i` is the intersection number of `x i` with `y j` up to the sign
`(-1) ^ (p * q)`; in use `p * q` is even, as it is for all `p` and `q` with `p + q = 3`, and then
the condition says that the intersection number of `x i` with `y j` is `1` for `i = j` and `0`
otherwise. -/
def IsDualFamily (o : Orientation I M) {p q k : ℕ}
    (x : Fin k → (singularChainComplexB ℝ M).homology q)
    (y : Fin k → (singularChainComplexB ℝ M).homology p) : Prop :=
  ∃ (μ : singularChain M (p + q)) (β : Fin k → singularCocyclesB ℝ M ℝ q),
    IsFundamentalCycle o μ ∧ (∀ j, IsCapClass μ (β j) (y j)) ∧
      ∀ i j, singularCohomologyB.kronecker ℝ M ℝ q (Submodule.Quotient.mk (β j)) (x i) =
        if i = j then 1 else 0

/-- The graded basis `h` of the real homology of the 3-manifold `M` with the orientation `o`
consists of a basis `h 0` of `H_0(M; ℝ)`, a basis `h 1` of `H_1(M; ℝ)` and their Poincaré dual
bases: `h 3` is the basis of `H_3(M; ℝ)` dual to `h 0`, and `h 2` is the basis of `H_2(M; ℝ)`
dual to `h 1`, with the same numbering (`IsDualFamily`).  For a connected `M` this is a
basis `([pt], h, h^*, [M])`, up to a factor on `[pt]` and the inverse factor on `[M]`. -/
def IsSelfDualBasis (o : Orientation I M) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)) : Prop :=
  ∃ (h₃ : k 3 = k 0) (h₂ : k 2 = k 1),
    IsDualFamily o (p := 3) (q := 0) (h 0) (fun j => h 3 (Fin.cast h₃.symm j)) ∧
      IsDualFamily o (p := 2) (q := 1) (h 1) (fun j => h 2 (Fin.cast h₂.symm j))

end IsCanonicalHomologyOrientation

/-- The homology orientation `ω` is the **canonical homology orientation** `ω_M` of the closed
3-manifold `M` with the orientation `o`: the orientation of the total real homology of `M`
determined by an arbitrary basis of `H_0(M; ℝ)` and of `H_1(M; ℝ)` followed by the Poincaré dual
basis of `H_2(M; ℝ)` and of `H_3(M; ℝ)`.

In full, `M` is Hausdorff, compact and without boundary; there is a graded basis `h` of
`H_*(M; ℝ)` in which `h 3` is the basis Poincaré dual to `h 0` and `h 2` is the basis Poincaré
dual to `h 1`, with the same numbering (`IsSelfDualBasis` of this namespace: the intersection
number of the `i`-th vector of `h 0` or `h 1` with the `j`-th vector of `h 3` or `h 2` is `1` if
`i = j` and `0` otherwise); and every such graded basis determines `ω`
(`AlgebraicTopology.HomologyOrientation.IsPositive`), its vectors being taken in the order of
the degrees.  For a connected `M` these are the bases `([pt], h, h^*, [M])`: the class of a
point, a basis of `H_1(M; ℝ)`, the dual basis of `H_2(M; ℝ)` and the fundamental class.

The manifold has dimension three, as its fundamental cycle is a 3-chain.  The opposite
orientation of `M` has the canonical homology orientation `(-1) ^ (b₀(M) + b₁(M)) ω_M`.

See more: turaev-surgery-formula-torsions-sw p.44
See more: turaev-surgery-formula-torsions-sw p.45
See more: turaev-surgery-formula-torsions-sw p.46
Convention: a relation, true of at most one `ω`: all bases are asked to determine it. Bases come in the order `H_0`, `H_1`, then the dual bases in `H_2`, `H_3` (for connected `M`: point class, `h`, `h^*`, class of `M`); duality is the cap product with the fundamental class, whose signs do not matter here. -/
def IsCanonicalHomologyOrientation (o : Orientation I M) (ω : HomologyOrientation M) : Prop :=
  T2Space M ∧ CompactSpace M ∧ BoundarylessManifold I M ∧
    (∃ (k : ℕ → ℕ)
      (h : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)),
      IsCanonicalHomologyOrientation.IsSelfDualBasis o h) ∧
    ∀ (k : ℕ → ℕ)
      (h : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)),
      IsCanonicalHomologyOrientation.IsSelfDualBasis o h → ω.IsPositive h

end Manifold
