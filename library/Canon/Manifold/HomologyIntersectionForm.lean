/-
The intersection form on the middle homology of a compact oriented manifold, boundary allowed.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Manifold.FundamentalCycle
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The intersection form on middle homology

Let `M` be a compact oriented manifold of dimension `2k`, possibly with boundary.  Capping with
the fundamental class is an isomorphism from `H^k(M, ∂M; ℤ)` onto `H_k(M; ℤ)`.  The intersection
form on `H_k(M; ℤ)` is the cup product of the two dual classes evaluated on the fundamental class.

## Main definition

* `Manifold.IsHomologyIntersectionForm o Q`: `Q` is the intersection form on `H_k(M; ℤ)` of the
  manifold with the orientation `o`.
-/

open scoped Manifold
open AlgebraicTopology

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The class `x` of `H_p(M; ℤ)` is the cap product of the cochain `α` of degree `q` with the
chain `μ` of degree `p + q`: it is the class of a cycle on which every `p`-cochain `φ` takes the
value of the cup product `φ ∪ α` on `μ`. -/
def IsHomologyIntersectionForm.IsCapClass {p q : ℕ} (μ : singularChain M (p + q))
    (α : singularCochain M ℤ q) (x : (((singularHomologyFunctor (ModuleCat.{u} ℤ) p).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) : Prop :=
  ∃ c : (singularChainComplexB ℤ M).cycles p,
    ((singularChainComplexB ℤ M).homologyπ p).hom c = x ∧
      ∀ φ : singularCochain M ℤ p,
        singularChainEval ℤ p φ (((singularChainComplexB ℤ M).iCycles p).hom c) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p q φ α) μ

/-- The bilinear form `Q` on `H_k(M; ℤ)` is the **intersection form** of the compact manifold
`M` of dimension `2k` with the orientation `o`, the boundary allowed to be nonempty.  In detail:

* for some fundamental cycle every class is the cap product of it with a relative `k`-cocycle of
  `(M, ∂M)`;
* for every fundamental cycle `μ` and relative cocycles `α`, `β` dual in this way to the classes
  `x`, `y`, the value `Q x y` is `⟨α ∪ β, [M, ∂M]⟩`, the value of `α ∪ β` on `μ`.

See more: kindred-geometric-flyping p.16
Convention: integer coefficients, torsion classes included; the form is given on homology through duality, the first class's dual cocycle first in the cup product; the two usual sign conventions for the cap product give the same form. -/
def IsHomologyIntersectionForm (o : Orientation I M) {k : ℕ}
    (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) : Prop :=
  (∃ μ : singularChain M (k + k), IsFundamentalCycle o μ ∧
      ∀ x, ∃ α : relativeCocycles ℤ M ℤ (I.boundary M) k,
        IsHomologyIntersectionForm.IsCapClass μ α.1 x) ∧
    ∀ (μ : singularChain M (k + k)) (α β : relativeCocycles ℤ M ℤ (I.boundary M) k) x y,
      IsFundamentalCycle o μ → IsHomologyIntersectionForm.IsCapClass μ α.1 x →
        IsHomologyIntersectionForm.IsCapClass μ β.1 y →
          Q x y = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k k α.1 β.1) μ

end Manifold
