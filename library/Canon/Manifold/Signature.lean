/-
The signature of a compact oriented manifold of dimension divisible by four.
-/
import Canon.Manifold.FundamentalCycle
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.AlgebraicTopology.CochainCup
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The signature of a manifold of dimension `4k`

The intersection form of a compact oriented manifold `W` of dimension `4k`, possibly with
boundary, is the symmetric bilinear form `(a, b) ↦ ⟨a ∪ b, [W, ∂W]⟩` on `H^{2k}(W, ∂W)`: the cup
product of two relative classes, evaluated on the fundamental class.  In a basis the form is
given by a symmetric matrix; `b⁺` and `b⁻` are the numbers of positive and of negative
eigenvalues of that matrix, counted with multiplicity, and the signature of `W` is `b⁺ - b⁻`.
The form is taken over the real numbers.  For `k = 1` this is the signature of a 4-manifold; for
`k = 0` the manifold is a set of points with signs, and a point has signature `1` or `-1`
according to its sign.

Cohomology classes are represented by singular cocycles and the fundamental class by a
fundamental cycle, so that the value of the form on the class of a relative cocycle `φ` is the
value of the cochain `φ ∪ φ` on the cycle.  The signature is stated as a relation between the
oriented manifold and an integer.

## Main definition

* `Manifold.IsSignature k o s`: the integer `s` is the signature of the `4k`-manifold with
  orientation `o`.
-/

open scoped Manifold
open Module AlgebraicTopology

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]

/-- The integer `s` is the **signature** of the manifold `W` of dimension `4k` with orientation
`o`: there are a fundamental cycle `z` of `W`, a singular `4k`-chain representing `[W, ∂W]`, and
a quadratic form `Q` on the real vector space `H^{2k}(W, ∂W; ℝ)` such that

* `Q` is the intersection form: on the class of a relative singular `2k`-cocycle `φ` its value
  is `⟨φ ∪ φ, z⟩`, the value on `z` of the cup product of `φ` with itself;
* `s = b⁺ - b⁻`: in a basis `b` of `H^{2k}(W, ∂W; ℝ)` the form has a symmetric matrix
  (`Q.toMatrix b` in Mathlib), and `b⁺`, `b⁻` are the numbers of positive and of negative
  eigenvalues of that matrix, counted with multiplicity (`Matrix.posInertia`,
  `Matrix.negInertia`).

The first condition determines `Q`, as every class is the class of a cocycle, and `Q` is the
quadratic form of the symmetric bilinear form `(a, b) ↦ ⟨a ∪ b, [W, ∂W]⟩`.  The numbers `b⁺`,
`b⁻` do not depend on the basis.  The signature of a 4-manifold is the case `k = 1`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.87.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §101.3, Definition p.2449–2450, Lemma 101.11
(1); Cohen, Bundles, Manifolds, and Homotopy; Bei, Poincaré duality, Hilbert complexes and geometric
applications, arXiv:1209.3528
See more: beke-hayden-tour-dimension-four p.6
See more: beke-hayden-tour-dimension-four p.11
Convention: real coefficients, giving the signature of the integral form modulo torsion; classes relative to the boundary; no integer is a signature unless `W` has dimension `4 * k`; where `H^{2k}(W, ∂W; ℝ)` has no finite basis, as for no compact `W`, the only signature is 0. -/
def IsSignature (k : ℕ) (o : Orientation J W) (s : ℤ) : Prop :=
  ∃ (z : singularChain W (2 * k + 2 * k))
    (Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))),
    IsFundamentalCycle o z ∧
      (∀ φ : relativeCocycles ℝ W ℝ (J.boundary W) (2 * k),
        Q (Submodule.Quotient.mk φ) =
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z) ∧
      ((∃ (n : ℕ) (b : Basis (Fin n) ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))),
          s = ((Q.toMatrix b).posInertia : ℤ) - ((Q.toMatrix b).negInertia : ℤ)) ∨
        (¬ Module.Finite ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k)) ∧ s = 0))

end Manifold
