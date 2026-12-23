/-
Models over two elements of a cube of circle algebras, without gradings.
-/
import Canon.Khovanov.Basic
import Canon.Lemmas.Dowlin.CircleAlgebra
import Canon.Lemmas.Dowlin.PairFactorisation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Models of the cube of circle algebras over two elements

A `FarTopology.KH.CubeModel` of a diagram code `D` is a square-zero matrix of polynomials over
the field with two elements on finitely many generators, each lying over a state of `D`, that
never lowers a state.  Over every state its homology is cyclic, the polynomials in the variables
modulo the relations of the circles of that state, and on the two states of every edge
multiplication by a scalar that becomes the sum of the circles at two opposite slots of the
crossing is null-homotopic.  No grading is asked.

## Main declarations

* `FarTopology.KH.CubeModel`, `FarTopology.KH.CubeModel.block`.
-/

open MvPolynomial Function

namespace FarTopology.KH

open Dowlin (squareIdeal)

/-- A model over two elements of the cube of circle algebras of `D` with variables `ι` and
generators `σ`. -/
structure CubeModel (D : Diagram.PD) (ι σ : Type) [Fintype σ] [DecidableEq σ] where
  /-- The polynomial in the arcs of a polynomial in the variables. -/
  arcs : MvPolynomial ι (ZMod 2) →ₐ[ZMod 2] MvPolynomial D.Edge (ZMod 2)
  /-- Every arc is reached. -/
  arcs_surjective : Surjective arcs
  /-- The state over which a generator lies. -/
  vertex : σ → D.State
  /-- The differential, rows indexed by the source. -/
  matrix : Matrix σ σ (MvPolynomial ι (ZMod 2))
  /-- The differential squares to zero. -/
  matrix_mul_self : matrix * matrix = 0
  /-- The differential never lowers a state. -/
  vertex_le : ∀ x y, matrix x y ≠ 0 → ∀ c, vertex x c = true → vertex y c = true
  /-- The generator of the homology over a state. -/
  gen : ∀ s, {x // vertex x = s} → MvPolynomial ι (ZMod 2)
  /-- The homology over a state is the algebra of its circles. -/
  cyclic : ∀ s, LinearMap.IsCyclicHomology
    (Matrix.vecMulLinear (matrix.submatrix (Subtype.val : {x // vertex x = s} → σ) Subtype.val))
    ⊥ ((squareIdeal (ZMod 2) (D.Circle s)).comap ((rename (D.circleOf s)).comp arcs)) (gen s)
  /-- On the two states of an edge a scalar equal to the sum of the circles at two opposite slots
  is null-homotopic. -/
  edge_null : ∀ (s : D.State) (c : D.Crossing), s c = false →
    ∃ (ρ : MvPolynomial ι (ZMod 2))
      (H : Matrix ({x // vertex x = s} ⊕ {x // vertex x = update s c true})
        ({x // vertex x = s} ⊕ {x // vertex x = update s c true}) (MvPolynomial ι (ZMod 2))),
      rename (D.circleOf s) (arcs ρ) =
          X (D.circleOf s (D.edgeOf (c, 0))) + X (D.circleOf s (D.edgeOf (c, 2))) ∧
      rename (D.circleOf (update s c true)) (arcs ρ) =
          X (D.circleOf (update s c true) (D.edgeOf (c, 0))) +
            X (D.circleOf (update s c true) (D.edgeOf (c, 2))) ∧
      Matrix.fromBlocks (matrix.submatrix Subtype.val Subtype.val)
            (matrix.submatrix Subtype.val Subtype.val) 0
            (matrix.submatrix Subtype.val Subtype.val) * H +
          H * Matrix.fromBlocks (matrix.submatrix Subtype.val Subtype.val)
            (matrix.submatrix Subtype.val Subtype.val) 0
            (matrix.submatrix Subtype.val Subtype.val) = ρ • 1

namespace CubeModel

variable {D : Diagram.PD} {ι σ : Type} [Fintype σ] [DecidableEq σ] (M : CubeModel D ι σ)

/-- The block of the matrix between the generators over two states. -/
def block (s t : D.State) :
    Matrix {x // M.vertex x = s} {x // M.vertex x = t} (MvPolynomial ι (ZMod 2)) :=
  M.matrix.submatrix Subtype.val Subtype.val

/-- The block between states that are not comparable is zero. -/
theorem block_eq_zero {s t : D.State} (h : ¬ s ≤ t) : M.block s t = 0 :=
  Matrix.ext fun x y => by_contra fun hxy => h fun c hc =>
    y.2 ▸ M.vertex_le x.1 y.1 hxy c (x.2.symm ▸ hc)

end CubeModel

end FarTopology.KH
