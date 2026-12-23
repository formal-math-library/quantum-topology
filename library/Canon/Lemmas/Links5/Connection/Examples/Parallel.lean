import Canon.Published5.Connection.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Connections on a graph with one edge

Both vertices of a graph with one edge have the same weight. A unitary matrix gives a connection
from this graph to itself with parallel vertical edges.

## Main definitions

* `Links5.edgeGraph`: the graph with one edge.
* `Links5.parallelConnection`: the connection of a unitary matrix.
-/

open scoped ComplexConjugate Matrix

noncomputable section

namespace Links5

open Published5

/-- **The graph with one edge**, based at the vertex `false`. -/
def edgeGraph : PointedGraph where
  Vertex := Bool
  Edge u v := PLift (v = !u)
  rev e := ⟨by rw [e.down, Bool.not_not]⟩
  rev_rev _ := rfl
  base := false
  odd v := v
  odd_base := rfl
  odd_of_edge e := e.down
  connected
    | false => .refl
    | true => .single ⟨⟨rfl⟩⟩
  weight _ := 1
  weight_pos _ := one_pos
  weight_base := rfl
  norm := 1
  norm_pos := one_pos
  sum_weight u := by cases u <;> simp

variable {x w : edgeGraph.Vertex} (h : edgeGraph.Edge x w) (κ : Type)

/-- The pairs of an edge of the graph and one of several parallel vertical edges. -/
def edgeParallelEquiv : Prolong (edgeGraph.Edge x) (fun y w => PLift (y = w) × κ) w ≃ κ where
  toFun p := p.2.2.2
  invFun i := ⟨w, h, ⟨rfl⟩, i⟩
  left_inv := by
    rintro ⟨y, ⟨_⟩, ⟨rfl⟩, i⟩
    rfl
  right_inv _ := rfl

/-- The pairs of one of several parallel vertical edges and an edge of the graph. -/
def parallelEdgeEquiv : Prolong (fun z => PLift (x = z) × κ) edgeGraph.Edge w ≃ κ where
  toFun p := p.2.1.2
  invFun i := ⟨x, ⟨⟨rfl⟩, i⟩, h⟩
  left_inv := by
    rintro ⟨y, ⟨⟨rfl⟩, i⟩, ⟨_⟩⟩
    rfl
  right_inv _ := rfl

variable {κ} [Fintype κ] [DecidableEq κ]

theorem conjTranspose_submatrix_mul {I J : Type} [Fintype I] [DecidableEq J]
    (U : Matrix.unitaryGroup κ ℂ) (e : I ≃ κ) (f : J ≃ κ) :
    (U.1.submatrix e f)ᴴ * U.1.submatrix e f = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.1 U.2, Matrix.submatrix_one_equiv]

theorem submatrix_mul_conjTranspose {I J : Type} [Fintype J] [DecidableEq I]
    (U : Matrix.unitaryGroup κ ℂ) (e : I ≃ κ) (f : J ≃ κ) :
    U.1.submatrix e f * (U.1.submatrix e f)ᴴ = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.1 U.2, Matrix.submatrix_one_equiv]

/-- **The connection of a unitary matrix** on the graph with one edge. Its vertical edges join every
vertex with itself, once for every index of the matrix. The cells with the upper left vertex `false`
have the entries of the matrix as their numbers. -/
def parallelConnection (U : Matrix.unitaryGroup κ ℂ) : Connection edgeGraph edgeGraph where
  Edge x z := PLift (x = z) × κ
  odd_of_edge e := e.1.down.symm
  val {x _ _ _} _ m m' _ := (bif x then star U else U).1 m'.2 m.2
  conjTranspose_mul_matrix x w := by
    by_cases h : Nonempty (edgeGraph.Edge x w)
    · obtain ⟨h⟩ := h
      exact conjTranspose_submatrix_mul (bif x then star U else U) (edgeParallelEquiv h κ)
        (parallelEdgeEquiv h κ)
    · ext ⟨y, ⟨⟨rfl⟩, i⟩, e⟩
      exact absurd ⟨e⟩ h
  matrix_mul_conjTranspose x w := by
    by_cases h : Nonempty (edgeGraph.Edge x w)
    · obtain ⟨h⟩ := h
      exact submatrix_mul_conjTranspose (bif x then star U else U) (edgeParallelEquiv h κ)
        (parallelEdgeEquiv h κ)
    · ext ⟨y, e, ⟨⟨rfl⟩, i⟩⟩
      exact absurd ⟨e⟩ h
  val_rev {x y z w} k m m' l := by
    obtain rfl := k.down
    change _ = ((√(1 * 1 / (1 * 1)) : ℝ) : ℂ) * _
    rw [mul_one, div_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
    cases x
    · rfl
    · exact (Complex.conj_conj _).symm

end Links5
