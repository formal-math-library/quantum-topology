import Canon.Lemmas.Links5.Connection.Examples.Parallel
import Canon.Lemmas.Published5.ParallelGraph

/-!
# The connection of a unitary matrix

## Main definitions

* `Published5.unitaryConnection`: the connection of a unitary matrix, from two vertices that are
  joined by parallel edges to themselves.
-/

noncomputable section

namespace Published5

variable {m : ℕ} [NeZero m] {x w : (parallelGraph m).Vertex}

/-- An edge followed by the only vertical edge. -/
def edgeVertical (h : x ≠ w) :
    Prolong ((parallelGraph m).Edge x) (fun y w => PLift (y = w)) w ≃ Fin m where
  toFun p := p.2.1.1
  invFun i := ⟨w, ⟨i, h⟩, ⟨rfl⟩⟩
  left_inv := by
    rintro ⟨_, _, ⟨rfl⟩⟩
    rfl
  right_inv _ := rfl

/-- The only vertical edge followed by an edge. -/
def verticalEdge (h : x ≠ w) :
    Prolong (fun z => PLift (x = z)) (parallelGraph m).Edge w ≃ Fin m where
  toFun p := p.2.2.1
  invFun i := ⟨x, ⟨rfl⟩, ⟨i, h⟩⟩
  left_inv := by
    rintro ⟨_, ⟨rfl⟩, _⟩
    rfl
  right_inv _ := rfl

/-- The connection of a unitary matrix `U`, from two vertices with `m` parallel edges to themselves.
One vertical edge joins every vertex with itself. The cells whose upper left vertex is the base
vertex `false` have the entries of `U` as their numbers, and the other cells have the conjugate
numbers. -/
def unitaryConnection (U : Matrix.unitaryGroup (Fin m) ℂ) :
    Connection (parallelGraph m) (parallelGraph m) where
  Edge x z := PLift (x = z)
  odd_of_edge e := e.down ▸ rfl
  val {x _ _ _} k _ _ l := (bif x then Matrix.UnitaryGroup.map_star U else U).1 k.1 l.1
  conjTranspose_mul_matrix x w := by
    by_cases h : x = w
    · ext ⟨z, ⟨rfl⟩, l⟩
      exact absurd h l.2
    · exact Links5.conjTranspose_submatrix_mul (bif x then Matrix.UnitaryGroup.map_star U else U)
        (edgeVertical h) (verticalEdge h)
  matrix_mul_conjTranspose x w := by
    by_cases h : x = w
    · ext ⟨y, k, ⟨rfl⟩⟩
      exact absurd h k.2
    · exact Links5.submatrix_mul_conjTranspose (bif x then Matrix.UnitaryGroup.map_star U else U)
        (edgeVertical h) (verticalEdge h)
  val_rev {x y z w} k m m' l := by
    obtain rfl := Bool.eq_not.2 k.2.symm
    change _ = ((√(1 * 1 / (1 * 1)) : ℝ) : ℂ) * _
    rw [mul_one, div_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
    cases x
    · rfl
    · exact (Complex.conj_conj _).symm

/-- Two unitary matrices that do not commute, not even up to numbers. -/
theorem exists_unitary_not_commute : ∃ U V : Matrix.unitaryGroup (Fin 2) ℂ,
    ∀ a b : ℂ, a • (U * V).1 = b • (V * U).1 → a = 0 ∧ b = 0 := by
  refine ⟨⟨!![0, 1; 1, 0], Matrix.mem_unitaryGroup_iff.2 ?_⟩, ⟨!![1, 0; 0, Complex.I],
    Matrix.mem_unitaryGroup_iff.2 ?_⟩, fun a b h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]
  · have h1 : a * Complex.I = b := by simpa using congrFun (congrFun h 0) 1
    have h2 : a = b * Complex.I := by simpa using congrFun (congrFun h 1) 0
    rw [← h1, mul_assoc, Complex.I_mul_I, mul_neg_one] at h2
    rw [← h1, self_eq_neg.1 h2, zero_mul, and_self]

end Published5
