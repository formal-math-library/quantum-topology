import Canon.Published5.Connection.Basic

/-!
# The sum of two connections

* `Published5.Connection.sum`: the vertical edges of both connections, without cells from the ones
  to the others.
-/

open scoped ComplexConjugate Matrix

noncomputable section

namespace Published5

variable {V W X : Type}

/-- A path whose last edge is of one of two kinds. -/
def prolongSum {P : V → Type} {E F : V → W → Type} {w : W} :
    Prolong P (fun v w => E v w ⊕ F v w) w ≃ Prolong P E w ⊕ Prolong P F w where
  toFun
    | ⟨v, p, .inl e⟩ => .inl ⟨v, p, e⟩
    | ⟨v, p, .inr e⟩ => .inr ⟨v, p, e⟩
  invFun
    | .inl ⟨v, p, e⟩ => ⟨v, p, .inl e⟩
    | .inr ⟨v, p, e⟩ => ⟨v, p, .inr e⟩
  left_inv := by rintro ⟨v, p, e | e⟩ <;> rfl
  right_inv := by rintro (⟨v, p, e⟩ | ⟨v, p, e⟩) <;> rfl

/-- A path whose last edge but one is of one of two kinds. -/
def sumProlong {P Q : V → Type} {E : V → W → Type} {w : W} :
    Prolong (fun v => P v ⊕ Q v) E w ≃ Prolong P E w ⊕ Prolong Q E w where
  toFun
    | ⟨v, .inl p, e⟩ => .inl ⟨v, p, e⟩
    | ⟨v, .inr p, e⟩ => .inr ⟨v, p, e⟩
  invFun
    | .inl ⟨v, p, e⟩ => ⟨v, .inl p, e⟩
    | .inr ⟨v, p, e⟩ => ⟨v, .inr p, e⟩
  left_inv := by rintro ⟨v, p | p, e⟩ <;> rfl
  right_inv := by rintro (⟨v, p, e⟩ | ⟨v, p, e⟩) <;> rfl

namespace Connection

variable {K L : PointedGraph} (α β : Connection K L)

/-- The numbers of the cells of the sum of two connections. -/
def sumVal {x y z w} (k : K.Edge x y) : α.Edge x z ⊕ β.Edge x z → α.Edge y w ⊕ β.Edge y w →
    L.Edge z w → ℂ
  | .inl m, .inl m', l => α.val k m m' l
  | .inr m, .inr m', l => β.val k m m' l
  | _, _, _ => 0

theorem cellMatrix_sumVal (x : K.Vertex) (w : L.Vertex) :
    cellMatrix (@sumVal _ _ α β) x w =
      (Matrix.fromBlocks (α.matrix x w) 0 0 (β.matrix x w)).submatrix prolongSum sumProlong := by
  ext ⟨y, k, m' | m'⟩ ⟨z, m | m, l⟩ <;> rfl

/-- The sum of two connections. -/
def sum : Connection K L where
  Edge x z := α.Edge x z ⊕ β.Edge x z
  odd_of_edge
    | .inl m => α.odd_of_edge m
    | .inr m => β.odd_of_edge m
  val := sumVal α β
  conjTranspose_mul_matrix x w := by
    rw [cellMatrix_sumVal, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [α.conjTranspose_mul_matrix, β.conjTranspose_mul_matrix]
  matrix_mul_conjTranspose x w := by
    rw [cellMatrix_sumVal, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [α.matrix_mul_conjTranspose, β.matrix_mul_conjTranspose]
  val_rev
    | k, .inl m, .inl m', l => α.val_rev k m m' l
    | k, .inr m, .inr m', l => β.val_rev k m m' l
    | k, .inl m, .inr m', l => (by simp [sumVal])
    | k, .inr m, .inl m', l => (by simp [sumVal])

variable {α β} in
theorem sum_edge_sum {x z} (f : (α.sum β).Edge x z → ℂ) :
    ∑ m, f m = ∑ m, f (.inl m) + ∑ m, f (.inr m) :=
  Fintype.sum_sum_type f

end Connection

end Published5
