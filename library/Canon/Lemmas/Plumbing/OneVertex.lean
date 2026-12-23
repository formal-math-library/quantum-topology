import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Plumbing.VertexExpansion

/-!
# The plumbing graph with one vertex

Its linking matrix is the weight `w`, its exponent at `ℓ` is `(3 sgn w - w) / 4 - ℓ² / (4 w)` and
its vertex factor is `(z - z⁻¹) ^ 2 = z² - 2 + z⁻²`.
-/

namespace Plumbing

/-- An isolated vertex gives `(z - z⁻¹) ^ 2 = z² - 2 + z⁻²`. -/
theorem vertexCoeff_isolated (l : ℤ) :
    vertexCoeff 0 l = (if l = 2 then 1 else 0) - (if l = 0 then 2 else 0) +
      (if l = -2 then 1 else 0) := by
  rw [vertexCoeff_eq_half_expansionCoeff, Nat.cast_zero, sub_zero, expansionCoeff_two,
    expansionCoeff_two]
  push_cast
  split_ifs <;> norm_num

/-- The linking matrix of one vertex is its weight. -/
theorem linkingMatrix_oneVertex (w : ℤ) :
    (⟨⊥, fun _ => w⟩ : Graph 1).linkingMatrix = Matrix.of fun _ _ => w := by
  ext i j
  fin_cases i; fin_cases j
  simp [Graph.linkingMatrix]

/-- Its vertex has no edge. -/
theorem degree_oneVertex (w : ℤ) : (⟨⊥, fun _ => w⟩ : Graph 1).degree 0 = 0 := by
  simp [Graph.degree, SimpleGraph.neighborSet]

/-- For a negative weight there is no positive eigenvalue and the signature is `-1`. -/
theorem inertia_oneVertex {w : ℤ} (hw : w < 0) :
    (((⟨⊥, fun _ => w⟩ : Graph 1).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia = 0) ∧
      ((⟨⊥, fun _ => w⟩ : Graph 1).linkingMatrix.map (Int.cast : ℤ → ℝ)).signature = -1 := by
  have h : (⟨⊥, fun _ => w⟩ : Graph 1).linkingMatrix.map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (w : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [linkingMatrix_oneVertex]
  have h1 : ¬ (0 : ℝ) < (w : ℝ) := not_lt.2 (by exact_mod_cast hw.le)
  have h2 : (w : ℝ) < 0 := by exact_mod_cast hw
  rw [h, Matrix.signature, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal,
    Fintype.card_subtype, Fintype.card_subtype]
  simp [h1, h2]

/-- One vertex of negative weight is negative definite. -/
theorem isNegativeDefinite_oneVertex {w : ℤ} (hw : w < 0) :
    (⟨⊥, fun _ => w⟩ : Graph 1).IsNegativeDefinite := by
  have h : -((⟨⊥, fun _ => w⟩ : Graph 1).linkingMatrix.map (Int.cast : ℤ → ℚ)) =
      Matrix.diagonal fun _ => -(w : ℚ) := by
    ext i j; fin_cases i; fin_cases j; simp [linkingMatrix_oneVertex]
  rw [Graph.IsNegativeDefinite, h]
  exact Matrix.PosDef.diagonal fun _ => by simpa using hw

/-- The exponent at `ℓ` of one vertex of negative weight. -/
theorem zhatExponent_oneVertex {w : ℤ} (hw : w < 0) (l : Fin 1 → ℤ) :
    (⟨⊥, fun _ => w⟩ : Graph 1).zhatExponent l = (-3 - (w : ℚ)) / 4 - (l 0 : ℚ) ^ 2 / w / 4 := by
  have hinv : (((⟨⊥, fun _ => w⟩ : Graph 1).linkingMatrix.map (Int.cast : ℤ → ℚ)))⁻¹ =
      Matrix.of fun _ _ => (w : ℚ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [linkingMatrix_oneVertex, Matrix.mul_apply, hw.ne]
  rw [Graph.zhatExponent, hinv, (inertia_oneVertex hw).2]
  simp [dotProduct, Matrix.mulVec]
  ring

end Plumbing
