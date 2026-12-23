/-
The torsion of the boundary of a triangle for a representation of any rank.
-/
import Canon.Lemmas.Triangulation.HollowTriangleDiagonal
import Canon.Lemmas.Triangulation.HollowTriangleShear
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The torsion of a circle for a representation of any rank

The boundary of a triangle is a circle.  Let the loop running once around act on the
coefficients by an invertible matrix `U` of size `k`.  With the lifts along the two edges at the
vertex `0`, the twisted boundary matrix from edges to vertices has the blocks

```
 0  -1  -1
-1   0   1
 U   1   0
```

(rows: the vertices `0, 1, 2`; columns: the edges opposite to them), and its determinant is,
up to the sign, `det (1 - U)`.  So the twisted chain complex is acyclic exactly when `1` is not
an eigenvalue of `U`, and the torsion is `± (det (1 - U))⁻¹`.

* `TriangulationB.twistedBoundary_hollowTriangle_zpowers_apply`: the blocks.
* `Matrix.det_fromBlocks_neg_one_circle`: the determinant of the block matrix.
* `TriangulationB.twistedTorsion_hollowTriangle_zpowers`: the torsion.
-/

namespace Matrix

/-- The determinant of the block matrix with the rows `(-1, 0, -1)`, `(0, -1, 1)`, `(1, U, 0)`
of square blocks of the same size is `det (U - 1)`: two Schur complements. -/
theorem det_fromBlocks_neg_one_circle {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] (U : Matrix n n R) :
    (Matrix.fromBlocks (-1 : Matrix n n R)
      (Matrix.fromCols (0 : Matrix n n R) (-1 : Matrix n n R))
      (Matrix.fromRows (0 : Matrix n n R) (1 : Matrix n n R))
      (Matrix.fromBlocks (-1 : Matrix n n R) 1 U 0)).det = (U - 1).det := by
  have hS : Matrix.fromBlocks (-1 : Matrix n n R) 1 U 0 -
      Matrix.fromRows (0 : Matrix n n R) (1 : Matrix n n R) * (-1 : Matrix n n R) *
        Matrix.fromCols (0 : Matrix n n R) (-1 : Matrix n n R) =
      Matrix.fromBlocks (-1) 1 U (-1) := by
    rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp
  have h1 : ((-1 : Matrix n n R)).det * ((-1 : Matrix n n R)).det = 1 := by
    rw [← Matrix.det_mul]
    simp
  have hneg : (-1 : Matrix n n R) * (-1) = 1 := by simp
  let _ : Invertible (-1 : Matrix n n R) := ⟨-1, hneg, hneg⟩
  have hinv : ⅟(-1 : Matrix n n R) = -1 := rfl
  rw [Matrix.det_fromBlocks₁₁, hinv, hS, Matrix.det_fromBlocks₁₁, hinv, ← mul_assoc, h1, one_mul]
  congr 1
  simp [sub_eq_add_neg, add_comm]

end Matrix

namespace TriangulationB

open AbstractSimplicialComplex

/-- The blocks of the twisted boundary matrix of the boundary of a triangle, from edges to
vertices, for the representation in which the loop of winding number `m` acts as `U ^ m` and
the lifts along the spanning tree at the vertex `0`: rows are the vertices `0, 1, 2`, columns
the edges opposite to them. -/
theorem twistedBoundary_hollowTriangle_zpowers_apply {F : Type*} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F) (p q : Fin 3) (i j : Fin k) :
    hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleZPowersRep U)
      hollowTriangleSection 0
      (hollowTriangleVertexSimplex p, i) (hollowTriangleEdgeSimplex q, j) =
      (![![0, -1, -1], ![-1, 0, 1], ![(U : Matrix (Fin k) (Fin k) F), 1, 0]] :
        Fin 3 → Fin 3 → Matrix (Fin k) (Fin k) F) p q i j := by
  have h12 : (hollowTriangleEdgeSimplex 0).1 = {1, 2} := by decide
  have h02 : (hollowTriangleEdgeSimplex 1).1 = {0, 2} := by decide
  have h01 : (hollowTriangleEdgeSimplex 2).1 = {0, 1} := by decide
  have hsrc : (if i = j then (-1 : F) else 0) = (-1 : Matrix (Fin k) (Fin k) F) i j := by
    rw [Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> simp
  fin_cases p <;> fin_cases q
  · exact twistedBoundary_apply_of_not_subset _ _ _ 0 _ _
      (show ¬ (hollowTriangleVertexSimplex 0).1 ⊆ (hollowTriangleEdgeSimplex 0).1 by decide)
  · exact (twistedBoundary_edge_source _ _ _ (by decide : (0 : Fin 3) < 2) _ _ h02 rfl).trans
      hsrc
  · exact (twistedBoundary_edge_source _ _ _ (by decide : (0 : Fin 3) < 1) _ _ h01 rfl).trans
      hsrc
  · exact (twistedBoundary_edge_source _ _ _ (by decide : (1 : Fin 3) < 2) _ _ h12 rfl).trans
      hsrc
  · exact twistedBoundary_apply_of_not_subset _ _ _ 0 _ _
      (show ¬ (hollowTriangleVertexSimplex 1).1 ⊆ (hollowTriangleEdgeSimplex 1).1 by decide)
  · refine (twistedBoundary_edge_target _ _ _ (by decide : (0 : Fin 3) < 1) _ _ h01 rfl).trans ?_
    rw [edgeLoop_hollowTriangle, hollowTriangleEdgeClass_zero_left, map_one]
    rfl
  · refine (twistedBoundary_edge_target _ _ _ (by decide : (1 : Fin 3) < 2) _ _ h12 rfl).trans ?_
    rw [edgeLoop_hollowTriangle,
      hollowTriangleZPowersRep_of_winding_one U _ hollowTriangleWinding_edgeClass_one_two]
    rfl
  · refine (twistedBoundary_edge_target _ _ _ (by decide : (0 : Fin 3) < 2) _ _ h02 rfl).trans ?_
    rw [edgeLoop_hollowTriangle, hollowTriangleEdgeClass_zero_left, map_one]
    rfl
  · exact twistedBoundary_apply_of_not_subset _ _ _ 0 _ _
      (show ¬ (hollowTriangleVertexSimplex 2).1 ⊆ (hollowTriangleEdgeSimplex 2).1 by decide)

end TriangulationB

namespace AbstractSimplicialComplex

/-- The numbers of basis vectors of the twisted chain complex of the boundary of a triangle with
coefficients of rank `k`, by dimension: `3 k, 3 k, 0, 0, …`, written as `k + (k + k)`. -/
abbrev hollowTriangleRankOf (k : ℕ) : ℕ → ℕ
  | 0 => k + (k + k)
  | 1 => k + (k + k)
  | _ + 2 => 0

/-- The pairs of one of three simplices and a coefficient index, as three blocks of coefficient
indices. -/
def threeBlocks (k : ℕ) : Fin 3 × Fin k ≃ Fin k ⊕ (Fin k ⊕ Fin k) where
  toFun p := ![Sum.inl p.2, Sum.inr (Sum.inl p.2), Sum.inr (Sum.inr p.2)] p.1
  invFun := Sum.elim (fun i => (0, i)) (Sum.elim (fun i => (1, i)) (fun i => (2, i)))
  left_inv := by
    rintro ⟨p, i⟩
    fin_cases p <;> rfl
  right_inv := by
    rintro (i | i | i) <;> rfl

/-- The three blocks of coefficient indices in a row. -/
def threeBlocksFin (k : ℕ) : Fin k ⊕ (Fin k ⊕ Fin k) ≃ Fin (k + (k + k)) :=
  (Equiv.sumCongr (Equiv.refl (Fin k)) finSumFinEquiv).trans finSumFinEquiv

/-- An order of the basis of the twisted chain complex of the boundary of a triangle with
coefficients of rank `k`: the vertices `0, 1, 2`, each with its `k` coefficient vectors, and
the edges opposite to the vertices `1, 0, 2`, each with its `k` coefficient vectors. -/
noncomputable def hollowTriangleOrderOf (k : ℕ) :
    ∀ n, hollowTriangle.toTriangulationB.Simplex n × Fin k ≃ Fin (hollowTriangleRankOf k n)
  | 0 => (Equiv.prodCongr hollowTriangleVertexEquiv (Equiv.refl (Fin k))).trans
      ((threeBlocks k).trans (threeBlocksFin k))
  | 1 => (Equiv.prodCongr (hollowTriangleEdgeEquiv.trans (Equiv.swap 0 1))
      (Equiv.refl (Fin k))).trans ((threeBlocks k).trans (threeBlocksFin k))
  | _ + 2 => (Equiv.equivOfIsEmpty _ (Fin 0) : _ ≃ Fin 0)

end AbstractSimplicialComplex

namespace TriangulationB

open AbstractSimplicialComplex

/-- The twisted boundary matrix of the boundary of a triangle from edges to vertices, for the
representation by the powers of `U`, in the order `hollowTriangleOrderOf`: a matrix of three
by three blocks. -/
theorem submatrix_twistedBoundary_hollowTriangle_zpowers {F : Type*} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F) :
    (hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleZPowersRep U)
      hollowTriangleSection 0).submatrix
        (hollowTriangleOrderOf k 0).symm (hollowTriangleOrderOf k 1).symm =
      (Matrix.fromBlocks (-1 : Matrix (Fin k) (Fin k) F)
        (Matrix.fromCols (0 : Matrix (Fin k) (Fin k) F) (-1 : Matrix (Fin k) (Fin k) F))
        (Matrix.fromRows (0 : Matrix (Fin k) (Fin k) F) (1 : Matrix (Fin k) (Fin k) F))
        (Matrix.fromBlocks (-1 : Matrix (Fin k) (Fin k) F) 1
          (U : Matrix (Fin k) (Fin k) F) 0)).submatrix
        (threeBlocksFin k).symm (threeBlocksFin k).symm := by
  ext x y
  obtain ⟨x', rfl⟩ := (threeBlocksFin k).surjective x
  obtain ⟨y', rfl⟩ := (threeBlocksFin k).surjective y
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  have hr : (hollowTriangleOrderOf k 0).symm (threeBlocksFin k x') =
      (hollowTriangleVertexSimplex ((threeBlocks k).symm x').1, ((threeBlocks k).symm x').2) := by
    change (Equiv.prodCongr hollowTriangleVertexEquiv (Equiv.refl (Fin k))).symm
      ((threeBlocks k).symm ((threeBlocksFin k).symm (threeBlocksFin k x'))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hc : (hollowTriangleOrderOf k 1).symm (threeBlocksFin k y') =
      (hollowTriangleEdgeSimplex (Equiv.swap 0 1 ((threeBlocks k).symm y').1),
        ((threeBlocks k).symm y').2) := by
    change (Equiv.prodCongr (hollowTriangleEdgeEquiv.trans (Equiv.swap 0 1))
      (Equiv.refl (Fin k))).symm
      ((threeBlocks k).symm ((threeBlocksFin k).symm (threeBlocksFin k y'))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hr, hc, twistedBoundary_hollowTriangle_zpowers_apply]
  rcases x' with i | i | i <;> rcases y' with j | j | j <;> rfl

/-- The torsion of the boundary of a triangle for the representation in which the loop running
once around acts by the invertible matrix `U`, the lifts along the two edges at the vertex `0`
and the order `hollowTriangleOrderOf`: the inverse of `det (U - 1)`. -/
theorem twistedTorsion_hollowTriangle_zpowers_orderOf {F : Type*} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F) :
    hollowTriangle.toTriangulationB.twistedTorsion (hollowTriangleZPowersRep U)
      hollowTriangleSection (hollowTriangleOrderOf k) =
      ((U : Matrix (Fin k) (Fin k) F) - 1).det⁻¹ := by
  have hdet : ((hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleZPowersRep U)
      hollowTriangleSection 0).submatrix (hollowTriangleOrderOf k 0).symm
        (fun j => (hollowTriangleOrderOf k 1).symm (Fin.cast rfl j))).det =
      ((U : Matrix (Fin k) (Fin k) F) - 1).det := by
    have h := congrArg Matrix.det (submatrix_twistedBoundary_hollowTriangle_zpowers U)
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_neg_one_circle] at h
    exact h
  rw [twistedTorsion_eq_inv_det _ _ _ (hollowTriangleOrderOf k)
      (fun i hi => match i, hi with
        | i + 2, _ => rfl) rfl,
    hdet]

/-- **The torsion of a circle in any rank.**  For the boundary of a triangle, the
representation in which the loop running once around acts by the invertible matrix `U`, the
lifts along the two edges at the vertex `0` and any order of the basis, the torsion is
`± (det (1 - U))⁻¹`; it is `0` when `1` is an eigenvalue of `U`. -/
theorem twistedTorsion_hollowTriangle_zpowers {F : Type*} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F) {N : ℕ → ℕ}
    (e : ∀ n, hollowTriangle.toTriangulationB.Simplex n × Fin k ≃ Fin (N n)) :
    hollowTriangle.toTriangulationB.twistedTorsion (hollowTriangleZPowersRep U)
        hollowTriangleSection e = (1 - (U : Matrix (Fin k) (Fin k) F)).det⁻¹ ∨
      hollowTriangle.toTriangulationB.twistedTorsion (hollowTriangleZPowersRep U)
        hollowTriangleSection e = -(1 - (U : Matrix (Fin k) (Fin k) F)).det⁻¹ := by
  have h0 := twistedTorsion_hollowTriangle_zpowers_orderOf U
  have hneg : ((U : Matrix (Fin k) (Fin k) F) - 1).det =
      (-1 : F) ^ k * (1 - (U : Matrix (Fin k) (Fin k) F)).det := by
    rw [← neg_sub, Matrix.det_neg, Fintype.card_fin]
  rw [hneg, mul_inv, ← inv_pow, inv_neg_one] at h0
  have hre := hollowTriangle.toTriangulationB.twistedTorsion_reorder (hollowTriangleZPowersRep U)
    hollowTriangleSection (hollowTriangleOrderOf k) e
  rw [h0] at hre
  rcases neg_one_pow_eq_or F k with hk | hk <;> rw [hk] at hre
  · rw [one_mul] at hre
    exact hre
  · rw [neg_one_mul, neg_neg] at hre
    exact hre.symm

end TriangulationB
