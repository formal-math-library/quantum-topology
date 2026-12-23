/-
The equations for adjoining a column, from the exchange rules of two arrows.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Columns

/-!
# The equations for adjoining a column

For edge pairs `x`, `d` and `X`, `D` at one vertex in braided position and `Y = 1 + c X D`, the
row `d Y` and the column `x` satisfy the equations that make the joined matrices an edge pair.

* `QuantumGroup.QuiverFrobenius.isColumnPair_of_crosses`: the statement.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}

omit [Algebra k B] in
theorem swap_mul {a b c d e f : Type*} [Fintype c] [Fintype d] (Z : Matrix (a × b) (c × d) B)
    (W : Matrix (c × d) (e × f) B) :
    (Z * W).submatrix Prod.swap Prod.swap =
      Z.submatrix Prod.swap Prod.swap * W.submatrix Prod.swap Prod.swap :=
  (submatrix_mul_equiv Z W _ (Equiv.prodComm d c) _).symm

theorem swap_rMat21 :
    (rMat21 q N : Matrix _ _ B).submatrix Prod.swap Prod.swap = rMat q N := by
  ext x y
  simp

theorem flipMat_mul (Y : Matrix (Fin N) (Fin N) B) :
    flipMat B N 1 * legTwo 1 Y =
      (Matrix.of fun p r => Y p.1 r.2 : Matrix (Fin N × Fin 1) (Fin 1 × Fin N) B) := by
  ext ⟨i, z⟩ ⟨z', j⟩
  obtain rfl := Fin.eq_zero z
  obtain rfl := Fin.eq_zero z'
  simp [Matrix.mul_apply, Fintype.sum_prod_type, flipMat, kroneckerMap_apply]

/-- **Two edge pairs at one vertex in braided position give the equations of a column.** -/
theorem isColumnPair_of_crosses {x : Matrix (Fin N) (Fin 1) B} {d : Matrix (Fin 1) (Fin N) B}
    {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}
    {Y : Matrix (Fin N) (Fin N) B} (hY : Y = 1 + ((q : k) - (↑q⁻¹ : k)) • (X * D))
    (hxd : IsEdgePair q x d) (hXD : IsEdgePair q X D)
    (hxX : (rMat q N : Matrix _ _ B) * legTwo N X * legOne x M = legOne x N * legTwo 1 X)
    (hxD : legTwo N D * (rMat q⁻¹ N : Matrix _ _ B) * legOne x N = legOne x M * legTwo 1 D)
    (hdX : legTwo 1 X * legOne d M = legOne d N * (rMat q N : Matrix _ _ B) * legTwo N X)
    (hdD : legTwo 1 D * legOne d N = legOne d M * legTwo N D * (rMat q⁻¹ N : Matrix _ _ B))
    (hYX : legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N X = (rMat q N : Matrix _ _ B) * legTwo N X * legOne Y M)
    (hYD : legOne Y M * legTwo N D =
      legTwo N D * (rMat q⁻¹ N : Matrix _ _ B) * legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B))
    (hYY : (rMat q⁻¹ N : Matrix _ _ B) * legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N Y =
      legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B)) :
    IsColumnPair q x (d * Y) X D := by
  set c : k := (q : k) - (↑q⁻¹ : k) with hc
  have hYN : ∀ n, legTwo n Y = 1 + c • (legTwo n X * legTwo n D) := fun n => by
    rw [hY, one_kronecker_mul, legTwo, kronecker_add, one_kronecker_one, kronecker_smul]
  have hw₂ : ∀ n, legTwo n (d * Y) = legTwo n d * legTwo n Y := fun n =>
    (one_kronecker_mul d Y).symm
  have hw₁ : ∀ n, legOne (d * Y) n = legOne d n * legOne Y n := fun n =>
    (kronecker_one_mul d Y).symm
  have hYx : (rMat q N : Matrix _ _ B) * legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne x N = legOne x N * legTwo 1 Y := by
    have e : (rMat q N : Matrix _ _ B) * legTwo N X * (legTwo N D * (rMat q⁻¹ N * legOne x N)) =
        legOne x N * (legTwo 1 X * legTwo 1 D) := by
      rw [← Matrix.mul_assoc (legTwo N D), hxD, ← Matrix.mul_assoc _ (legOne x M), hxX,
        Matrix.mul_assoc]
    rw [hYN, hYN, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, rMat_mul_inv, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_smul, ← e]
    simp only [Matrix.mul_assoc]
  have hYd : legTwo 1 Y * legOne d N = legOne d N * (rMat q N : Matrix _ _ B) * legTwo N Y * rMat q⁻¹ N := by
    have e : legTwo 1 X * legTwo 1 D * legOne d N =
        legOne d N * (rMat q N : Matrix _ _ B) * (legTwo N X * legTwo N D) * rMat q⁻¹ N := by
      rw [Matrix.mul_assoc, hdD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hdX]
      simp only [Matrix.mul_assoc]
    rw [hYN, hYN, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc (legOne d N),
      rMat_mul_inv, Matrix.mul_one, e]
  have hYd' : legOne Y 1 * legTwo N d =
      legTwo N d * (rMat21 q N : Matrix _ _ B) * legOne Y N * rMat21 q⁻¹ N := by
    have e := congrArg (fun Z => Z.submatrix Prod.swap Prod.swap) hYd
    simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] using e
  have hdX' : legOne X 1 * legTwo M d = legTwo N d * (rMat21 q N : Matrix _ _ B) * legOne X N := by
    have e := congrArg (fun Z => Z.submatrix Prod.swap Prod.swap) hdX
    simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] using e
  have hYX' : legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne X N = (rMat21 q N : Matrix _ _ B) * legOne X N * legTwo M Y := by
    have e := congrArg (fun Z => Z.submatrix Prod.swap Prod.swap) hYX
    simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
      swap_rMat21] using e
  have hYY' : (rMat q N : Matrix _ _ B) * legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne Y N =
      legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N Y * rMat21 q N := by
    calc (rMat q N : Matrix _ _ B) * legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne Y N
        = (rMat q N : Matrix _ _ B) * (legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B)) * rMat21 q N := by
          simp only [Matrix.mul_assoc, rMat21_inv_mul, Matrix.mul_one]
      _ = _ := by
          rw [← hYY]
          simp only [← Matrix.mul_assoc, rMat_mul_inv, Matrix.one_mul]
  refine ⟨hXD, hxd.xx, ?_, ?_, hxX, hxD, ?_, ?_⟩
  · rw [hw₂ 1, hw₁ N, hw₁ 1, hw₂ N]
    calc (rMat q 1 : Matrix _ _ B) * (legTwo 1 d * legTwo 1 Y) * (legOne d N * legOne Y N)
        = (rMat q 1 : Matrix _ _ B) * legTwo 1 d * (legTwo 1 Y * legOne d N) * legOne Y N := by
          simp only [Matrix.mul_assoc]
      _ = (rMat q 1 : Matrix _ _ B) * legTwo 1 d * legOne d N *
            (rMat q N * legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne Y N) := by
          rw [hYd]
          simp only [Matrix.mul_assoc]
      _ = legOne d 1 * (legTwo N d * (rMat21 q N : Matrix _ _ B) * legOne Y N * (rMat21 q⁻¹ N : Matrix _ _ B)) *
            legTwo N Y * rMat21 q N := by
          rw [hxd.dd, hYY']
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← hYd']
          simp only [Matrix.mul_assoc]
  · rw [hw₂ N, hw₂ 1, ← hc, ← hY, ← flipMat_mul, ← Matrix.mul_assoc _ (legTwo 1 d),
      ← Matrix.add_mul, ← hxd.dx]
    calc legTwo N d * legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne x N
        = legTwo N d * (rMat q⁻¹ N : Matrix _ _ B) * (rMat q N * legTwo N Y * (rMat q⁻¹ N : Matrix _ _ B) * legOne x N) := by
          simp only [← Matrix.mul_assoc, Matrix.mul_assoc (legTwo N d) (rMat q⁻¹ N) (rMat q N),
            rMat_inv_mul, Matrix.mul_one]
      _ = _ := by
          rw [hYx]
          simp only [Matrix.mul_assoc]
  · rw [hw₂ N, hw₂ M, ← Matrix.mul_assoc (legOne X 1), hdX', Matrix.mul_assoc (legTwo N d),
      Matrix.mul_assoc (legTwo N d), hYX']
    simp only [Matrix.mul_assoc]
  · rw [hw₁ N, hw₁ M, ← Matrix.mul_assoc, hdD, Matrix.mul_assoc (legOne d M) (legOne Y M), hYD]
    simp only [Matrix.mul_assoc, rMat21_inv_mul, Matrix.mul_one]

end QuantumGroup.QuiverFrobenius
