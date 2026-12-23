/-
Planes crossed by the two matrices of a loop.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCentre

/-!
# A plane and the two matrices of a loop

Let the matrices `A`, `D` of a loop cross the plane `z` with the sign `+`.  Then `z D` and
`z D A⁻¹` are planes crossed with the sign `-` by `A` and by `D` respectively, and
`z D A⁻¹ D⁻¹` is a plane crossed with the sign `+` by `A`.

* `ShortProofs.QuiverMoment.isPlane_mul_of_cross_true`, `isPlane_mul_inv`: the planes.
* `ShortProofs.QuiverMoment.loop_cross_left`, `loop_cross_right`, `loop_cross_left'`: the crossings.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace ShortProofs.QuiverMoment

open QuantumGroup QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N : ℕ}

section Cross

variable {z : Matrix (Fin 1) (Fin N) B} {A A' : Matrix (Fin N) (Fin N) B}

/-- The cross relation of sign `+`, with the factors associated to the right. -/
theorem cross_true_iff :
    IsCross q true z A ↔ legOne A 1 * legTwo N z =
      legTwo N z * ((rMat q⁻¹ N : Matrix _ _ B) * (legOne A N * rMat q N)) := by
  simp only [IsCross, crossR, Matrix.mul_assoc]

/-- The cross relation of sign `-`, with the factors associated to the right. -/
theorem cross_false_iff :
    IsCross q false z A ↔ legOne A 1 * legTwo N z =
      legTwo N z * ((rMat21 q N : Matrix _ _ B) * (legOne A N * rMat q N)) := by
  simp only [IsCross, crossR, Matrix.mul_assoc]
  exact Iff.rfl

/-- The R-matrix cancels on the right of its inverse. -/
theorem rMat_mul_inv_cancel {n : Type*} (Z : Matrix (Fin N × Fin N) n B) :
    (rMat q N : Matrix _ _ B) * ((rMat q⁻¹ N : Matrix _ _ B) * Z) = Z := by
  rw [← Matrix.mul_assoc, rMat_mul_inv, Matrix.one_mul]

/-- The inverse R-matrix cancels on the left of the R-matrix. -/
theorem rMat_inv_mul_cancel {n : Type*} (Z : Matrix (Fin N × Fin N) n B) :
    (rMat q⁻¹ N : Matrix _ _ B) * ((rMat q N : Matrix _ _ B) * Z) = Z := by
  rw [← Matrix.mul_assoc, rMat_inv_mul, Matrix.one_mul]

/-- Inverse matrices on the first leg cancel. -/
theorem legOne_cancel (h : A * A' = 1) {m : ℕ} {n : Type*} (Z : Matrix (Fin N × Fin m) n B) :
    legOne A m * (legOne A' m * Z) = Z := by
  rw [← Matrix.mul_assoc, kronecker_one_mul, h, one_kronecker_one, Matrix.one_mul]

/-- Inverse matrices on the second leg cancel. -/
theorem legTwo_cancel (h : A * A' = 1) {m : ℕ} {n : Type*} (Z : Matrix (Fin m × Fin N) n B) :
    legTwo m A * (legTwo m A' * Z) = Z := by
  rw [← Matrix.mul_assoc, one_kronecker_mul, h, one_kronecker_one, Matrix.one_mul]

/-- A plane times a matrix crossing it with the sign `+` is a plane. -/
theorem isPlane_mul_of_cross_true (hz : IsPlane q z) (hA : IsReflection q A)
    (hc : IsCross q true z A) : IsPlane q (z * A) := by
  rw [cross_true_iff] at hc
  have hc' : legTwo 1 A * legOne z N = legOne z N *
      ((rMat21 q⁻¹ N : Matrix _ _ B) * (legTwo N A * rMat21 q N)) := by
    have e := congrArg (fun X => X.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) hc
    simp only [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _, Equiv.coe_prodComm,
      kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] at e
    exact e
  have hsw := hA.swap
  rw [isPlane_iff_exchange] at hz ⊢
  simp only [Matrix.mul_assoc] at hsw hz
  simp only [legOne, legTwo, ← kronecker_one_mul, ← one_kronecker_mul, Matrix.mul_assoc]
  rw [reassoc hc', reassoc hc]
  simp only [Matrix.mul_assoc]
  rw [reassoc₃ ((Matrix.mul_assoc _ _ _).trans hz |>.trans (Matrix.mul_assoc _ _ _).symm),
    ← Matrix.mul_assoc (rMat21 q N : Matrix _ _ B) (rMat21 q⁻¹ N), rMat21_mul_inv, Matrix.one_mul,
    ← hsw, rMat_inv_mul_cancel]

/-- A plane divided by a matrix crossing it with the sign `-` is crossed in the same way. -/
theorem cross_false_mul_inv (hA : IsReflection q A) (hc : IsCross q false z A) (h₁ : A * A' = 1)
    (h₂ : A' * A = 1) : IsCross q false (z * A') A := by
  rw [cross_false_iff] at hc ⊢
  simp only [IsReflection, Matrix.mul_assoc] at hA
  have e := congrArg (fun Z => legTwo N A' * (Z * legTwo N A')) hA
  simp only [Matrix.mul_assoc] at e
  rw [one_kronecker_mul A A', h₁, one_kronecker_one, Matrix.mul_one, legTwo_cancel h₂] at e
  simp only [legTwo, ← one_kronecker_mul, Matrix.mul_assoc]
  rw [reassoc hc, e]
  simp only [Matrix.mul_assoc]

/-- A plane divided by a matrix crossing it with the sign `-` is a plane. -/
theorem isPlane_mul_inv (hz : IsPlane q z) (hA : IsReflection q A) (hc : IsCross q false z A)
    (h₁ : A * A' = 1) (h₂ : A' * A = 1) : IsPlane q (z * A') := by
  have hc' := cross_false_mul_inv hA hc h₁ h₂
  rw [cross_false_iff] at hc'
  have hw : z * A' * A = z := by rw [Matrix.mul_assoc, h₂, Matrix.mul_one]
  generalize z * A' = w at hc' hw ⊢
  subst hw
  have hc2 : legTwo 1 A * legOne w N = legOne w N *
      ((rMat q N : Matrix _ _ B) * (legTwo N A * rMat21 q N)) := by
    have e := congrArg (fun X => X.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) hc'
    simp only [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _, Equiv.coe_prodComm,
      kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] at e
    exact e
  have hsw := hA.swap
  rw [isPlane_iff_exchange] at hz ⊢
  simp only [legOne, legTwo, ← kronecker_one_mul, ← one_kronecker_mul, Matrix.mul_assoc] at hz hsw ⊢
  rw [reassoc hc2, reassoc hc'] at hz
  simp only [Matrix.mul_assoc] at hz
  rw [← hsw] at hz
  have e := congrArg (fun Z => Z * (legOne A' N * ((rMat21 q⁻¹ N : Matrix _ _ B) *
    (legTwo N A' * (rMat q⁻¹ N : Matrix _ _ B))))) hz
  simp only [Matrix.mul_assoc] at e
  rw [legOne_cancel h₁, ← Matrix.mul_assoc (rMat21 q N : Matrix _ _ B) (rMat21 q⁻¹ N),
    rMat21_mul_inv, Matrix.one_mul, legTwo_cancel h₁, rMat_mul_inv, Matrix.mul_one,
    Matrix.mul_one] at e
  exact e

end Cross

section Loop

variable {z : Matrix (Fin 1) (Fin N) B} {A A' D D' : Matrix (Fin N) (Fin N) B}
  (h : IsLoopPair q A D)
include h

/-- The swapped relation between the matrices of a loop. -/
theorem loop_da_swap :
    legOne A N * ((rMat q N : Matrix _ _ B) * legTwo N D) =
      (rMat q N : Matrix _ _ B) * (legTwo N D *
        ((rMat21 q N : Matrix _ _ B) * (legOne A N * rMat q N))) := by
  have e := congrArg (fun X => X.submatrix Prod.swap Prod.swap) h.da
  simp only [← Equiv.coe_prodComm, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _] at e
  simp only [Equiv.coe_prodComm, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
    Matrix.submatrix_submatrix, Prod.swap_swap_eq, Matrix.submatrix_id_id, Matrix.mul_assoc] at e
  have e' := congrArg (fun Z => Z * (rMat q N : Matrix _ _ B)) e.symm
  simp only [Matrix.mul_assoc, rMat_inv_mul, Matrix.mul_one] at e'
  exact e'

/-- `A` crosses `z D` with the sign `-`. -/
theorem loop_cross_left (hA : IsCross q true z A) : IsCross q false (z * D) A := by
  rw [cross_true_iff] at hA
  rw [cross_false_iff]
  simp only [legTwo, ← one_kronecker_mul, Matrix.mul_assoc]
  rw [reassoc hA]
  simp only [Matrix.mul_assoc]
  rw [loop_da_swap h, rMat_inv_mul_cancel]

/-- `D` crosses `z D A⁻¹` with the sign `-`. -/
theorem loop_cross_right (hD : IsCross q true z D) (h₁ : A * A' = 1) (h₂ : A' * A = 1) :
    IsCross q false (z * D * A') D := by
  rw [cross_true_iff] at hD
  rw [cross_false_iff]
  have hsw := QuiverFrobenius.IsReflection.swap h.dd
  have hda := h.da
  simp only [Matrix.mul_assoc] at hsw hda
  have e₁ : legTwo N A' * ((rMat21 q N : Matrix _ _ B) * (legOne D N * rMat q N)) =
      (rMat21 q N : Matrix _ _ B) * (legOne D N * ((rMat21 q⁻¹ N : Matrix _ _ B) *
        legTwo N A')) := by
    have e := congrArg (fun Z => legTwo N A' * (Z * legTwo N A')) hda
    simp only [Matrix.mul_assoc] at e
    rw [one_kronecker_mul A A', h₁, one_kronecker_one, Matrix.mul_one, legTwo_cancel h₂] at e
    exact e
  have e₂ : legTwo N D * ((rMat21 q N : Matrix _ _ B) * (legOne D N *
      ((rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N A'))) =
      (rMat q⁻¹ N : Matrix _ _ B) * (legOne D N * ((rMat q N : Matrix _ _ B) * (legTwo N D *
        legTwo N A'))) := by
    have e := congrArg (fun Z => (rMat q⁻¹ N : Matrix _ _ B) *
      (Z * ((rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N A'))) hsw
    simp only [Matrix.mul_assoc, rMat_inv_mul_cancel] at e
    rw [← Matrix.mul_assoc (rMat21 q N : Matrix _ _ B) (rMat21 q⁻¹ N), rMat21_mul_inv,
      Matrix.one_mul] at e
    exact e
  simp only [legTwo, ← one_kronecker_mul, Matrix.mul_assoc] at e₁ e₂ ⊢
  rw [reassoc hD, e₁, e₂]
  simp only [Matrix.mul_assoc]

/-- `A` crosses `z D⁻¹` with the sign `+` if it crosses `z` with the sign `-`. -/
theorem loop_cross_left' (hA : IsCross q false z A) (h₁ : D * D' = 1) (h₂ : D' * D = 1) :
    IsCross q true (z * D') A := by
  rw [cross_false_iff] at hA
  rw [cross_true_iff]
  have e := congrArg (fun Z => legTwo N D' * ((rMat q⁻¹ N : Matrix _ _ B) * (Z * legTwo N D')))
    (loop_da_swap h)
  simp only [Matrix.mul_assoc, rMat_inv_mul_cancel] at e
  rw [one_kronecker_mul D D', h₁, one_kronecker_one, Matrix.mul_one, legTwo_cancel h₂] at e
  simp only [legTwo, ← one_kronecker_mul, Matrix.mul_assoc] at e ⊢
  rw [reassoc hA, e]
  simp only [Matrix.mul_assoc]

end Loop

end ShortProofs.QuiverMoment

end
