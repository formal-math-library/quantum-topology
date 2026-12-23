/-
Null vectors and axes in the adjoint representation of `SL(2, ℂ)`.
-/
import Canon.Torsion.Adjoint

/-!
# Null vectors of the adjoint representation

A lift `u : ℂ²` of a point of the sphere at infinity gives the null vector `nullVec u` of
`sl(2, ℂ)` in the coordinates of `Hyperbolic.adjointMatrixHom`, the infinitesimal parabolic that
fixes the point.  Two lifts give the semisimple vector `axisVec u v` of the geodesic between the
points.  This file has the algebra of these vectors: equivariance, the determinants of the
frames that they form, the expansion of an axis in the frame of an ideal triangle, and the linear
relation between the four null vectors of an ideal tetrahedron.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace SpineCalculus

/-- The determinant of two vectors of `ℂ²`. -/
def brk (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

/-- The null vector of `sl(2, ℂ)` fixing a point of the sphere at infinity, at a lift of the
point. -/
def nullVec (u : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![u 0 ^ 2, -(u 0 * u 1), -u 1 ^ 2]

/-- The semisimple vector of `sl(2, ℂ)` fixing two points of the sphere at infinity. -/
def axisVec (u v : Fin 2 → ℂ) : Fin 3 → ℂ :=
  (brk u v)⁻¹ • ![2 * u 0 * v 0, -(u 0 * v 1 + u 1 * v 0), -2 * u 1 * v 1]

/-- The side from `v` to `w` of the truncation triangle at `u`, in horospherical coordinates. -/
def sideVec (u v w : Fin 2 → ℂ) : ℂ :=
  brk v w / (brk u v * brk u w)

variable (u v w x : Fin 2 → ℂ) (g : SL(2, ℂ))

/-- The determinant of two vectors changes sign when they are exchanged. -/
theorem brk_swap : brk u v = -brk v u := by
  simp only [brk]; ring

/-- The determinant of two vectors changes sign with the first. -/
@[simp] theorem brk_neg_left : brk (-u) v = -brk u v := by
  simp only [brk, Pi.neg_apply]; ring

/-- The determinant of two vectors changes sign with the second. -/
@[simp] theorem brk_neg_right : brk u (-v) = -brk u v := by
  simp only [brk, Pi.neg_apply]; ring

/-- Vectors with non-zero determinant are non-zero. -/
theorem ne_zero_of_brk_ne_zero {u v : Fin 2 → ℂ} (h : brk u v ≠ 0) : u ≠ 0 := by
  rintro rfl
  simp [brk] at h

/-- `SL(2, ℂ)` preserves determinants of pairs of vectors. -/
theorem brk_mulVec :
    brk ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) =
      brk u v := by
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [det_fin_two] at this
  simp only [brk, mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hg

/-- The null vector does not see the sign of the lift. -/
@[simp] theorem nullVec_neg : nullVec (-u) = nullVec u := by
  simp [nullVec]

/-- The null vector of a non-zero lift is non-zero. -/
theorem nullVec_ne_zero {u : Fin 2 → ℂ} (h : u ≠ 0) : nullVec u ≠ 0 := by
  intro h0
  have h1 : u 0 = 0 := by simpa [nullVec] using congrFun h0 0
  have h2 : u 1 = 0 := by simpa [nullVec] using congrFun h0 2
  exact h (funext (Fin.forall_fin_two.2 ⟨h1, h2⟩))

/-- The null vector is equivariant. -/
theorem adjointMatrixHom_mulVec_nullVec :
    Hyperbolic.adjointMatrixHom g *ᵥ nullVec u =
      nullVec ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) := by
  ext i
  fin_cases i <;>
    simp [Hyperbolic.adjointMatrixHom, nullVec, mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two] <;> ring

/-- The axis is equivariant. -/
theorem adjointMatrixHom_mulVec_axisVec :
    Hyperbolic.adjointMatrixHom g *ᵥ axisVec u v =
      axisVec ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
  simp only [axisVec, brk_mulVec, mulVec_smul]
  congr 1
  ext i
  fin_cases i <;>
    simp [Hyperbolic.adjointMatrixHom, mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two] <;> ring

/-- The axis changes sign when the two points are exchanged. -/
theorem axisVec_swap : axisVec v u = -axisVec u v := by
  simp only [axisVec, brk_swap v u, inv_neg, neg_smul]
  congr 2
  ext i
  fin_cases i <;> simp <;> ring

/-- The axis does not see the sign of the first lift. -/
@[simp] theorem axisVec_neg_left : axisVec (-u) v = axisVec u v := by
  simp only [axisVec, brk_neg_left, inv_neg, neg_smul, ← smul_neg]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

/-- The axis does not see the sign of the second lift. -/
@[simp] theorem axisVec_neg_right : axisVec u (-v) = axisVec u v := by
  rw [axisVec_swap (-v), axisVec_neg_left, ← axisVec_swap]

/-- The determinant of three null vectors. -/
theorem det_nullVec :
    Matrix.det (Matrix.of ![nullVec u, nullVec v, nullVec w]) = -(brk u v * brk v w * brk w u) := by
  simp only [det_fin_three, of_apply, nullVec, brk, cons_val_zero, cons_val_one, cons_val]
  ring

/-- The determinant of the frame of two null vectors and their axis. -/
theorem det_nullVec_axisVec (h : brk u v ≠ 0) :
    Matrix.det (Matrix.of ![nullVec u, nullVec v, axisVec u v]) = -brk u v ^ 2 := by
  have e : Matrix.of ![nullVec u, nullVec v, axisVec u v] =
      (Matrix.of ![nullVec u, nullVec v,
        ![2 * u 0 * v 0, -(u 0 * v 1 + u 1 * v 0), -2 * u 1 * v 1]]).updateRow 2
        ((brk u v)⁻¹ • ![2 * u 0 * v 0, -(u 0 * v 1 + u 1 * v 0), -2 * u 1 * v 1]) := by
    ext i j
    fin_cases i <;> simp [axisVec, updateRow_apply]
  have e' : Matrix.det (Matrix.of ![nullVec u, nullVec v,
      ![2 * u 0 * v 0, -(u 0 * v 1 + u 1 * v 0), -2 * u 1 * v 1]]) = -brk u v ^ 3 := by
    simp only [det_fin_three, nullVec, brk, of_apply, cons_val_zero, cons_val_one, cons_val]
    ring
  have e2 : (Matrix.of ![nullVec u, nullVec v,
      ![2 * u 0 * v 0, -(u 0 * v 1 + u 1 * v 0), -2 * u 1 * v 1]]).updateRow 2
      ![2 * u 0 * v 0, -(u 0 * v 1 + u 1 * v 0), -2 * u 1 * v 1] = Matrix.of ![nullVec u,
        nullVec v, ![2 * u 0 * v 0, -(u 0 * v 1 + u 1 * v 0), -2 * u 1 * v 1]] := by
    ext i j
    fin_cases i <;> simp [updateRow_apply]
  rw [e, det_updateRow_smul, e2, e']
  field_simp

/-- Plücker's relation. -/
theorem brk_plucker : brk u v * brk w x + brk u w * brk x v + brk u x * brk v w = 0 := by
  simp only [brk]; ring

/-- Exchanging the ends of a side reverses it. -/
theorem sideVec_swap : sideVec u w v = -sideVec u v w := by
  simp only [sideVec, brk_swap w v, mul_comm (brk u w) (brk u v)]
  ring

/-- A side vector does not see the sign of the lift of its vertex. -/
@[simp] theorem sideVec_neg_apex : sideVec (-u) v w = sideVec u v w := by
  simp [sideVec]

/-- A side vector does not see the sign of the lift of its start. -/
@[simp] theorem sideVec_neg_left : sideVec u (-v) w = sideVec u v w := by
  simp [sideVec, neg_div_neg_eq]

/-- A side vector does not see the sign of the lift of its end. -/
@[simp] theorem sideVec_neg_right : sideVec u v (-w) = sideVec u v w := by
  simp [sideVec, neg_div_neg_eq]

/-- Side vectors are invariant under `SL(2, ℂ)`. -/
theorem sideVec_mulVec :
    sideVec ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) = sideVec u v w := by
  simp only [sideVec, brk_mulVec]

variable {u v w x}

/-- The sides of a truncation triangle add up. -/
theorem sideVec_add (hv : brk u v ≠ 0) (hx : brk u x ≠ 0) (hw : brk u w ≠ 0) :
    sideVec u v x + sideVec u x w = sideVec u v w := by
  simp only [sideVec]
  field_simp
  linear_combination brk_plucker u v x w - brk u x * brk_swap w v

/-- The expansion of an axis in the frame of an ideal triangle through its two points. -/
theorem axisVec_eq_expansion (huv : brk u v ≠ 0) (huw : brk u w ≠ 0) (hvw : brk v w ≠ 0) :
    axisVec u v = sideVec u v w • nullVec u - sideVec v u w • nullVec v -
      sideVec w u v • nullVec w := by
  simp only [sideVec, axisVec, brk_swap v u, brk_swap w u, brk_swap w v]
  ext i
  fin_cases i <;>
    simp [nullVec] <;> field_simp <;> simp only [brk] <;> ring

/-- The coefficient of one point in the linear relation between four null vectors. -/
def lagrangeCoeff (p : Fin 4 → Fin 2 → ℂ) (a : Fin 4) : ℂ :=
  (∏ b ∈ Finset.univ.erase a, brk (p a) (p b))⁻¹

/-- The coefficient at a point, for an ordering of the four points. -/
theorem lagrangeCoeff_perm (p : Fin 4 → Fin 2 → ℂ) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    lagrangeCoeff p (π i) = lagrangeCoeff (p ∘ π) i := by
  unfold lagrangeCoeff
  congr 1
  rw [← Finset.map_univ_equiv π, ← π.toEmbedding_apply i, ← Finset.map_erase, Finset.prod_map]
  simp

/-- The four null vectors of an ideal tetrahedron satisfy Lagrange's relation. -/
theorem sum_lagrangeCoeff_smul_nullVec (p : Fin 4 → Fin 2 → ℂ)
    (h : ∀ a b, a ≠ b → brk (p a) (p b) ≠ 0) :
    ∑ a, lagrangeCoeff p a • nullVec (p a) = 0 := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  simp only [Fin.sum_univ_four, lagrangeCoeff, e0, e1, e2, e3, Finset.prod_insert,
    Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.prod_singleton, brk_swap (p 1) (p 0), brk_swap (p 2) (p 0), brk_swap (p 3) (p 0),
    brk_swap (p 2) (p 1), brk_swap (p 3) (p 1), brk_swap (p 3) (p 2)]
  ext i
  fin_cases i <;>
    simp [nullVec] <;> field_simp <;> simp only [brk] <;> ring

end SpineCalculus

end
