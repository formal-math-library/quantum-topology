/-
Coordinate formulas for the action of the generators of quantum `sl₂` on tensor products of weight
modules.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Canon.QuantumSl2.Tensor

/-!
# The generators of quantum `sl₂` on vectors of a tensor product

Vectors of a weight module are coordinate vectors in its weight basis, and a matrix acts on them
by `Matrix.mulVec`.  This file computes the action of `E`, `F` and `K` on a tensor product in
these coordinates, in particular for a tensor product with the fundamental module.
-/
namespace QuantumSl2


open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ}

section Kronecker

variable {l m n p : Type*} [Fintype m] [Fintype p]

/-- A Kronecker product with a diagonal second factor, applied to a vector. -/
theorem kronecker_diagonal_mulVec [DecidableEq p] (A : Matrix l m k) (d : p → k) (v : m × p → k)
    (i : l) (j : p) :
    (A ⊗ₖ Matrix.diagonal d).mulVec v (i, j) = d j * A.mulVec (fun i' => v (i', j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ hj => by rw [if_neg (Ne.symm hj), mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ j) h), if_pos rfl]
  ring

/-- A Kronecker product with a diagonal first factor, applied to a vector. -/
theorem diagonal_kronecker_mulVec [DecidableEq m] (d : m → k) (B : Matrix n p k) (v : m × p → k)
    (i : m) (j : n) :
    (Matrix.diagonal d ⊗ₖ B).mulVec v (i, j) = d i * B.mulVec (fun j' => v (i, j')) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Finset.mul_sum]
  rw [Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun j' _ => by
    rw [if_neg (Ne.symm hi), zero_mul, zero_mul]) (fun h => absurd (Finset.mem_univ i) h)]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [if_pos rfl, mul_assoc]

end Kronecker

namespace WeightModuleB

/-- `K` multiplies the coordinate of a basis vector by `q` to the power its weight. -/
theorem K_mulVec (X : WeightModuleB q) (v : X.ι → k) (i : X.ι) :
    X.K.mulVec v i = ((q ^ X.wt i : kˣ) : k) * v i := by
  rw [K, Matrix.mulVec_diagonal]

/-- The vectors in the kernels of `E`, `F` and `K - 1` are those killed by `E` and `F` and fixed
by `K`. -/
theorem mem_ker_inf_iff (X : WeightModuleB q) (v : X.ι → k) :
    v ∈ LinearMap.ker (Matrix.mulVecLin X.E) ⊓ LinearMap.ker (Matrix.mulVecLin X.F) ⊓
        LinearMap.ker (Matrix.mulVecLin (X.K - 1)) ↔
      X.E.mulVec v = 0 ∧ X.F.mulVec v = 0 ∧ X.K.mulVec v = v := by
  simp [Submodule.mem_inf, and_assoc, sub_eq_zero]

/-- A matrix of the shape of `Δ E = E ⊗ K + 1 ⊗ E` on a tensor product, in coordinates. -/
theorem coprod_E_mulVec (X : WeightModuleB q) {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → k)
    (A : Matrix ι ι k) (v : X.ι × ι → k) (i : X.ι) (j : ι) :
    (X.E ⊗ₖ Matrix.diagonal d + (1 : Matrix X.ι X.ι k) ⊗ₖ A).mulVec v (i, j) =
      d j * X.E.mulVec (fun i' => v (i', j)) i + A.mulVec (fun j' => v (i, j')) j := by
  rw [Matrix.add_mulVec, Pi.add_apply, kronecker_diagonal_mulVec, ← Matrix.diagonal_one,
    diagonal_kronecker_mulVec, one_mul]

/-- A matrix of the shape of `Δ F = F ⊗ 1 + K⁻¹ ⊗ F` on a tensor product, in coordinates. -/
theorem coprod_F_mulVec (X : WeightModuleB q) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι k) (v : X.ι × ι → k) (i : X.ι) (j : ι) :
    (X.F ⊗ₖ (1 : Matrix ι ι k) + X.Kinv ⊗ₖ B).mulVec v (i, j) =
      X.F.mulVec (fun i' => v (i', j)) i +
        ((q ^ (-X.wt i) : kˣ) : k) * B.mulVec (fun j' => v (i, j')) j := by
  rw [Matrix.add_mulVec, Pi.add_apply, Kinv, diagonal_kronecker_mulVec, ← Matrix.diagonal_one,
    kronecker_diagonal_mulVec, one_mul]

end WeightModuleB

/-- `E` sends the second basis vector of the fundamental module to the first. -/
theorem stdModule_E_mulVec_zero (w : (stdModule q).ι → k) :
    (stdModule q).E.mulVec w (0 : Fin 2) = w (1 : Fin 2) :=
  (Fin.sum_univ_two fun i => (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) 0 i * w i).trans
    (by simp)

/-- `E` kills the first basis vector of the fundamental module. -/
theorem stdModule_E_mulVec_one (w : (stdModule q).ι → k) :
    (stdModule q).E.mulVec w (1 : Fin 2) = 0 :=
  (Fin.sum_univ_two fun i => (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) 1 i * w i).trans
    (by simp)

/-- `F` kills the second basis vector of the fundamental module. -/
theorem stdModule_F_mulVec_zero (w : (stdModule q).ι → k) :
    (stdModule q).F.mulVec w (0 : Fin 2) = 0 :=
  (Fin.sum_univ_two fun i => (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) 0 i * w i).trans
    (by simp)

/-- `F` sends the first basis vector of the fundamental module to the second. -/
theorem stdModule_F_mulVec_one (w : (stdModule q).ι → k) :
    (stdModule q).F.mulVec w (1 : Fin 2) = w (0 : Fin 2) :=
  (Fin.sum_univ_two fun i => (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) 1 i * w i).trans
    (by simp)

/-- The first basis vector of the fundamental module has weight `1`. -/
theorem stdModule_wt_zero : (stdModule q).wt (0 : Fin 2) = 1 :=
  rfl

/-- The second basis vector of the fundamental module has weight `-1`. -/
theorem stdModule_wt_one : (stdModule q).wt (1 : Fin 2) = -1 :=
  rfl

namespace WeightModuleB

/-- `E ⊗ D + 1 ⊗ A` with `D` diagonal on `V ⊗ Y`, at a basis vector whose first factor is the
highest weight vector of the fundamental module `V`. -/
theorem std_coprod_E_mulVec_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → k)
    (A : Matrix ι ι k) (v : (stdModule q).ι × ι → k) (j : ι) :
    ((stdModule q).E ⊗ₖ Matrix.diagonal d +
        (1 : Matrix (stdModule q).ι (stdModule q).ι k) ⊗ₖ A).mulVec v ((0 : Fin 2), j) =
      d j * v ((1 : Fin 2), j) + A.mulVec (fun j' => v ((0 : Fin 2), j')) j :=
  (coprod_E_mulVec (stdModule q) d A v (0 : Fin 2) j).trans
    (congrArg (fun a => d j * a + A.mulVec (fun j' => v ((0 : Fin 2), j')) j)
      (stdModule_E_mulVec_zero fun i' => v (i', j)))

/-- `E ⊗ D + 1 ⊗ A` with `D` diagonal on `V ⊗ Y`, at a basis vector whose first factor is the
lowest weight vector of the fundamental module `V`. -/
theorem std_coprod_E_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → k)
    (A : Matrix ι ι k) (v : (stdModule q).ι × ι → k) (j : ι) :
    ((stdModule q).E ⊗ₖ Matrix.diagonal d +
        (1 : Matrix (stdModule q).ι (stdModule q).ι k) ⊗ₖ A).mulVec v ((1 : Fin 2), j) =
      A.mulVec (fun j' => v ((1 : Fin 2), j')) j :=
  (coprod_E_mulVec (stdModule q) d A v (1 : Fin 2) j).trans
    ((congrArg (fun a => d j * a + A.mulVec (fun j' => v ((1 : Fin 2), j')) j)
      (stdModule_E_mulVec_one fun i' => v (i', j))).trans (by simp))

/-- `F ⊗ 1 + K⁻¹ ⊗ B` on `V ⊗ Y`, at a basis vector whose first factor is the highest weight
vector of the fundamental module `V`. -/
theorem std_coprod_F_mulVec_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι k)
    (v : (stdModule q).ι × ι → k) (j : ι) :
    ((stdModule q).F ⊗ₖ (1 : Matrix ι ι k) + (stdModule q).Kinv ⊗ₖ B).mulVec v
        ((0 : Fin 2), j) =
      ((q⁻¹ : kˣ) : k) * B.mulVec (fun j' => v ((0 : Fin 2), j')) j :=
  (coprod_F_mulVec (stdModule q) B v (0 : Fin 2) j).trans
    ((congrArg
      (fun a => a + ((q ^ (-(1 : ℤ)) : kˣ) : k) * B.mulVec (fun j' => v ((0 : Fin 2), j')) j)
      (stdModule_F_mulVec_zero fun i' => v (i', j))).trans (by simp))

/-- `F ⊗ 1 + K⁻¹ ⊗ B` on `V ⊗ Y`, at a basis vector whose first factor is the lowest weight
vector of the fundamental module `V`. -/
theorem std_coprod_F_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι k)
    (v : (stdModule q).ι × ι → k) (j : ι) :
    ((stdModule q).F ⊗ₖ (1 : Matrix ι ι k) + (stdModule q).Kinv ⊗ₖ B).mulVec v
        ((1 : Fin 2), j) =
      v ((0 : Fin 2), j) + (q : k) * B.mulVec (fun j' => v ((1 : Fin 2), j')) j :=
  (coprod_F_mulVec (stdModule q) B v (1 : Fin 2) j).trans
    ((congrArg
      (fun a => a + ((q ^ (-(-1 : ℤ)) : kˣ) : k) * B.mulVec (fun j' => v ((1 : Fin 2), j')) j)
      (stdModule_F_mulVec_one fun i' => v (i', j))).trans (by simp))

end WeightModuleB

/-- A statement about the two basis vectors of the fundamental module. -/
theorem stdModule_forall {P : (stdModule q).ι → Prop} :
    (∀ i, P i) ↔ P (0 : Fin 2) ∧ P (1 : Fin 2) :=
  Fin.forall_fin_two

/-- A statement about the basis vectors of a tensor product with the fundamental module. -/
theorem std_prod_forall {ι : Type*} {P : (stdModule q).ι × ι → Prop} :
    (∀ p, P p) ↔ (∀ j, P ((0 : Fin 2), j)) ∧ ∀ j, P ((1 : Fin 2), j) := by
  rw [Prod.forall, stdModule_forall]

/-- A statement about the basis vector of the unit module. -/
theorem unit_forall {P : Unit → Prop} : (∀ u, P u) ↔ P () :=
  ⟨fun h => h (), fun h _ => h⟩

open WeightModuleB

/-- The vectors of `V ⊗ V` killed by `E`, in coordinates. -/
theorem tensorSq_E_mulVec_eq_zero_iff
    (v : (tensorObj (stdModule q) (tensorObj (stdModule q) unit)).ι → k) :
    (tensorObj (stdModule q) (tensorObj (stdModule q) unit)).E.mulVec v = 0 ↔
      (q : k) * v ((1 : Fin 2), (0 : Fin 2), ()) + v ((0 : Fin 2), (1 : Fin 2), ()) = 0 ∧
        v ((1 : Fin 2), (1 : Fin 2), ()) = 0 := by
  rw [funext_iff]
  simp only [std_prod_forall, unit_forall, K, std_coprod_E_mulVec_zero, std_coprod_E_mulVec_one,
    stdModule_wt_zero, Matrix.zero_mulVec, Pi.zero_apply, add_zero, zpow_zero, Units.val_one,
    one_mul, zpow_one]
  constructor
  · rintro ⟨⟨h1, -⟩, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by rw [h2, mul_zero]⟩, h2, trivial⟩

/-- The vectors of `V ⊗ V` killed by `F`, in coordinates. -/
theorem tensorSq_F_mulVec_eq_zero_iff
    (v : (tensorObj (stdModule q) (tensorObj (stdModule q) unit)).ι → k) :
    (tensorObj (stdModule q) (tensorObj (stdModule q) unit)).F.mulVec v = 0 ↔
      v ((0 : Fin 2), (0 : Fin 2), ()) = 0 ∧
        v ((0 : Fin 2), (1 : Fin 2), ()) + (q : k) * v ((1 : Fin 2), (0 : Fin 2), ()) = 0 := by
  rw [funext_iff]
  simp only [std_prod_forall, unit_forall, std_coprod_F_mulVec_zero, std_coprod_F_mulVec_one,
    Matrix.zero_mulVec, Pi.zero_apply, mul_zero, add_zero]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨trivial, by rw [h1, mul_zero]⟩, h1, h2⟩

/-- The vectors of `V ⊗ V` fixed by `K`, in coordinates. -/
theorem tensorSq_K_mulVec_eq_iff
    (v : (tensorObj (stdModule q) (tensorObj (stdModule q) unit)).ι → k) :
    (tensorObj (stdModule q) (tensorObj (stdModule q) unit)).K.mulVec v = v ↔
      ((q ^ (2 : ℤ) : kˣ) : k) * v ((0 : Fin 2), (0 : Fin 2), ()) =
          v ((0 : Fin 2), (0 : Fin 2), ()) ∧
        ((q ^ (-2 : ℤ) : kˣ) : k) * v ((1 : Fin 2), (1 : Fin 2), ()) =
          v ((1 : Fin 2), (1 : Fin 2), ()) := by
  rw [funext_iff]
  simp only [std_prod_forall, unit_forall, K, Matrix.mulVec_diagonal, stdModule_wt_zero,
    stdModule_wt_one, add_zero]
  norm_num

end QuantumSl2
