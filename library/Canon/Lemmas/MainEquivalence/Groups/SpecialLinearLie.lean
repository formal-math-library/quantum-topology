import Canon.RingTheory.HopfAlgebra.PointDerivation
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Tangent vectors of the special linear groups over any field

The values of a tangent vector of `SL_n` at the entries form a matrix of trace zero. It determines
the vector, the bracket is the commutator, and every matrix of trace zero occurs.

## Main definitions and results

* `MainEquivalence.tangentMatrix`: the matrix.
* `MainEquivalence.tangentMatrix_lie`, `MainEquivalence.trace_tangentMatrix`
* `MainEquivalence.exists_tangentMatrix_eq`: every matrix of trace zero occurs.
-/

noncomputable section

open Coalgebra Matrix HopfAlgebra HopfAlgebra.SpecialLinearFunctions TensorProduct

universe u

namespace MainEquivalence

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The matrix of the values of a tangent vector at the entries. -/
def tangentMatrix :
    PointDerivation k (SpecialLinearFunctions k n) →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun ξ := Matrix.of fun i j ↦ PointDerivation.toForm k _ ξ (entry k n i j)
  map_add' ξ η := by ext i j; simp
  map_smul' c ξ := by ext i j; simp

theorem tangentMatrix_apply (ξ : PointDerivation k (SpecialLinearFunctions k n)) (i j : Fin n) :
    tangentMatrix ξ i j = PointDerivation.toForm k _ ξ (entry k n i j) :=
  rfl

/-- A tangent vector is determined by its matrix. -/
theorem tangentMatrix_injective : Function.Injective (tangentMatrix (k := k) (n := n)) := by
  intro ξ η h
  refine PointDerivation.ext fun a ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ a
  change PointDerivation.toForm k _ ξ (mk k n p) = PointDerivation.toForm k _ η (mk k n p)
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      map_smul, PointDerivation.toForm_one, PointDerivation.toForm_one]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij hp =>
    rw [map_mul, PointDerivation.toForm_mul, PointDerivation.toForm_mul, hp]
    exact congrArg₂ (· + ·) (congrArg _ (congrFun (congrFun h ij.1) ij.2)) rfl

/-- The bracket of tangent vectors is the commutator of their matrices. -/
theorem tangentMatrix_lie (ξ η : PointDerivation k (SpecialLinearFunctions k n)) :
    tangentMatrix ⁅ξ, η⁆ =
      tangentMatrix ξ * tangentMatrix η - tangentMatrix η * tangentMatrix ξ := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [tangentMatrix_apply]
  rw [PointDerivation.toForm_lie, LinearMap.convMul_apply, LinearMap.convMul_apply,
    show comul (R := k) (entry k n i j) = _ from comulAlg_entry k n i j]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The determinant of `1 + ε M` is `1 + ε tr M`. -/
theorem det_one_add_eps (M : Matrix (Fin n) (Fin n) k) :
    (1 + (DualNumber.eps : DualNumber k) • M.map (algebraMap k (DualNumber k))).det =
      1 + (DualNumber.eps : DualNumber k) * algebraMap k (DualNumber k) M.trace := by
  rw [Matrix.det_one_add_smul, sq, DualNumber.eps_mul_eps, mul_zero, add_zero, mul_comm]
  congr 2
  simp [Matrix.trace, map_sum]

/-- **The matrix of a tangent vector has trace zero.** -/
theorem trace_tangentMatrix (ξ : PointDerivation k (SpecialLinearFunctions k n)) :
    (tangentMatrix ξ).trace = 0 := by
  let F : SpecialLinearFunctions k n →ₐ[k] DualNumber k := AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k k k).toLinearMap ∘ₗ counit +
      (TrivSqZeroExt.inrHom k k) ∘ₗ PointDerivation.toForm k _ ξ)
    (by ext <;> simp [PointDerivation.toForm_one]) fun a b ↦ by
      ext
      · simp
      · simp [PointDerivation.toForm_mul, mul_comm]
  have hF (a) : F a = TrivSqZeroExt.inl (counit a) +
    TrivSqZeroExt.inr (PointDerivation.toForm k _ ξ a) := rfl
  have hN : F.mapMatrix (generic k n) = 1 + (DualNumber.eps : DualNumber k) •
      (tangentMatrix ξ).map (algebraMap k (DualNumber k)) := by
    ext i j <;> rcases eq_or_ne i j with rfl | h <;>
      simp [generic, tangentMatrix_apply, TrivSqZeroExt.algebraMap_eq_inl,
        show ∀ i j, counit (R := k) (entry k n i j) = _ from counitAlg_entry k n, *]
  have h := congrArg TrivSqZeroExt.snd (det_one_add_eps (tangentMatrix ξ))
  rw [← hN, ← AlgHom.map_det, det_generic, map_one] at h
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using h.symm

/-- **Matrices of trace zero** are those of tangent vectors. -/
theorem exists_tangentMatrix_eq {M : Matrix (Fin n) (Fin n) k} (hM : M.trace = 0) :
    ∃ ξ : PointDerivation k (SpecialLinearFunctions k n), tangentMatrix ξ = M := by
  let F := lift (k := k) _ ((det_one_add_eps M).trans (by rw [hM, map_zero, mul_zero, add_zero]))
  have hF (i j) : F (entry k n i j) = (1 + (DualNumber.eps : DualNumber k) •
    M.map (algebraMap k (DualNumber k))) i j := lift_entry _ _ i j
  have ha : (TrivSqZeroExt.fstHom k k k).comp F =
      Bialgebra.counitAlgHom k (SpecialLinearFunctions k n) :=
    algHom_ext fun i j ↦ by
      change TrivSqZeroExt.fst (F _) = counitAlg k n _
      rw [counitAlg_entry, hF]
      rcases eq_or_ne i j with rfl | h <;> simp [TrivSqZeroExt.algebraMap_eq_inl, *]
  replace ha (x) : (F x).fst = counit (R := k) x := DFunLike.congr_fun ha x
  refine ⟨PointDerivation.mk ((TrivSqZeroExt.sndHom k k) ∘ₗ F.toLinearMap) fun a b ↦ ?_, ?_⟩
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, TrivSqZeroExt.sndHom_apply,
      TrivSqZeroExt.snd_mul, ha, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  · ext i j
    rw [tangentMatrix_apply, PointDerivation.toForm_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, TrivSqZeroExt.sndHom_apply, hF]
    rcases eq_or_ne i j with rfl | h <;> simp [TrivSqZeroExt.algebraMap_eq_inl, *]

end MainEquivalence

end
