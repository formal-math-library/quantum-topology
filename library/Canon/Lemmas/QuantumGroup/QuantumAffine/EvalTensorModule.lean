/-
The modules of the tensor product of two evaluation modules of quantum affine sl(2).
-/
import Canon.Analysis.RationalSeries
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorSlTwo
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.Lemmas.QuantumGroup.SmallModules
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The modules of a tensor product of evaluation modules of quantum affine `sl(2)`

* `Factor`: the evaluation module at `1` for `q = 2`.
* `Product`, `ident`: the module of `EvalTensor.hom` on `Factor ⊗ Factor`.
-/

noncomputable section

open TensorProduct
open scoped Kronecker

namespace QuantumGroup.QuantumAffine.EvalTensor

/-- The evaluation module at `1`. -/
abbrev Factor : Type :=
  RepModule (evalEnd CartanDatum.slTwo two 1 two_sub_inv)

/-- Matrices as endomorphisms of the evaluation module. -/
def mat : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Module.End ℂ Factor :=
  Matrix.toLinAlgEquiv'

/-- The standard basis. -/
def basis : Module.Basis (Fin 2) ℂ Factor :=
  Pi.basisFun ℂ (Fin 2)

/-- Matrices as endomorphisms of the product of the two spaces. -/
def pairEnd : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ≃ₐ[ℂ]
    Module.End ℂ (Factor ⊗[ℂ] Factor) :=
  Matrix.toLinAlgEquiv (basis.tensorProduct basis)

/-- A Kronecker product acts factor by factor. -/
theorem pairEnd_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    pairEnd (A ⊗ₖ B) = TensorProduct.map (mat A) (mat B) := by
  change Matrix.toLin _ _ (A ⊗ₖ B) = _
  rw [Matrix.toLin_kronecker]
  exact congrArg₂ TensorProduct.map (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap
      Matrix.toLin_eq_toLin') A)
    (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap Matrix.toLin_eq_toLin') B)

/-- The product as a module. -/
abbrev Product : Type :=
  RepModule (pairEnd.toAlgHom.comp hom)

/-- The identification of the product. -/
def ident : Factor ⊗[ℂ] Factor ≃ₗ[ℂ] Product :=
  RepModule.of (pairEnd.toAlgHom.comp hom)

/-- The highest weight vector. -/
def top : Factor :=
  (![1, 0] : Fin 2 → ℂ)

/-- The currents on a factor. -/
theorem x_smul (s : ℤˣ) (r : ℤ) (v : Factor) :
    x CartanDatum.slTwo two s 0 r • v =
      mat (if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0]) v := by
  change Matrix.mulVec (evalRep CartanDatum.slTwo two 1 two_sub_inv
      (x CartanDatum.slTwo two s 0 r)) (v : Fin 2 → ℂ) =
    Matrix.mulVec (if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0]) (v : Fin 2 → ℂ)
  rw [evalRep, x, lift_mk, freeX, FreeAlgebra.lift_ι_apply, evalGen, one_zpow,
    Units.val_one, one_smul]

/-- The Cartan elements on a factor. -/
theorem phi_smul (s : ℤˣ) (n : ℤ) (v : Factor) :
    phi CartanDatum.slTwo two s 0 n • v =
      mat (FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two 1)
        (freePhi CartanDatum.slTwo two s 0 n)) v := by
  change Matrix.mulVec (evalRep CartanDatum.slTwo two 1 two_sub_inv
      (phi CartanDatum.slTwo two s 0 n)) (v : Fin 2 → ℂ) =
    Matrix.mulVec (FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two 1)
      (freePhi CartanDatum.slTwo two s 0 n)) (v : Fin 2 → ℂ)
  rw [evalRep, phi, lift_mk]

/-- Evaluating at `3` rotates by `3`. -/
theorem eval_three (s : ℤˣ) (p : ℕ) :
    FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two three)
        (freePhi CartanDatum.slTwo two s 0 ((s : ℤ) * p)) =
      (3 : ℂ) ^ ((s : ℤ) * p) • FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two 1)
        (freePhi CartanDatum.slTwo two s 0 ((s : ℤ) * p)) := by
  rw [eval_freePhi three, eval_freePhi 1]
  rcases p with _ | p
  · simp [evalGen]
  · rcases Int.units_eq_one_or s with rfl | rfl <;>
      (rw [if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega),
          if_neg (by simp; omega)]
       simp [smul_smul]
       ring_nf)

/-- `x^+_k` on the product. -/
theorem ident_symm_xPlus (k : ℤ) (v w : Factor) :
    ident.symm (x CartanDatum.slTwo two 1 0 k • ident (v ⊗ₜ w)) =
      (3 : ℂ) ^ k • (mat !![0, 1; 0, 0] v ⊗ₜ w) +
        mat !![-(1 / 4), 0; 0, 11 / 4] v ⊗ₜ mat !![0, 1; 0, 0] w := by
  change pairEnd (hom (x CartanDatum.slTwo two 1 0 k)) (v ⊗ₜ w) = _
  simp only [hom, x, lift_mk, freeX, FreeAlgebra.lift_ι_apply, val, if_true, raising]
  simp [pairEnd_kronecker]

/-- `x^-_k` on the product. -/
theorem ident_symm_xMinus (k : ℤ) (v w : Factor) :
    ident.symm (x CartanDatum.slTwo two (-1) 0 k • ident (v ⊗ₜ w)) =
      v ⊗ₜ mat !![0, 0; 1, 0] w +
        (3 : ℂ) ^ k • (mat !![0, 0; 1, 0] v ⊗ₜ mat !![11 / 4, 0; 0, -(1 / 4)] w) := by
  change pairEnd (hom (x CartanDatum.slTwo two (-1) 0 k)) (v ⊗ₜ w) = _
  simp only [hom, x, lift_mk, freeX, FreeAlgebra.lift_ι_apply, val,
    show (-1 : ℤˣ) ≠ 1 by decide, if_false, lowering]
  simp [pairEnd_kronecker]

/-- The `φ^±` on the product. -/
theorem ident_symm_phi (s : ℤˣ) (m : ℕ) (v w : Factor) :
    ident.symm (phi CartanDatum.slTwo two s 0 ((s : ℤ) * m) • ident (v ⊗ₜ w)) =
      ∑ p ∈ Finset.range (m + 1), (3 : ℂ) ^ ((s : ℤ) * p) •
        ((phi CartanDatum.slTwo two s 0 ((s : ℤ) * p) • v) ⊗ₜ
          (phi CartanDatum.slTwo two s 0 ((s : ℤ) * (m - p : ℕ)) • w)) := by
  change pairEnd (hom (phi CartanDatum.slTwo two s 0 ((s : ℤ) * m))) (v ⊗ₜ w) = _
  rw [hom, phi, lift_mk, lift_freePhi_mul, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [eval_three, Matrix.smul_kronecker, map_smul, LinearMap.smul_apply, pairEnd_kronecker,
    TensorProduct.map_tmul, ← phi_smul, ← phi_smul]

/-- The central element on the product. -/
theorem cHalf_smul (u : Product) : cHalf CartanDatum.slTwo two 1 • u = u := by
  change pairEnd (hom (cHalf CartanDatum.slTwo two 1)) u = u
  simp [hom, cHalf, freeC, val]
  rfl

end QuantumGroup.QuantumAffine.EvalTensor

end
