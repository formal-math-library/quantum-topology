import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination

open CliffordAlgebra
open scoped Pointwise
noncomputable section

namespace QuadraticMap
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]
def isometryGroup (Q : QuadraticMap R M N) : Subgroup (M ≃ₗ[R] M) where
  carrier := {g | ∀ v, Q (g v) = Q v}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh v := (hg (h v)).trans (hh v)
  inv_mem' {g} hg v := by
    change Q (g.symm v) = Q v
    rw [← hg (g.symm v), LinearEquiv.apply_symm_apply]

end QuadraticMap

def signedPinGroup {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (ε : R) : Subgroup (CliffordAlgebra Q)ˣ :=
  Subgroup.closure {u | ∃ v, Q v = ε ∧ (u : CliffordAlgebra Q) = ι Q v}

namespace CliffordAlgebra
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
def twistedStabilizer (φ : CliffordAlgebra Q →ₐ[R] CliffordAlgebra Q)
    (S : Set (CliffordAlgebra Q)) : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {x | (fun a => φ x * a * star (x : CliffordAlgebra Q)) '' S = S}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one, map_one, one_mul, star_one, mul_one, Set.image_id']
  mul_mem' {x y} hx hy := by
    change (fun a => φ ↑(x * y) * a * star (↑(x * y) : CliffordAlgebra Q)) '' S = S
    conv_rhs => rw [← (hx : (fun a => φ x * a * star (x : CliffordAlgebra Q)) '' S = S),
      ← (hy : (fun a => φ y * a * star (y : CliffordAlgebra Q)) '' S = S)]
    rw [Set.image_image]; simp only [Units.val_mul, map_mul, star_mul, mul_assoc]
  inv_mem' {x} hx := by
    have h : (fun a => φ ↑x⁻¹ * a * star (↑x⁻¹ : CliffordAlgebra Q)) ∘
        (fun a => φ x * a * star (x : CliffordAlgebra Q)) = id := by
      funext a
      simp only [Function.comp_apply, id, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      simp only [mul_assoc, ← star_mul, Units.inv_mul, star_one, mul_one]
    change (fun a => φ ↑x⁻¹ * a * star (↑x⁻¹ : CliffordAlgebra Q)) '' S = S
    conv_lhs => rw [← (hx : (fun a => φ x * a * star (x : CliffordAlgebra Q)) '' S = S)]
    rw [← Set.image_comp, h, Set.image_id]

def muFourExtension {V : Type*} [AddCommGroup V] [Module ℂ V] {P : QuadraticForm ℂ V}
    (H : Subgroup (CliffordAlgebra P)ˣ) : Subgroup (CliffordAlgebra P)ˣ :=
  H ⊔ Subgroup.zpowers
    (Units.map (algebraMap ℂ (CliffordAlgebra P)).toMonoidHom
      (Units.mk0 Complex.I Complex.I_ne_zero))

end CliffordAlgebra

namespace Lorentz

def minkowskiForm (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun i : Fin n => if (i : ℕ) = 0 then 1 else -1

def orthogonalGroup (n : ℕ) : Subgroup ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :=
  (minkowskiForm n).isometryGroup

def specialOrthogonalGroup (n : ℕ) : Subgroup ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :=
  orthogonalGroup n ⊓ (LinearEquiv.det : ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) →* ℝˣ).ker

def futureCone (n : ℕ) : Set (Fin n → ℝ) :=
  {v | 0 < minkowskiForm n v ∧ ∀ i : Fin n, (i : ℕ) = 0 → 0 < v i}

def orthochronousGroup (n : ℕ) : Subgroup ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :=
  orthogonalGroup n ⊓ MulAction.stabilizer ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (futureCone n)

abbrev lorentzSpinGroup (n : ℕ) : Submonoid (CliffordAlgebra (minkowskiForm n)) :=
  spinGroup (minkowskiForm n)

def complexMinkowskiForm (n : ℕ) : QuadraticForm ℂ (Fin n → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ fun i : Fin n => if (i : ℕ) = 0 then 1 else -1

def complexify (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) :=
  LinearMap.pi fun i => Complex.ofRealAm.toLinearMap ∘ₗ LinearMap.proj i

def cliffordComplexify (n : ℕ) :
    CliffordAlgebra (minkowskiForm n) →ₐ[ℝ] CliffordAlgebra (complexMinkowskiForm n) :=
  CliffordAlgebra.lift _ ⟨(ι (complexMinkowskiForm n)).restrictScalars ℝ ∘ₗ complexify n,
    fun v => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
        ι_sq_scalar]
      rw [IsScalarTower.algebraMap_apply ℝ ℂ]
      congr 1
      simp only [complexify, complexMinkowskiForm, minkowskiForm,
        QuadraticMap.weightedSumSquares_apply, LinearMap.pi_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.coe_proj, Function.eval, AlgHom.toLinearMap_apply,
        Complex.ofRealAm_coe, Complex.coe_algebraMap]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp only [one_smul, neg_smul]⟩

def complexifyEquiv (n : ℕ) :
    ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) where
  toFun g := LinearEquiv.ofLinearMap
    (Matrix.toLin' ((LinearMap.toMatrix' (g : (Fin n → ℝ) →ₗ[ℝ] _)).map Complex.ofRealHom))
    (Matrix.toLin' ((LinearMap.toMatrix' (g.symm : (Fin n → ℝ) →ₗ[ℝ] _)).map Complex.ofRealHom))
    (by rw [← Matrix.toLin'_mul, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp,
          LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
          LinearMap.toMatrix'_id, Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp,
          LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
          LinearMap.toMatrix'_id, Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one])
  map_one' := by
    refine LinearEquiv.toLinearMap_injective ?_
    rw [LinearEquiv.toLinearMap_ofLinearMap, LinearEquiv.coe_toLinearMap_one,
      LinearEquiv.coe_toLinearMap_one, LinearMap.toMatrix'_id,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]
  map_mul' g h := by
    refine LinearEquiv.toLinearMap_injective ?_
    change Matrix.toLin' _ = Matrix.toLin' _ ∘ₗ Matrix.toLin' _
    rw [← Matrix.toLin'_mul, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
    rfl

def complexOrthogonalGroup (n : ℕ) : Subgroup ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :=
  (complexMinkowskiForm n).isometryGroup

def complexSpecialOrthogonalGroup (n : ℕ) : Subgroup ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :=
  complexOrthogonalGroup n ⊓ (LinearEquiv.det : ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) →* ℂˣ).ker

abbrev complexSpinGroup (n : ℕ) : Submonoid (CliffordAlgebra (complexMinkowskiForm n)) :=
  spinGroup (complexMinkowskiForm n)

def orthogonalGroupComplexify (n : ℕ) : orthogonalGroup n →* complexOrthogonalGroup n :=
  ((complexifyEquiv n).comp (orthogonalGroup n).subtype).codRestrict (complexOrthogonalGroup n)
    fun g => by
    let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
    have hQ : ∀ v, complexMinkowskiForm n (complexify n v) = (minkowskiForm n v : ℂ) := fun v => by
      simp only [complexify, complexMinkowskiForm, minkowskiForm,
        QuadraticMap.weightedSumSquares_apply, LinearMap.pi_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.coe_proj, Function.eval, AlgHom.toLinearMap_apply,
        Complex.ofRealAm_coe]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp only [one_smul, neg_smul]
    have hL : ∀ v, complexifyEquiv n g (complexify n v) =
        complexify n ((g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v) := fun v => by
      funext i
      change Matrix.toLin' _ (complexify n v) i = _
      have h := RingHom.map_mulVec Complex.ofRealHom
        (LinearMap.toMatrix' ((g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] _)) v i
      rw [LinearMap.toMatrix'_mulVec] at h
      rw [Matrix.toLin'_apply]
      exact h.symm
    have hB : QuadraticMap.associated ((complexMinkowskiForm n).comp
        (complexifyEquiv n g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))) =
        QuadraticMap.associated (complexMinkowskiForm n) := by
      refine LinearMap.ext_basis (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) fun i j => ?_
      have hb : ∀ k, Pi.basisFun ℂ (Fin n) k = complexify n (Pi.single k 1) := fun k => by
        funext l
        simp only [Pi.basisFun_apply, complexify, LinearMap.pi_apply, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.coe_proj, Function.eval, AlgHom.toLinearMap_apply,
          Complex.ofRealAm_coe, Pi.single_apply]
        split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]
      have hg : ∀ v, minkowskiForm n ((g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v) =
          minkowskiForm n v := g.2
      simp only [QuadraticMap.associated_apply, QuadraticMap.comp_apply, LinearEquiv.coe_coe, hb,
        ← map_add, hL, hQ, hg]
    refine fun z => ?_
    change complexMinkowskiForm n (complexifyEquiv n g z) = complexMinkowskiForm n z
    rw [← QuadraticMap.associated_eq_self_apply ℂ (complexMinkowskiForm n) z,
      ← hB, QuadraticMap.associated_eq_self_apply]
    rfl

abbrev pinPlusGroup (n : ℕ) :=
  signedPinGroup (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)) 1

abbrev pinMinusGroup (n : ℕ) :=
  signedPinGroup (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ)) (-1)

def fEmbedding (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) :=
  LinearMap.pi fun i => (if (i : ℕ) = 0 then Complex.I else 1) •
    (Complex.ofRealAm.toLinearMap ∘ₗ LinearMap.proj i)

def cliffordMinusEmbed (n : ℕ) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ)) →ₐ[ℝ]
      CliffordAlgebra (complexMinkowskiForm n) :=
  CliffordAlgebra.lift _ ⟨(ι (complexMinkowskiForm n)).restrictScalars ℝ ∘ₗ fEmbedding n,
    fun v => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
        ι_sq_scalar]
      rw [IsScalarTower.algebraMap_apply ℝ ℂ]
      congr 1
      simp only [fEmbedding, complexMinkowskiForm, QuadraticMap.weightedSumSquares_apply,
        LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_proj, Function.eval, AlgHom.toLinearMap_apply, Complex.ofRealAm_coe,
        Complex.coe_algebraMap, smul_eq_mul]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · linear_combination (↑(v i) * ↑(v i) : ℂ) * Complex.I_mul_I
      · ring⟩

def cliffordPlusEmbed (n : ℕ) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)) →ₐ[ℝ]
      CliffordAlgebra (complexMinkowskiForm n) :=
  CliffordAlgebra.lift _
    ⟨(ι (complexMinkowskiForm n)).restrictScalars ℝ ∘ₗ (Complex.I • fEmbedding n), fun v => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
        ι_sq_scalar, LinearMap.smul_apply, QuadraticMap.map_smul]
      rw [IsScalarTower.algebraMap_apply ℝ ℂ]
      congr 1
      simp only [fEmbedding, complexMinkowskiForm, QuadraticMap.weightedSumSquares_apply,
        LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_proj, Function.eval, AlgHom.toLinearMap_apply, Complex.ofRealAm_coe,
        Complex.coe_algebraMap, smul_eq_mul, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · linear_combination (↑(v i) * ↑(v i) * (Complex.I * Complex.I - 1) : ℂ) * Complex.I_mul_I
      · linear_combination (-(↑(v i) * ↑(v i)) : ℂ) * Complex.I_mul_I⟩

def realVectors (n : ℕ) : Set (CliffordAlgebra (complexMinkowskiForm n)) :=
  Set.range fun v : Fin n → ℝ => ι _ (complexify n v)

def futureVectors (n : ℕ) : Set (CliffordAlgebra (complexMinkowskiForm n)) :=
  (fun v : Fin n → ℝ => ι _ (complexify n v)) '' futureCone n

def spinCoverAlpha (n : ℕ) : Subgroup (CliffordAlgebra (complexMinkowskiForm n))ˣ :=
  (spinGroup.toUnits (Q := complexMinkowskiForm n)).range ⊓
    twistedStabilizer involute (realVectors n)

def spinCoverBeta (n : ℕ) : Subgroup (CliffordAlgebra (complexMinkowskiForm n))ˣ :=
  muFourExtension (spinGroup.toUnits (Q := complexMinkowskiForm n)).range ⊓
    twistedStabilizer involute (futureVectors n)

def pinCoverAlphaPlus (n : ℕ) : Subgroup (CliffordAlgebra (complexMinkowskiForm n))ˣ :=
  signedPinGroup _ 1 ⊓ twistedStabilizer (AlgHom.id ℂ _) (realVectors n)

def pinCoverAlphaMinus (n : ℕ) : Subgroup (CliffordAlgebra (complexMinkowskiForm n))ˣ :=
  signedPinGroup _ (-1) ⊓ twistedStabilizer involute (realVectors n)

def pinCoverBetaPlus (n : ℕ) : Subgroup (CliffordAlgebra (complexMinkowskiForm n))ˣ :=
  muFourExtension (signedPinGroup _ 1) ⊓ twistedStabilizer (AlgHom.id ℂ _) (futureVectors n)

def pinCoverBetaMinus (n : ℕ) : Subgroup (CliffordAlgebra (complexMinkowskiForm n))ˣ :=
  muFourExtension (signedPinGroup _ (-1)) ⊓ twistedStabilizer involute (futureVectors n)

end Lorentz
