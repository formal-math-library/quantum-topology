import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Modular.AlgebraicOrder
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The normalised Gauss sum is a root of unity

For an invertible S-matrix the matrices `S'`, the S-matrix with its rows permuted by duality, and
`T`, the matrix of twists, satisfy `(S' T)³ = τ S'²` for the Gauss sum `τ`. Taking determinants,
the order of `τ / √D` is bounded by the orders of the twists.
-/

open CategoryTheory MonoidalCategory Matrix

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

omit [Finite (SimpleClass C)] in
/-- The S-matrix with a dual is the S-matrix with its rows permuted by duality. -/
lemma sMatrixDual_eq_submatrix :
    sMatrixDual k C = (sMatrix k C).submatrix (GrothendieckRing.dualClass k) id := by
  ext X Y
  exact hopfLinkScalar_congr ((GrothendieckRing.dualClass_eq_iff k X _).1 rfl).some (Iso.refl _)

section Modular

variable (hS : IsUnit (sMatrix k C))

include hS

/-- The dual of the first index may be moved to the second. -/
lemma sMatrix_dualClass_left (X Y : SimpleClass C) :
    sMatrix k C (GrothendieckRing.dualClass k X) Y =
      sMatrix k C X (GrothendieckRing.dualClass k Y) := by
  classical
  have h := congrFun (congrFun
    (mul_assoc (sMatrix k C) (sMatrix k C) (sMatrix k C)) X) Y
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  simp only [Matrix.mul_apply, sum_sMatrix_mul_sMatrix hS] at h
  have e : ∀ Z : SimpleClass C,
      (GrothendieckRing.dualClass k Z = Y) = (GrothendieckRing.dualClass k Y = Z) := fun Z =>
    propext (GrothendieckRing.dualClass_eq_comm k Z Y)
  simp only [e, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h
  refine mul_left_cancel₀ (sphericalDim_ne_zero_of_isUnit_sMatrix hS) ?_
  rw [h, mul_comm]

/-- `S'² = S²`. -/
lemma sMatrixDual_sq : sMatrixDual k C ^ 2 = sMatrix k C ^ 2 := by
  classical
  ext X Y
  rw [sq, sq, sMatrixDual_eq_submatrix, Matrix.mul_apply, Matrix.mul_apply]
  have hD : Function.Involutive (GrothendieckRing.dualClass k (C := C)) :=
    GrothendieckRing.dualClass_dualClass k
  refine (Equiv.sum_comp hD.toPerm _).symm.trans (Finset.sum_congr rfl fun Z _ => ?_)
  simp [sMatrix_dualClass_left hS, hD _]

/-- The square of the S-matrix with a dual is the dimension times the duality permutation. -/
lemma sMatrixDual_sq_apply (X Y : SimpleClass C) :
    (sMatrixDual k C ^ 2) X Y =
      if GrothendieckRing.dualClass k X = Y then sphericalDim k C else 0 := by
  rw [sMatrixDual_sq hS, sq, Matrix.mul_apply, sum_sMatrix_mul_sMatrix hS]

/-- `S'⁴ = dim² • 1`. -/
lemma sMatrixDual_pow_four : sMatrixDual k C ^ 4 = sphericalDim k C ^ 2 • 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, sMatrixDual_sq hS, ← pow_mul, sMatrix_pow_four hS]

/-- `(S' T)³ = τ⁺ S'²`. -/
theorem sMatrixDual_mul_tMatrix_pow_three :
    (sMatrixDual k C * tMatrix k C) ^ 3 = gaussSum k C • sMatrixDual k C ^ 2 := by
  classical
  set S := sMatrix k C
  set T := tMatrix k C
  set S' := sMatrixDual k C
  set D := sphericalDim k C
  have hD : D ≠ 0 := sphericalDim_ne_zero_of_isUnit_sMatrix hS
  have hT : IsUnit T.det := by
    simp only [T, tMatrix, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun s _ => twistScalar_ne_zero _
  have hTU : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT
  have hUT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT
  have hSS : S * S' = D • (1 : Matrix (SimpleClass C) (SimpleClass C) k) := by
    ext X Y
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
      mul_zero]
    simp only [S', sMatrixDual_eq_submatrix, Matrix.submatrix_apply, id_eq,
      sMatrix_dualClass_left hS]
    rw [sum_sMatrix_mul_sMatrix hS]
    refine if_congr ?_ rfl rfl
    exact (Function.Involutive.injective (GrothendieckRing.dualClass_dualClass k)).eq_iff
  -- `T S'` is `D` times the inverse of `S T⁻¹`
  have hinv : (S * T⁻¹) * (T * S') = D • 1 := by
    rw [mul_assoc, ← mul_assoc T⁻¹, hUT, one_mul, hSS]
  have hpow : (S * T⁻¹) ^ 3 * (T * S') ^ 3 = D ^ 3 • 1 := by
    have hc : Commute (S * T⁻¹) (T * S') := by
      have h2 : (S * T⁻¹) * (D⁻¹ • (T * S')) = 1 := by
        rw [mul_smul_comm, hinv, smul_smul, inv_mul_cancel₀ hD, one_smul]
      have h3 := mul_eq_one_comm.1 h2
      rw [smul_mul_assoc, inv_smul_eq_iff₀ hD] at h3
      exact hinv.trans h3.symm
    rw [← hc.mul_pow, hinv, smul_pow, one_pow]
  have h3 : gaussSumInv k C • (S' ^ 2 * (T * S') ^ 3) = D ^ 3 • 1 := by
    rw [← hpow, sMatrix_mul_inv_tMatrix_pow_three hS, sMatrixDual_sq hS, smul_mul_assoc]
  have h4 : (T * S') ^ 3 = gaussSum k C • S' ^ 2 := by
    have hg := gaussSum_mul_gaussSumInv hS
    have h : S' ^ 4 * (gaussSum k C * gaussSumInv k C) • (T * S') ^ 3 =
        D ^ 3 • (gaussSum k C • S' ^ 2) := by
      rw [show 4 = 2 + 2 from rfl, pow_add, mul_assoc, mul_smul_comm, mul_smul, h3,
        smul_comm (gaussSum k C), mul_smul_comm, mul_smul_comm, mul_one]
    rw [sMatrixDual_pow_four hS, smul_mul_assoc, one_mul, hg, smul_smul, ← pow_succ] at h
    exact smul_right_injective _ (pow_ne_zero 3 hD) h
  have hcomm : T * S' ^ 2 = S' ^ 2 * T := by
    simp only [S', sMatrixDual_sq hS]
    exact tMatrix_comm_sMatrix_sq hS
  calc (S' * T) ^ 3 = T⁻¹ * T * (S' * T) ^ 3 := by rw [hUT, one_mul]
    _ = T⁻¹ * ((T * S') ^ 3 * T) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = gaussSum k C • (T⁻¹ * (S' ^ 2 * T)) := by rw [h4, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [← hcomm, ← mul_assoc, hUT, one_mul]

/-- The scalar in `(S' T)³ = τ S'²` is unique. -/
theorem existsUnique_sMatrixDual_mul_tMatrix_pow_three :
    ∃! τ : k, (sMatrixDual k C * tMatrix k C) ^ 3 = τ • sMatrixDual k C ^ 2 := by
  refine ⟨_, sMatrixDual_mul_tMatrix_pow_three hS, fun τ hτ => ?_⟩
  have h := congrFun (congrFun (hτ.symm.trans (sMatrixDual_mul_tMatrix_pow_three hS))
    (unitClass k C)) (GrothendieckRing.dualClass k (unitClass k C))
  rw [Matrix.smul_apply, Matrix.smul_apply, sMatrixDual_sq_apply hS, if_pos rfl] at h
  exact mul_right_cancel₀ (sphericalDim_ne_zero_of_isUnit_sMatrix hS) h

/-- If the orders of all twists divide `a` then the order of `τ / √D` divides `4 a` times the
rank. -/
theorem hasOrderDvd_div_of_twists [CharZero k] {τ r a : k}
    (hτ : (sMatrixDual k C * tMatrix k C) ^ 3 = τ • sMatrixDual k C ^ 2)
    (hr : r ^ 2 = sphericalDim k C)
    (hθ : ∀ s : SimpleClass C, HasOrderDvd (twistScalar k s.rep) a) :
    HasOrderDvd (τ / r) (4 * a * (simpleRank C : k)) := by
  classical
  have hn : simpleRank C = Fintype.card (SimpleClass C) := Nat.card_eq_fintype_card
  have hn0 : simpleRank C ≠ 0 := by
    rw [hn]
    exact (Fintype.card_pos_iff.2 ⟨unitClass k C⟩).ne'
  have hD : sphericalDim k C ≠ 0 := sphericalDim_ne_zero_of_isUnit_sMatrix hS
  have hdet4 : (sMatrixDual k C).det ^ 4 = sphericalDim k C ^ (2 * simpleRank C) := by
    rw [← Matrix.det_pow, sMatrixDual_pow_four hS, Matrix.det_smul, Matrix.det_one, mul_one, hn,
      pow_mul]
  have hdetS : (sMatrixDual k C).det ≠ 0 := fun h =>
    pow_ne_zero (2 * simpleRank C) hD (by rw [← hdet4, h, zero_pow four_ne_zero])
  have hdet : (sMatrixDual k C).det * (tMatrix k C).det ^ 3 = τ ^ simpleRank C := by
    have h := congrArg Matrix.det hτ
    rw [Matrix.det_pow, Matrix.det_mul, Matrix.det_smul, Matrix.det_pow, ← hn, mul_pow] at h
    exact mul_right_cancel₀ (pow_ne_zero 2 hdetS) (by rw [← h]; ring)
  have hpow : (τ / r) ^ (4 * simpleRank C) = (tMatrix k C).det ^ 12 := by
    have h12 : sphericalDim k C ^ (2 * simpleRank C) * (tMatrix k C).det ^ 12 =
        τ ^ (4 * simpleRank C) := by
      rw [← hdet4, mul_comm 4, pow_mul, ← hdet]
      ring
    rw [div_pow, ← h12, show 4 * simpleRank C = 2 * (2 * simpleRank C) by ring, pow_mul r, hr,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hD)]
  have hroot : HasOrderDvd ((tMatrix k C).det ^ 12) a := by
    rw [tMatrix, Matrix.det_diagonal]
    exact (HasOrderDvd.prod _ (hθ (unitClass k C)).isIntegral fun s _ => hθ s).pow 12
  rw [← hpow] at hroot
  convert HasOrderDvd.of_pow (mul_ne_zero four_ne_zero hn0) hroot using 1
  push_cast
  ring

end Modular

end Canon
