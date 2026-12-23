/-
The inverse of the matrix `C` by the mirror.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeSymmetry
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInvariance

/-!
# The inverse of `C`

Reversing the indices of the inverse of a reflection matrix gives a reflection matrix at `q⁻¹`,
crossed with the reversed row `w = z A`, and `w A⁻¹ = z`.  So `C` at `q⁻¹` of the mirror, with its
indices reversed, is inverse to `C`.

* `QuantumGroup.QuiverFrobenius.reflectionMirror`: the mirror homomorphism.
* `QuantumGroup.QuiverFrobenius.reflectionCoeffInv`: the inverse matrix, with
  `reflectionCoeff_mul_inv` and `reflectionCoeffInv_mul`.
* `QuantumGroup.QuiverFrobenius.IsCross.mirror`: the mirrored cross relation.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker

namespace QuantumGroup

variable {k : Type*} [CommRing k] (q : kˣ)

namespace QuiverFrobenius

variable {N : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- The matrix with both indices reversed. -/
abbrev revMat (A : Matrix (Fin N) (Fin N) B) : Matrix (Fin N) (Fin N) B :=
  A.submatrix Fin.rev Fin.rev

/-- The row with reversed indices. -/
abbrev revRow (z : Matrix (Fin 1) (Fin N) B) : Matrix (Fin 1) (Fin N) B :=
  z.submatrix id Fin.rev

omit [Algebra k B] in
/-- Reversal respects products. -/
theorem revMat_mul (A A' : Matrix (Fin N) (Fin N) B) : revMat (A * A') = revMat A * revMat A' :=
  (Matrix.submatrix_mul_equiv A A' _ Fin.revPerm _).symm

omit [Algebra k B] in
/-- Reversal keeps the identity. -/
theorem revMat_one : revMat (1 : Matrix (Fin N) (Fin N) B) = 1 :=
  Matrix.submatrix_one_equiv Fin.revPerm

/-- The mirrored R-matrix. -/
theorem rMat_submatrix_rev (p : kˣ) :
    (rMat p N : Matrix _ _ B).submatrix (Prod.map Fin.rev Fin.rev) (Prod.map Fin.rev Fin.rev) =
      rMat21 p N := by
  ext x y
  exact congrArg (algebraMap k B)
    (congrFun (congrFun (glRMatrix_flipRev p N) x.swap) y.swap)

/-- The mirrored flipped R-matrix. -/
theorem rMat21_submatrix_rev (p : kˣ) :
    (rMat21 p N : Matrix _ _ B).submatrix (Prod.map Fin.rev Fin.rev) (Prod.map Fin.rev Fin.rev) =
      rMat p N := by
  ext x y
  exact congrArg (algebraMap k B) (congrFun (congrFun (glRMatrix_flipRev p N) x) y)

variable {q}

/-- The reversed row of a plane is a plane at `q⁻¹`. -/
theorem IsPlane.rev {z : Matrix (Fin 1) (Fin N) B} (h : IsPlane q z) :
    IsPlane q⁻¹ (revRow z) := fun j l hjl => by
  simp only [Matrix.submatrix_apply, id_eq]
  rw [h _ _ (Fin.rev_lt_rev.2 hjl), smul_smul, Units.inv_mul, one_smul]

/-- The mirror of a reflection matrix. -/
theorem IsReflection.mirror {A A' : Matrix (Fin N) (Fin N) B} (h : IsReflection q A)
    (h₁ : A * A' = 1) (h₂ : A' * A = 1) : IsReflection q⁻¹ (revMat A') := by
  have l1 : legOne A N * legOne A' N = 1 := by rw [kronecker_one_mul, h₁, one_kronecker_one]
  have l2 : legTwo N A * legTwo N A' = 1 := by rw [one_kronecker_mul, h₁, one_kronecker_one]
  have l3 : legTwo N A' * legTwo N A = 1 := by rw [one_kronecker_mul, h₂, one_kronecker_one]
  have l4 : legOne A' N * legOne A N = 1 := by rw [kronecker_one_mul, h₂, one_kronecker_one]
  have l : legTwo N A * rMat21 q N * legOne A N * rMat q N *
      (rMat q⁻¹ N * legOne A' N * rMat21 q⁻¹ N * legTwo N A') = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rMat q N), rMat_mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc (legOne A N), l1, Matrix.one_mul, ← Matrix.mul_assoc (rMat21 q N),
      rMat21_mul_inv, Matrix.one_mul, l2]
  have r : legTwo N A' * rMat q⁻¹ N * legOne A' N * rMat21 q⁻¹ N *
      (rMat21 q N * legOne A N * rMat q N * legTwo N A) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rMat21 q⁻¹ N), rMat21_inv_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (legOne A' N), l4, Matrix.one_mul, ← Matrix.mul_assoc (rMat q⁻¹ N),
      rMat_inv_mul, Matrix.one_mul, l3]
  rw [show rMat21 q N * legOne A N * rMat q N * legTwo N A = _ from h] at r
  have e := congrArg (fun M => M.submatrix (Fin.revPerm.prodCongr Fin.revPerm)
    (Fin.revPerm.prodCongr Fin.revPerm)) (left_inv_eq_right_inv r l).symm
  simp only [← Matrix.submatrix_mul_equiv _ _ _ (Fin.revPerm.prodCongr Fin.revPerm) _] at e
  show rMat21 q⁻¹ N * legOne (revMat A') N * rMat q⁻¹ N * legTwo N (revMat A') =
    legTwo N (revMat A') * rMat21 q⁻¹ N * legOne (revMat A') N * rMat q⁻¹ N
  have e1 : (legOne A' N).submatrix (Prod.map Fin.rev Fin.rev) (Prod.map Fin.rev Fin.rev) =
      legOne (revMat A') N := by
    ext x y; simp [kroneckerMap_apply, Matrix.one_apply]
  have e2 : (legTwo N A').submatrix (Prod.map Fin.rev Fin.rev) (Prod.map Fin.rev Fin.rev) =
      legTwo N (revMat A') := by
    ext x y; simp [kroneckerMap_apply, Matrix.one_apply]
  rw [show ⇑(Fin.revPerm.prodCongr Fin.revPerm) =
    (Prod.map Fin.rev Fin.rev : Fin N × Fin N → Fin N × Fin N) from rfl] at e
  rw [rMat_submatrix_rev, rMat21_submatrix_rev, e1, e2] at e
  exact e

/-- The mirrored cross relation of `w = z A` and `A⁻¹`. -/
theorem IsCross.mirror {z : Matrix (Fin 1) (Fin N) B} {A A' : Matrix (Fin N) (Fin N) B}
    (hA : IsReflection q A) (h₂ : A' * A = 1) (h₁ : A * A' = 1) (hc : IsCross q false z A) :
    IsCross q⁻¹ false (revRow (z * A)) (revMat A') := by
  have hw : legOne A 1 * legTwo N (z * A) =
      legTwo N (z * A) * (rMat21 q N : Matrix _ _ B) * legOne A N * rMat q N := by
    have hc' : legOne A 1 * legTwo N z =
        legTwo N z * (rMat21 q N : Matrix _ _ B) * legOne A N * rMat q N := hc
    simp only [legTwo, ← one_kronecker_mul]
    rw [← Matrix.mul_assoc, hc']
    simp only [Matrix.mul_assoc]
    have hA' : rMat21 q N * legOne A N * rMat q N * legTwo N A =
        legTwo N A * rMat21 q N * legOne A N * rMat q N := hA
    simp only [Matrix.mul_assoc] at hA'
    exact congrArg (legTwo N z * ·) hA'
  have e : legOne A' 1 * legTwo N (z * A) =
      legTwo N (z * A) * (rMat q⁻¹ N : Matrix _ _ B) * legOne A' N * rMat21 q⁻¹ N :=
    calc legOne A' 1 * legTwo N (z * A)
        = legOne A' 1 * (legTwo N (z * A) * (rMat21 q N : Matrix _ _ B) * legOne A N *
            (rMat q N : Matrix _ _ B) *
              ((rMat q⁻¹ N : Matrix _ _ B) * legOne A' N * (rMat21 q⁻¹ N : Matrix _ _ B))) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (rMat q N), rMat_mul_inv, Matrix.one_mul,
            ← Matrix.mul_assoc (legOne A N), kronecker_one_mul, h₁, one_kronecker_one,
            Matrix.one_mul, rMat21_mul_inv, Matrix.mul_one]
      _ = _ := by
          rw [← hw]
          simp only [← Matrix.mul_assoc]
          rw [kronecker_one_mul, h₂, one_kronecker_one, Matrix.one_mul]
  have e' := congrArg (fun M => M.submatrix (Prod.map Fin.rev id) (Prod.map Fin.rev Fin.rev)) e
  let σ₁ : Fin N × Fin 1 ≃ Fin N × Fin 1 := Fin.revPerm.prodCongr (Equiv.refl _)
  let σ₂ : Fin N × Fin N ≃ Fin N × Fin N := Fin.revPerm.prodCongr Fin.revPerm
  have f1 : (legOne A' 1).submatrix (Prod.map Fin.rev id) σ₁ = legOne (revMat A') 1 := by
    ext x y; simp [σ₁, kroneckerMap_apply, Matrix.one_apply]
  have f2 : (legTwo N (z * A)).submatrix (Prod.map Fin.rev id) σ₂ =
      legTwo N (revRow (z * A)) := by
    ext x y; simp [σ₂, kroneckerMap_apply, Matrix.one_apply]
  have f2' : (legTwo N (z * A)).submatrix σ₁ (Prod.map Fin.rev Fin.rev) =
      legTwo N (revRow (z * A)) := by
    ext x y; simp [σ₁, kroneckerMap_apply, Matrix.one_apply]
  have f3 : (legOne A' N).submatrix σ₂ σ₂ = legOne (revMat A') N := by
    ext x y; simp [σ₂, kroneckerMap_apply, Matrix.one_apply]
  have f4 : (rMat q⁻¹ N : Matrix _ _ B).submatrix σ₂ σ₂ = rMat21 q⁻¹ N := rMat_submatrix_rev q⁻¹
  have f5 : (rMat21 q⁻¹ N : Matrix _ _ B).submatrix σ₂ (Prod.map Fin.rev Fin.rev) = rMat q⁻¹ N :=
    rMat21_submatrix_rev q⁻¹
  rw [← Matrix.submatrix_mul_equiv _ _ _ σ₁ _, ← Matrix.submatrix_mul_equiv _ _ _ σ₂ _,
    ← Matrix.submatrix_mul_equiv _ _ _ σ₂ _, ← Matrix.submatrix_mul_equiv _ _ _ σ₂ _,
    f1, f2', f2, f3, f4, f5] at e'
  exact e'

end QuiverFrobenius

end QuantumGroup

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ}

variable (N) in
/-- The mirror homomorphism from the algebra at `p = q⁻¹`. -/
def reflectionMirror {p : kˣ} (hp : p = q⁻¹) :
    ReflectionAlgebra p N →ₐ[k] ReflectionAlgebra q N :=
  reflectionLift (revMat (reflInv q N)) (revMat (reflGen q N))
    (hp ▸ (isReflection_reflGen q).1.mirror (isReflection_reflGen q).2.1
      (isReflection_reflGen q).2.2)
    (by rw [← revMat_mul, (isReflection_reflGen q).2.2, revMat_one])
    (by rw [← revMat_mul, (isReflection_reflGen q).2.1, revMat_one])

variable (q N ℓ) in
/-- The inverse of `C`. -/
def reflectionCoeffInv : Matrix (Fin N) (Fin N) (ReflectionAlgebra q N) :=
  revMat ((reflectionCoeff q⁻¹ N ℓ).map (reflectionMirror N rfl))

/-- `C` times the mirrored `C` at `p = q⁻¹` is one. -/
theorem reflectionCoeff_mul_mirror (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {p : kˣ} (hp : p = q⁻¹) :
    reflectionCoeff q N ℓ * revMat ((reflectionCoeff p N ℓ).map (reflectionMirror N hp)) = 1 := by
  obtain ⟨hA, h₁, h₂⟩ := isReflection_reflGen (N := N) q
  set Z := modelGen q N (ReflectionAlgebra q N)
  set M := modelMat (q := q) false (reflGen q N)
  set F := reflectionLift M _ (isReflection_modelMat hA) (modelMat_mul_inv h₁) (modelMat_inv_mul h₂)
  have eF : (reflGen q N).map F = M := Matrix.ext fun a c => reflectionLift_gen _ _ _ a c
  have vF := apply_one_tmul F (AlgHom.id k _) fun a c x => by
    rw [← Matrix.map_apply (f := F), eF]
    exact modelMat_one_tmul false _ a c x
  have hc : IsCross q false Z ((reflGen q N).map F) := eF ▸ isCross_model false _
  have hm := reflGen_map_mul F
  have hW : IsPlane q (Z * (reflGen q N).map F) :=
    hc.isPlane_mul isPlane_modelGen (hA.map q F)
  have hc' : IsCross p false (revRow (Z * (reflGen q N).map F))
      ((reflGen p N).map (F.comp (reflectionMirror N hp))) := by
    have : (reflGen p N).map (F.comp (reflectionMirror N hp)) = revMat ((reflInv q N).map F) :=
      Matrix.ext fun a c => congrArg F (reflectionLift_gen _ _ _ a c)
    subst hp
    rw [this]
    exact hc.mirror (hA.map q F) hm.2 hm.1
  have hp' : IsPrimitiveRoot (p : k) ℓ := by
    subst hp
    rw [Units.val_inv_eq_inv_val]
    exact hq.inv
  have hWp : IsPlane p (revRow (Z * (reflGen q N).map F)) := hp ▸ hW.rev
  have hback : revRow (Z * (reflGen q N).map F) *
      (reflGen p N).map (F.comp (reflectionMirror N hp)) = revRow Z := by
    have : (reflGen p N).map (F.comp (reflectionMirror N hp)) = revMat ((reflInv q N).map F) :=
      Matrix.ext fun a c => congrArg F (reflectionLift_gen _ _ _ a c)
    rw [this]
    show (Z * (reflGen q N).map F).submatrix id Fin.revPerm *
      ((reflInv q N).map F).submatrix Fin.revPerm Fin.rev = _
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc, hm.1, Matrix.mul_one]
  ext m l
  rw [← sub_eq_zero]
  refine eq_zero_of_sum_pow_tmul (ℓ := ℓ) (q := q) (by omega) (c := fun m =>
    (reflectionCoeff q N ℓ * revMat ((reflectionCoeff p N ℓ).map (reflectionMirror N hp))) m l -
      (1 : Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)) m l) ?_ m
  simp only [tmul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  have e := LinearMap.congr_fun (row_mul_pow hp' hℓ hℓ1 hWp (F.comp (reflectionMirror N hp)) hc'
    l.rev) (1 ⊗ₜ 1)
  rw [hback] at e
  simp only [Matrix.submatrix_apply, id_eq, Fin.rev_rev,
    row_mul_pow hq hℓ hℓ1 isPlane_modelGen F hc, LinearMap.sum_apply, Module.End.mul_apply,
    AlgHom.comp_apply, vF, Z, modelGen_pow_apply, mul_one, AlgHom.id_apply] at e
  rw [Finset.sum_eq_single l (f := fun x => (planeGen q N 0 x ^ ℓ) ⊗ₜ[k]
      ((1 : Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)) x l))
    (fun x _ hx => by rw [Matrix.one_apply_ne hx, tmul_zero]) (by simp), Matrix.one_apply_eq, e]
  simp only [Matrix.mul_apply, tmul_sum, Matrix.submatrix_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun x => by simp

/-- **`C` times its inverse.** -/
theorem reflectionCoeff_mul_inv (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) :
    reflectionCoeff q N ℓ * reflectionCoeffInv q N ℓ = 1 :=
  reflectionCoeff_mul_mirror hq hℓ hℓ1 rfl

/-- **The inverse of `C` times `C`.** -/
theorem reflectionCoeffInv_mul (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) :
    reflectionCoeffInv q N ℓ * reflectionCoeff q N ℓ = 1 := by
  have hq' : IsPrimitiveRoot ((q⁻¹ : kˣ) : k) ℓ := by
    rw [Units.val_inv_eq_inv_val]
    exact hq.inv
  have hid : (reflectionMirror N (q := q) (p := q⁻¹) rfl).comp
      (reflectionMirror N (q := q⁻¹) (p := q) (inv_inv q).symm) = AlgHom.id k _ := by
    refine reflectionAlgHom_ext fun i j => ?_
    simp only [AlgHom.comp_apply, reflectionMirror, reflectionLift_gen, Matrix.submatrix_apply,
      reflectionLift_inv, Fin.rev_rev, AlgHom.id_apply]
  have e := congrArg (fun X => revMat (X.map (reflectionMirror N (q := q) (p := q⁻¹) rfl)))
    (reflectionCoeff_mul_mirror (N := N) hq' hℓ hℓ1 (p := q) (inv_inv q).symm)
  simp only [Matrix.map_mul, revMat_mul, map_one_matrix, revMat_one] at e
  refine Eq.trans (congrArg _ (Matrix.ext fun i j => ?_)) e
  simp only [Matrix.submatrix_apply, Matrix.map_apply, Fin.rev_rev]
  exact (DFunLike.congr_fun hid _).symm

end QuantumGroup.QuiverFrobenius
