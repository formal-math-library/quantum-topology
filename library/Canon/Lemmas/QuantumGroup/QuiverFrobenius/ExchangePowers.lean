/-
The entrywise powers of an exchanged matrix and of its inverse.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Columns
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInvariance

/-!
# The `ℓ`-th powers of an exchanged matrix

At a primitive root of unity of odd order `ℓ` the entrywise `ℓ`-th powers of an exchanged matrix
and of its inverse are inverse matrices.  The proof takes the `ℓ`-th power of `z = (z S') S` on
`plane ⊗ B`, where `S` acts from the right.

* `QuantumGroup.QuiverFrobenius.exch_col`: the entries in a column.
* `QuantumGroup.QuiverFrobenius.map_pow_inv_mul`, `map_pow_mul_inv`: the inverse matrices.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- The entries in a column of an exchanged matrix. -/
theorem exch_col {S S' : Matrix (Fin N) (Fin N) B}
    (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S') (j : Fin N) {a b : Fin N} (hab : a < b) :
    S a j * S b j = (↑q⁻¹ : k) • (S b j * S a j) := by
  have e := congrFun (congrFun hS.exch (a, b)) (j, j)
  rw [Matrix.mul_assoc, rMat_mul_apply, mul_rMat_diagonal, legTwo_mul_legOne_apply,
    legOne_mul_legTwo_apply] at e
  simp only [glRDiag, glROff, if_neg hab.ne, if_neg hab.not_gt, one_smul, zero_smul, add_zero] at e
  rw [e, smul_smul, Units.inv_mul, one_smul]

variable (q N) in
/-- Right multiplications of `B`, acting on `plane ⊗ B`. -/
def opRight (y : B) : Module.End k (PlaneAlgebra q N ⊗[k] B) :=
  Module.End.lTensorAlgHom k B (PlaneAlgebra q N) (LinearMap.mulRight k y)

/-- A right multiplication acts on the base factor of an elementary tensor. -/
theorem opRight_tmul (y : B) (p : PlaneAlgebra q N) (x : B) :
    opRight q N y (p ⊗ₜ x) = p ⊗ₜ (x * y) := rfl

/-- Right multiplications compose in the opposite order. -/
theorem opRight_mul (x y : B) : opRight q N x * opRight q N y = opRight q N (y * x) :=
  TensorProduct.ext' fun p z => by
    simp only [Module.End.mul_apply, opRight_tmul, mul_assoc]

/-- Right multiplication by a multiple. -/
theorem opRight_smul (r : k) (x : B) : opRight q N (r • x) = r • opRight q N x :=
  TensorProduct.ext' fun p z => by
    simp only [LinearMap.smul_apply, opRight_tmul, mul_smul_comm, tmul_smul]

/-- The entrywise powers of an exchanged matrix and of its inverse are inverse. -/
theorem map_pow_inv_mul (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ)
    {S S' : Matrix (Fin N) (Fin N) B} (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S') :
    S'.map (· ^ ℓ) * S.map (· ^ ℓ) = 1 := by
  set Z := modelGen q N B
  have hZ : ∀ i j a b, Commute (Z i j) ((S.map (opBase q N B)) a b) := fun _ _ _ _ =>
    commute_opPlane_opBase _ _
  have hZ' : ∀ i j a b, Commute (Z i j) ((S'.map (opBase q N B)) a b) := fun _ _ _ _ =>
    commute_opPlane_opBase _ _
  have hS₂ := hS.map (opBase q N B)
  set W := Z * S'.map (opBase q N B)
  have hW : IsPlane q W := isPlane_modelGen.gauge hS₂ hZ
  have hcomm : ∀ i y, Commute (W 0 i) (opRight q N y) := fun i y =>
    TensorProduct.ext' fun p z => by
      simp only [W, Z, Matrix.mul_apply, Module.End.mul_apply, LinearMap.sum_apply, map_sum,
        Matrix.map_apply, opRight_tmul, opBase_tmul, modelGen_tmul, mul_assoc]
  ext m j
  set u : Fin N → Module.End k (PlaneAlgebra q N ⊗[k] B) := fun i => W 0 i * opRight q N (S i j)
  have h1 : (∑ i, u i) ^ ℓ = ∑ i, u i ^ ℓ := by
    refine sum_pow_of_qcomm hq hℓ (fun i n hin => ?_) _
    have e : opRight q N (S i j) * opRight q N (S n j) =
        (q : k) • (opRight q N (S n j) * opRight q N (S i j)) := by
      rw [opRight_mul, opRight_mul, exch_col hS j hin, opRight_smul, smul_smul, Units.mul_inv,
        one_smul]
    calc u i * u n = W 0 i * W 0 n * (opRight q N (S i j) * opRight q N (S n j)) := by
          simp only [u, mul_assoc]
          rw [← mul_assoc (opRight q N (S i j)), ← (hcomm n (S i j)).eq]
          simp only [mul_assoc]
      _ = ((q : k) ^ 2) • (W 0 n * W 0 i * (opRight q N (S n j) * opRight q N (S i j))) := by
          rw [hW _ _ hin, e, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
      _ = ((q : k) ^ 2) • (u n * u i) := by
          simp only [u, mul_assoc]
          rw [← mul_assoc (opRight q N (S n j)) (W 0 i), ← (hcomm i (S n j)).eq]
          simp only [mul_assoc]
  have h2 : ∀ p, (∑ i, u i) (p ⊗ₜ 1) = (planeGen q N 0 j * p) ⊗ₜ 1 := fun p => by
    have e := fun a => congrFun (congrFun hS.t'_mul a) j
    simp only [Matrix.mul_apply] at e
    simp only [u, W, Z, Matrix.mul_apply, Module.End.mul_apply, LinearMap.sum_apply,
      Matrix.map_apply, opRight_tmul, opBase_tmul, modelGen_tmul, one_mul]
    rw [Finset.sum_comm]
    simp only [← tmul_sum, e]
    rw [Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (by simp), Matrix.one_apply_eq]
  have h3 : ∀ n, ((∑ i, u i) ^ n) (1 ⊗ₜ 1) = (planeGen q N 0 j ^ n) ⊗ₜ 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, h2, pow_succ']
  rw [← sub_eq_zero]
  refine eq_zero_of_sum_pow_tmul (ℓ := ℓ) (q := q) hℓ.pos.ne'
    (c := fun m => (S'.map (· ^ ℓ) * S.map (· ^ ℓ)) m j - (1 : Matrix (Fin N) (Fin N) B) m j) ?_ m
  simp only [tmul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  have h4 := h3 ℓ
  rw [h1] at h4
  have h5 : ∀ (y : B) n, (opRight q N y ^ n) ((1 : PlaneAlgebra q N) ⊗ₜ (1 : B)) = 1 ⊗ₜ (y ^ n) :=
    fun y n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, opRight_tmul, pow_succ]
  have hWp : ∀ i, W 0 i ^ ℓ = ∑ a, Z 0 a ^ ℓ * (S'.map (opBase q N B)) a i ^ ℓ :=
    isPlane_modelGen.mul_pow_of_exch hq hℓ hS₂ hZ'
  calc ∑ m, (planeGen q N 0 m ^ ℓ) ⊗ₜ[k] (S'.map (· ^ ℓ) * S.map (· ^ ℓ)) m j
      = (∑ i, u i ^ ℓ) (1 ⊗ₜ 1) := by
        simp only [u, (hcomm _ _).mul_pow, hWp, LinearMap.sum_apply, Module.End.mul_apply, h5,
          Matrix.map_apply, opBase_pow_apply, modelGen_pow_apply, Matrix.mul_apply, tmul_sum, Z]
        rw [Finset.sum_comm]
    _ = ∑ m, (planeGen q N 0 m ^ ℓ) ⊗ₜ[k] (1 : Matrix (Fin N) (Fin N) B) m j := by
        rw [h4, Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (by simp), Matrix.one_apply_eq]

/-- The entrywise powers of an exchanged matrix and of its inverse are inverse, on the other
side. -/
theorem map_pow_mul_inv (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ)
    {S S' : Matrix (Fin N) (Fin N) B} (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S') :
    S.map (· ^ ℓ) * S'.map (· ^ ℓ) = 1 := by
  have hq' : IsPrimitiveRoot ((q⁻¹ : kˣ) : k) ℓ := by
    rw [Units.val_inv_eq_inv_val]
    exact hq.inv
  refine map_pow_inv_mul (q := q⁻¹) hq' hℓ ⟨?_, ?_, ?_, hS.t'_mul, hS.t_mul, hS.t'_mul, hS.t_mul⟩
  · exact hS.conj_inv.symm
  · rw [inv_inv]; exact hS.r'_mul
  · rw [inv_inv]; exact hS.r_mul

end QuantumGroup.QuiverFrobenius
