/-
The entries of the matrix of powers of the reflection equation algebra.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCentre

/-!
# The entries of the matrix `C`

At the point `z_i = 1` of the quantum plane, all other coordinates being `0`, the identity
`(z A)_j ^ ℓ = ∑ z_i ^ ℓ C_ij` has the value `A_ij ^ ℓ = C_ij` if `i ≠ j` or `i` is the last index.

* `QuantumGroup.QuiverFrobenius.planeEval`: the value at that point.
* `Supplements.reflectionCoeff_eq_pow`: the entries off the diagonal and in the last row.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B] {i : Fin N}

variable (q) in
/-- The value of an element of the plane at the point `z_i = 1`, all other coordinates being `0`. -/
def planeEval (i : Fin N) : PlaneAlgebra q N →ₐ[k] k :=
  planeLift (Matrix.of fun _ l => if l = i then 1 else 0) fun j l hjl => by
    simp only [Matrix.of_apply]
    rcases eq_or_ne j i with rfl | hj
    · simp [hjl.ne']
    · simp [hj]

/-- The generators at the point. -/
theorem planeEval_gen (l : Fin N) : planeEval q i (planeGen q N 0 l) = if l = i then 1 else 0 :=
  planeLift_gen _ _ l

variable (q B) in
/-- The value at that point, on `plane ⊗ B`. -/
def tensorEval (i : Fin N) : PlaneAlgebra q N ⊗[k] B →ₗ[k] B :=
  TensorProduct.lid k B ∘ₗ LinearMap.rTensor B (planeEval q i).toLinearMap

/-- The value of an elementary tensor. -/
theorem tensorEval_tmul (p : PlaneAlgebra q N) (x : B) :
    tensorEval q B i (p ⊗ₜ x) = planeEval q i p • x := rfl

/-- The value after multiplication by a generator. -/
theorem tensorEval_modelGen (l : Fin N) (y : PlaneAlgebra q N ⊗[k] B) :
    tensorEval q B i (modelGen q N B 0 l y) = if l = i then tensorEval q B i y else 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; split_ifs <;> simp
  | tmul p x =>
    rw [modelGen_tmul, tensorEval_tmul, map_mul, planeEval_gen, tensorEval_tmul]
    split_ifs <;> simp

/-- The value of the row of the model is that of one row of its matrix. -/
theorem tensorEval_modelRow (σ : Bool) (A : Matrix (Fin N) (Fin N) B) (j : Fin N)
    (y : PlaneAlgebra q N ⊗[k] B) :
    tensorEval q B i (modelRow σ A 0 j y) = tensorEval q B i (modelMat σ A i j y) := by
  simp only [modelRow, Matrix.mul_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sum,
    tensorEval_modelGen, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- An entry of the matrix of the model at that point, off the diagonal or in the last row. -/
theorem tensorEval_modelMat {c : Fin N} (hi : c ≠ i ∨ ∀ m, m ≤ i) (A : Matrix (Fin N) (Fin N) B)
    {n : ℕ} {y : PlaneAlgebra q N ⊗[k] B} (hy : y ∈ tensorDeg q N B n) :
    tensorEval q B i (modelMat (q := q) true A i c y) =
      (if c = i then (1 : k) else ↑q⁻¹) ^ n • (A i c * tensorEval q B i y) := by
  obtain ⟨y, rfl⟩ := hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, mul_add, smul_add]
  | tmul p x =>
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]
    obtain ⟨p, hp⟩ := p
    set u : k := if c = i then 1 else ↑q⁻¹
    refine planeDeg_induction q (P := fun n =>
      { carrier := {p | ∀ x, tensorEval q B i (modelMat (q := q) true A i c (p ⊗ₜ x)) =
          u ^ n • (A i c * tensorEval q B i (p ⊗ₜ x))}
        zero_mem' := fun x => by simp
        add_mem' := fun {a b} ha hb x => by
          simp only [add_tmul, map_add, ha x, hb x, mul_add, smul_add]
        smul_mem' := fun t a ha x => by
          simp only [← smul_tmul', map_smul, ha x, mul_smul_comm, smul_comm t] }) (fun x => ?_)
      (fun n l g hg x => ?_) n hp x
    · simp [modelMat_one_tmul, tensorEval_tmul]
    · have hg : ∀ x, tensorEval q B i (modelMat (q := q) true A i c (g ⊗ₜ x)) =
          u ^ n • (A i c * tensorEval q B i (g ⊗ₜ x)) := hg
      have e := LinearMap.congr_fun ((isCross_model true A).apply i c l) (g ⊗ₜ x)
      simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        modelGen_tmul] at e
      rw [e]
      have hX : ∀ b p, crossR q N true (i, i) (b, p) = if b = i ∧ p = i then (↑q⁻¹ : k) else 0 :=
        fun b p => by
          show glRMatrix q⁻¹ N (i, i) (b, p) = _
          simp [glRMatrix_apply_eq, glRDiag, glROff]
      have hR : ∀ e, glRMatrix q N (e, i) (c, l) =
          if e = c ∧ l = i then (if c = i then (q : k) else 1) else 0 := fun e => by
        have h : ¬((c, l) = Prod.swap (e, i) ∧ i < e) := fun h =>
          hi.elim (· (congrArg Prod.fst h.1)) fun hi => (hi e).not_gt h.2
        simp only [glRMatrix_apply_eq, glRDiag, glROff, ← ite_and, if_neg h, Prod.mk.injEq,
          add_zero]
        grind
      simp only [map_sum, map_smul, ← modelGen_tmul, tensorEval_modelGen, smul_ite, smul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hX]
      rw [Finset.sum_eq_single c (fun e _ he => Finset.sum_eq_zero fun p _ =>
          Finset.sum_eq_zero fun b _ => ?_) (by simp),
        Finset.sum_eq_single i (fun p _ hp => by simp [hp]) (by simp),
        Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp), hR, hg]
      · rcases eq_or_ne l i with rfl | hl
        · by_cases hc : c = l
          · simp [u, hc]
          · simp [u, hc, pow_succ', smul_smul]
        · simp [hl]
      · split_ifs with h
        · rw [h.2, hR, if_neg fun h => he h.1, mul_zero, zero_smul]
        · rw [zero_mul, zero_smul]

/-- **The entries of the matrix `C`** off the diagonal and in the last row are the `ℓ`-th powers of
the generators. -/
theorem _root_.Supplements.reflectionCoeff_eq_pow (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ)
    (hℓ1 : 1 < ℓ) {j : Fin N} (hi : j ≠ i ∨ ∀ m, m ≤ i) :
    reflectionCoeff q N ℓ i j = reflGen q N i j ^ ℓ := by
  set u : k := if j = i then 1 else ↑q⁻¹
  have key : ∀ n, tensorEval q _ i ((modelRow (q := q) true (reflGen q N) 0 j ^ n) (1 ⊗ₜ 1)) =
      u ^ (∑ m ∈ Finset.range n, m) • reflGen q N i j ^ n := by
    intro n
    induction n with
    | zero => simp [tensorEval_tmul]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      rw [tensorEval_modelRow, tensorEval_modelMat hi _ (pow_mem_tensorDeg true _ j n), ih,
        mul_smul_comm, smul_smul, ← pow_succ', ← pow_add, Finset.sum_range_succ, add_comm n]
  have hu : u ^ (∑ m ∈ Finset.range ℓ, m) = 1 := by
    obtain ⟨m, rfl⟩ := hℓ
    have h2 : ∑ i ∈ Finset.range (2 * m + 1), i = (2 * m + 1) * m := by
      have := Finset.sum_range_id_mul_two (2 * m + 1)
      rw [Nat.add_sub_cancel] at this
      nlinarith
    have h1 : u ^ (2 * m + 1) = 1 := by
      simp only [u]
      split_ifs
      · exact one_pow _
      · rw [Units.val_inv_eq_inv_val, inv_pow, hq.pow_eq_one, inv_one]
    rw [h2, pow_mul, h1, one_pow]
  have h := key ℓ
  rw [hu, one_smul, ← modelRow_pow_sign hq, modelRow_pow_eq hq hℓ hℓ1, map_sum] at h
  rw [← h]
  simp only [tensorEval_tmul, map_pow, planeEval_gen, ite_pow, one_pow, zero_pow hℓ.pos.ne',
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The last row of the matrix `C` consists of the `ℓ`-th powers of the generators. -/
theorem reflectionCoeff_last (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hi : ∀ m, m ≤ i) (j : Fin N) : reflectionCoeff q N ℓ i j = reflGen q N i j ^ ℓ :=
  Supplements.reflectionCoeff_eq_pow hq hℓ hℓ1 (.inr hi)

end QuantumGroup.QuiverFrobenius
