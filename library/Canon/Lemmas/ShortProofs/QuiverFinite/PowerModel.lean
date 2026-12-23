/-
The ℓ-th powers of the row w = z A on plane ⊗ B.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInverse
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgePowers
import Canon.Lemmas.ShortProofs.QuiverFinite.ShiftChange

/-!
# The `ℓ`-th powers of the row of the model

For a reflection matrix `A` over `B` and a root of unity of odd order `ℓ`, the operators `w_j ^ ℓ`
on `plane ⊗ B` commute with the plane and are given in coordinates by the matrix of their values
at `1 ⊗ 1`.

* `ShortProofs.QuiverFinite.lTensor_modelRow_pow`: naturality of the model in the coefficients.
* `ShortProofs.QuiverFinite.modelRow_pow_one`: the values at `1 ⊗ 1`, by the matrix `C`.
* `ShortProofs.QuiverFinite.commute_modelRow_pow_gen`: the powers commute with the plane.
* `ShortProofs.QuiverFinite.planeTensorEquiv_modelRow_pow`: the powers in coordinates.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct QuantumGroup QuantumGroup.QuiverFrobenius

namespace ShortProofs.QuiverFinite

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B E : Type*} [Ring B] [Algebra k B] [Ring E]
  [Algebra k E]

/-- The model matrix is natural in the coefficients. -/
theorem lTensor_modelMat (f : B →ₐ[k] E) (A : Matrix (Fin N) (Fin N) B) (a c : Fin N)
    (y : PlaneAlgebra q N ⊗[k] B) :
    LinearMap.lTensor (PlaneAlgebra q N) f.toLinearMap (modelMat (q := q) false A a c y) =
      modelMat (q := q) false (A.map f) a c
        (LinearMap.lTensor (PlaneAlgebra q N) f.toLinearMap y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p x => simp [modelMat_tmul]

/-- The row of the model is natural in the coefficients. -/
theorem lTensor_modelRow_pow (f : B →ₐ[k] E) (A : Matrix (Fin N) (Fin N) B) (j : Fin N) (n : ℕ)
    (y : PlaneAlgebra q N ⊗[k] B) :
    LinearMap.lTensor (PlaneAlgebra q N) f.toLinearMap ((modelRow (q := q) false A 0 j ^ n) y) =
      (modelRow (q := q) false (A.map f) 0 j ^ n)
        (LinearMap.lTensor (PlaneAlgebra q N) f.toLinearMap y) := by
  have hz : ∀ l (y : PlaneAlgebra q N ⊗[k] B),
      LinearMap.lTensor (PlaneAlgebra q N) f.toLinearMap (modelGen q N B 0 l y) =
        modelGen q N E 0 l (LinearMap.lTensor (PlaneAlgebra q N) f.toLinearMap y) := fun l y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul p x => simp [modelGen_tmul]
  have step : ∀ y : PlaneAlgebra q N ⊗[k] B,
      LinearMap.lTensor (PlaneAlgebra q N) f.toLinearMap (modelRow (q := q) false A 0 j y) =
        modelRow (q := q) false (A.map f) 0 j
          (LinearMap.lTensor (PlaneAlgebra q N) f.toLinearMap y) := fun y => by
    simp only [modelRow, Matrix.mul_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sum, hz,
      lTensor_modelMat]
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ', Module.End.mul_apply, step, ih]

/-- The values of `w_j ^ ℓ` at `1 ⊗ 1` are given by the matrix `C`. -/
theorem modelRow_pow_one (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (f : ReflectionAlgebra q N →ₐ[k] B) (j : Fin N) :
    (modelRow (q := q) false ((reflGen q N).map f) 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] f (reflectionCoeff q N ℓ i j) := by
  have e := lTensor_modelRow_pow (q := q) f (reflGen q N) j ℓ (1 ⊗ₜ 1)
  rw [modelRow_pow_eq hq hℓ hℓ1] at e
  simpa using e.symm

/-- `w_j z_l = q z_l w_j`, up to a multiple of `z_j w_l` if `j < l`. -/
theorem modelRow_mul_modelGen (A : Matrix (Fin N) (Fin N) B) (j l : Fin N) :
    modelRow (q := q) false A 0 j * modelGen q N B 0 l =
      (q : k) • (glRDiag q j l • (modelGen q N B 0 l * modelRow false A 0 j) +
        glROff q l j • (modelGen q N B 0 j * modelRow false A 0 l)) := by
  have hcol := sum_glRMatrix_col q (j, l)
    fun x => modelGen q N B 0 x.2 * modelRow (q := q) false A 0 x.1
  rw [Fintype.sum_prod_type] at hcol
  simp only [Prod.swap] at hcol
  rw [← hcol]
  simp only [modelRow, Matrix.mul_apply, Finset.sum_mul, mul_assoc,
    (isCross_model false A).apply _ j l, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc ∑ a, ∑ n, (crossR q N false (a, n) (b, p) * glRMatrix q N (e, p) (j, l)) •
        (modelGen q N B 0 a * (modelGen q N B 0 n * modelMat (q := q) false A b e))
      = glRMatrix q N (e, p) (j, l) • ((∑ a, ∑ n, crossR q N false (a, n) (b, p) •
          (modelGen q N B 0 a * modelGen q N B 0 n)) * modelMat (q := q) false A b e) := by
        simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul, mul_assoc]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => by rw [mul_comm]
    _ = _ := by
        rw [(isPlane_modelGen (B := B)).sum_crossR false b p, if_neg Bool.false_ne_true,
          smul_mul_assoc, smul_smul, mul_assoc, mul_comm]

/-- The powers `w_j ^ ℓ` commute with the plane. -/
theorem commute_modelRow_pow_gen (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {A : Matrix (Fin N) (Fin N) B} (hA : IsReflection q A) (j l : Fin N) :
    Commute (modelRow (q := q) false A 0 j ^ ℓ) (modelGen q N B 0 l) := by
  have hp : (q : k) ^ ℓ = 1 := hq.pow_eq_one
  have hplane : IsPlane q (modelRow (q := q) false A) :=
    (isCross_model false A).isPlane_mul isPlane_modelGen (isReflection_modelMat hA)
  have h := modelRow_mul_modelGen (q := q) A j l
  rcases lt_trichotomy l j with hlj | rfl | hjl
  · refine commute_pow_of_one hp ?_
    simpa [glRDiag, glROff, hlj.ne', hlj.not_gt] using h
  · refine commute_pow_of_one (α := (q : k) * q) (by rw [mul_pow, hp, one_mul]) ?_
    simpa [glRDiag, glROff, smul_smul] using h
  · obtain ⟨h2, -⟩ := pow_two_ne_one hℓ hℓ1 hq
    have hne : (q : k) ≠ (q : k) ^ 3 := fun e => h2
      (mul_left_cancel₀ q.ne_zero (by rw [mul_one, ← pow_succ', ← e]))
    refine commute_pow_of_two (zero_lt_one.trans hℓ1) hne hp
      (by rw [← pow_mul, mul_comm, pow_mul, hp, one_pow])
      (e := ((q : k) * ((q : k) - ↑q⁻¹)) • (modelGen q N B 0 j * modelRow false A 0 l)) ?_ ?_
    · simpa [glRDiag, glROff, hjl.ne, hjl, smul_add, smul_smul] using h
    · have hjj := modelRow_mul_modelGen (q := q) A j j
      simp only [glRDiag, glROff, if_pos, lt_irrefl, if_false, zero_smul, add_zero, smul_smul]
        at hjj
      rw [mul_smul_comm, ← mul_assoc, hjj, smul_mul_assoc, mul_assoc, hplane j l hjl,
        mul_smul_comm, smul_mul_assoc, ← mul_assoc, smul_smul, smul_smul, smul_smul]
      congr 1
      ring

variable (q N B) in
/-- Right multiplications of `B`, acting on `plane ⊗ B`. -/
def opRight (b : B) : Module.End k (PlaneAlgebra q N ⊗[k] B) :=
  LinearMap.lTensor (PlaneAlgebra q N) (LinearMap.mulRight k b)

/-- The row of the model commutes with right multiplications. -/
theorem commute_modelRow_opRight (A : Matrix (Fin N) (Fin N) B) (j : Fin N) (b : B) :
    Commute (modelRow (q := q) false A 0 j) (opRight q N B b) := by
  rw [modelRow, Matrix.mul_apply]
  refine Commute.sum_left _ _ _ fun a _ => Commute.mul_left ?_ ?_
  · exact TensorProduct.ext' fun p x => by simp [opRight, modelGen_tmul]
  · exact TensorProduct.ext' fun p x => by simp [opRight, modelMat_tmul, mul_assoc]

/-- The powers `w_j ^ ℓ` on the whole of `plane ⊗ B`. -/
theorem modelRow_pow_eq_sum (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {A : Matrix (Fin N) (Fin N) B} (hA : IsReflection q A) {T : Matrix (Fin N) (Fin N) B}
    (hT : ∀ j, (modelRow (q := q) false A 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] T i j) (j : Fin N) :
    modelRow (q := q) false A 0 j ^ ℓ =
      ∑ i, opBase q N B (T i j) * modelGen q N B 0 i ^ ℓ := by
  have hp : (q : k) ^ ℓ = 1 := hq.pow_eq_one
  refine TensorProduct.ext' fun p x => ?_
  revert x
  refine plane_induction (p :=
    { carrier := {p | ∀ x, (modelRow (q := q) false A 0 j ^ ℓ) (p ⊗ₜ x) =
        (∑ i, opBase q N B (T i j) * modelGen q N B 0 i ^ ℓ) (p ⊗ₜ x)}
      zero_mem' := fun x => by simp
      add_mem' := fun {u v} hu hv x => by simp only [add_tmul, map_add, hu x, hv x]
      smul_mem' := fun t u hu x => by simp only [← smul_tmul', map_smul, hu x] })
    (fun x => ?_) (fun l g hg x => ?_) p
  · have e := LinearMap.congr_fun ((commute_modelRow_opRight A j x (q := q)).pow_left ℓ).eq
      (1 ⊗ₜ 1)
    simp only [Module.End.mul_apply, hT, opRight, LinearMap.lTensor_tmul,
      LinearMap.mulRight_apply, one_mul, map_sum] at e
    simp [e, modelGen_pow_apply, opBase_tmul, Module.End.mul_apply]
  · rw [← modelGen_tmul, ← Module.End.mul_apply, (commute_modelRow_pow_gen hq hℓ hℓ1 hA j l).eq,
      Module.End.mul_apply, hg x]
    simp only [LinearMap.sum_apply, map_sum, Module.End.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Module.End.mul_apply (f := modelGen q N B 0 l),
      show modelGen q N B 0 l * opBase q N B (T i j) = opBase q N B (T i j) * modelGen q N B 0 l
        from (commute_opPlane_opBase _ _).eq,
      Module.End.mul_apply, ← Module.End.mul_apply (f := modelGen q N B 0 l)]
    congr 1
    refine LinearMap.congr_fun (Commute.eq ?_) _
    have hz := isPlane_modelGen (q := q) (N := N) (B := B)
    refine Commute.symm ?_
    rcases lt_trichotomy i l with h | rfl | h
    · exact commute_pow_of_one hp (hz i l h)
    · exact (Commute.refl _).pow_left ℓ
    · exact commute_pow_of_one (α := (↑q⁻¹ : k))
        (by rw [Units.val_inv_eq_inv_val, inv_pow, hp, inv_one]) (smul_exchange (hz l i h))

/-- The powers of the generators shift the coordinates. -/
theorem planeTensorEquiv_modelGen_pow (hp : (q : k) ^ ℓ = 1) (i : Fin N)
    (y : PlaneAlgebra q N ⊗[k] B) :
    planeTensorEquiv q N B ((modelGen q N B 0 i ^ ℓ) y) =
      ShiftChange.shift k B ℓ i (planeTensorEquiv q N B y) := by
  have hc : ∀ (n : ℕ) (m : Fin N → ℕ), planeCoord q (planeGen q N 0 i ^ n * planeMonomial q m) =
      Finsupp.single (m + Pi.single i n) (((q : k) ^ degAbove m i) ^ n) := fun n m => by
    induction n with
    | zero => simp [planeCoord_monomial]
    | succ n ih =>
      have hd : degAbove (m + Pi.single i n) i = degAbove m i :=
        Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_Ioi.1 ha).ne']
      rw [pow_succ', mul_assoc, planeCoord_gen_mul, ih, planeOp_single, hd, add_assoc,
        ← Pi.single_add, pow_succ]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p x =>
    rw [modelGen, Matrix.map_apply, ← map_pow]
    show planeTensorEquiv q N B (((planeGen q N 0 i ^ ℓ) * p) ⊗ₜ x) = _
    obtain ⟨c, rfl⟩ := (planeEquiv q).symm.surjective p
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, add_tmul, ha, hb]
    | single m r =>
      have e : (planeEquiv q).symm (Finsupp.single m r) = r • planeMonomial q m := by
        apply (planeEquiv q).injective
        rw [LinearEquiv.apply_symm_apply, map_smul, planeEquiv_apply, planeCoord_monomial]
        simp
      rw [e, mul_smul_comm, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
        map_smul (planeTensorEquiv q N B) r, map_smul (planeTensorEquiv q N B) r,
        map_smul (ShiftChange.shift k B ℓ i)]
      congr 1
      ext m'
      simp only [planeTensorEquiv_tmul, hc, pow_right_comm _ _ ℓ, hp, one_pow]
      rw [show planeTensorEquiv q N B (planeMonomial q m ⊗ₜ x) = Finsupp.single m x from
        Finsupp.ext fun a => by
          simp [planeTensorEquiv_tmul, planeCoord_monomial, Finsupp.single_apply, ite_smul],
        ShiftChange.shift_single]
      simp [Finsupp.single_apply, ite_smul]

/-- Multiplications of the base act on the coefficients. -/
theorem planeTensorEquiv_opBase (c : B) (y : PlaneAlgebra q N ⊗[k] B) :
    planeTensorEquiv q N B (opBase q N B c y) =
      ShiftChange.coeffMul k N c (planeTensorEquiv q N B y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p x => ext m; simp [opBase_tmul, planeTensorEquiv_tmul, ShiftChange.coeffMul]

/-- **The powers `w_j ^ ℓ` in coordinates.** -/
theorem planeTensorEquiv_modelRow_pow (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {A : Matrix (Fin N) (Fin N) B} (hA : IsReflection q A) {T : Matrix (Fin N) (Fin N) B}
    (hT : ∀ j, (modelRow (q := q) false A 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] T i j) (j : Fin N) (y : PlaneAlgebra q N ⊗[k] B) :
    planeTensorEquiv q N B ((modelRow (q := q) false A 0 j ^ ℓ) y) =
      ShiftChange.op k ℓ T j (planeTensorEquiv q N B y) := by
  simp [modelRow_pow_eq_sum hq hℓ hℓ1 hA hT, ShiftChange.op, planeTensorEquiv_opBase,
    planeTensorEquiv_modelGen_pow hq.pow_eq_one]

end ShortProofs.QuiverFinite

end
