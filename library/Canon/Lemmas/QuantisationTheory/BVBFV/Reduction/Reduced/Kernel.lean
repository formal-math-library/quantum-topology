/-
The kernel of the homotopy of a reduction of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Frame
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HomotopyTensor

/-!
# Kernels of a reduction

A matrix `K` on the residual coordinates of one component, raising the form degree by one, is a
homotopy between the identity and the projection onto the image of a reduction and is orthogonal
to that image.  On all components it gives a contraction tensor, and every reduction has one.

## Main definitions

* `QuantisationTheory.BVBFV.IsReducedKernel`: the equations.
* `QuantisationTheory.BVBFV.kernelTensor`: the tensor.

## Main results

* `QuantisationTheory.BVBFV.IsReducedKernel.isHomotopyTensor`: the tensor is a homotopy.
* `QuantisationTheory.BVBFV.exists_isReducedKernel`: every reduction has a kernel.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W W' : ResidualSpace P)
  (M : Bool → W'.Res → W.Res → ℝ)

/-- The matrix `K` on the coordinates of one component is a homotopy of the complement of the image
of the reduction `M`. -/
structure IsReducedKernel (K : W.Res → W.Res → ℝ) : Prop where
  /-- It raises the form degree by one. -/
  deg_eq : ∀ r r', K r r' ≠ 0 → W.deg r' = W.deg r + 1
  /-- The homotopy equation. -/
  homotopy : ∀ a b, W.deg a = W.deg b →
    ∑ s, W.differential s a * K s b + (-1) ^ n * ∑ r, K a r * W.differential b r =
      pairingSign n (W.deg a) *
        ((if a = b then 1 else 0) - ∑ t, M true t a * M false t b)
  /-- It is orthogonal to the image among the `A`-fields. -/
  image_true : ∀ t a, ∑ r, M true t r * K a r = 0
  /-- It is orthogonal to the image among the `B`-fields. -/
  image_false : ∀ t b, ∑ r, M false t r * K r b = 0

variable {W W' M} (ι : Type)

/-- The contraction tensor of a kernel on all components. -/
def kernelTensor (W : ResidualSpace P) (K : W.Res → W.Res → ℝ) :
    Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ :=
  Matrix.of fun y z => if y.2.1 = z.2.1 then
    match y.1, z.1 with
    | false, true => (-1) ^ (n + 1) * K z.2.2 y.2.2
    | true, false => (-1) ^ (n + 1) * (-1) ^ (W.deg y.2.2 + 1) * K y.2.2 z.2.2
    | _, _ => 0
  else 0

variable {ι} [Fintype ι]

/-- The pairing from the left moves a row to the conjugate coordinate. -/
theorem pairingMatrix_mul_apply {β : Type*} (B : Matrix (Bool × ι × W.Res) β ℝ)
    (y : Bool × ι × W.Res) (z : β) :
    (pairingMatrix (ι := ι) n W.deg * B) y z = pairingSign n (W.deg y.2.2) * B (!y.1, y.2) z := by
  simp [Matrix.mul_apply, pairingMatrix]

/-- The pairing of the image. -/
theorem transpose_mul_pairingMatrix_mul_apply (y z : Bool × ι × W.Res)
    (hM : IsResidualReduction W W' M) :
    ((reductionMatrix W W' ι M)ᵀ * pairingMatrix (ι := ι) n W'.deg * reductionMatrix W W' ι M)
        y z =
      if z.1 = !y.1 ∧ y.2.1 = z.2.1 then
        pairingSign n (W.deg y.2.2) * ∑ t, M y.1 t y.2.2 * M z.1 t z.2.2 else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, pairingMatrix_mul_apply, reductionMatrix, Matrix.of_apply,
    componentMatrix, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y.1 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single y.2.1 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ _) h)]
  by_cases h : z.1 = !y.1 ∧ y.2.1 = z.2.1
  · rw [if_pos h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [if_pos (by simp), if_pos ⟨h.1.symm, h.2⟩, h.1]
    by_cases ht : W.deg y.2.2 = W'.deg t
    · rw [ht]; ring
    · simp [hM.1 y.1 t _ ht]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun t _ => by
      rw [if_neg (c := (!y.1) = z.1 ∧ y.2.1 = z.2.1) fun e => h ⟨e.1.symm, e.2⟩, mul_zero,
        mul_zero]

/-- The sign of the pairing, the action and the tensor on an `A`-field after a `B`-field. -/
theorem pairing_action_sign_false (n p : ℕ) :
    pairingSign n p * koszulSign ℝ (1 - (p : ℤ)) ((p : ℤ) + 1 - 2) * actionSign n p *
      (-1) ^ (n + 1) = (-1) ^ n := by
  simp only [pairingSign, actionSign, koszulSign, ← Int.cast_negOnePow_natCast, ← Int.cast_mul,
    ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  refine ⟨(1 + (n : ℤ) - n * p) , ?_⟩
  push_cast
  ring

/-- The sign of the pairing, the action and the tensor on a `B`-field after an `A`-field. -/
theorem pairing_action_sign_true (n p : ℕ) :
    pairingSign n (p + 1) * actionSign n p * ((-1) ^ (n + 1) * (-1) ^ (p + 1)) = 1 := by
  simp only [pairingSign, actionSign, koszulSign, ← Int.cast_negOnePow_natCast, ← Int.cast_mul,
    ← Units.val_mul, ← Int.negOnePow_add]
  rw [Int.negOnePow_even, Units.val_one, Int.cast_one]
  obtain ⟨u, hu⟩ := Int.even_mul_succ_self (p : ℤ)
  refine ⟨2 + (n : ℤ) - n * p + u - p, ?_⟩
  push_cast
  linear_combination hu

/-- The sign of the tensor, the action and the pairing on a `B`-field after an `A`-field. -/
theorem kernel_action_sign (n p : ℕ) :
    (-1) ^ (n + 1) * koszulSign ℝ (1 - (p : ℤ)) ((p : ℤ) + 1 - 2) * actionSign n p *
      pairingSign n (p + 1) = 1 := by
  simp only [pairingSign, actionSign, koszulSign, ← Int.cast_negOnePow_natCast, ← Int.cast_mul,
    ← Units.val_mul, ← Int.negOnePow_add]
  rw [Int.negOnePow_even, Units.val_one, Int.cast_one]
  refine ⟨1 + (n : ℤ) - n * p, ?_⟩
  push_cast
  ring

/-- The sign of the tensor, the action and the pairing on an `A`-field after a `B`-field. -/
theorem pairing_actionSign (n p : ℕ) :
    (-1) ^ (n + 1) * (-1) ^ (p + 1) * actionSign n p * pairingSign n p = (-1) ^ n := by
  simp only [pairingSign, actionSign, koszulSign, ← Int.cast_negOnePow_natCast, ← Int.cast_mul,
    ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  obtain ⟨u, hu⟩ := Int.even_mul_succ_self (p : ℤ)
  refine ⟨2 + (n : ℤ) - n * p + u - p, ?_⟩
  push_cast
  linear_combination hu

variable {K : W.Res → W.Res → ℝ}

/-- **The product of the pairing, the action and the tensor of a kernel.** -/
theorem pairing_action_kernelTensor_apply (y z : Bool × ι × W.Res) :
    (pairingMatrix (ι := ι) n W.deg * actionMatrix W ι * kernelTensor ι W K) y z =
      if z.1 = !y.1 ∧ y.2.1 = z.2.1 then
        if y.1 then ∑ s, W.differential s y.2.2 * K s z.2.2
        else (-1) ^ n * ∑ r, W.differential y.2.2 r * K z.2.2 r
      else 0 := by
  obtain ⟨k, i, a⟩ := y
  obtain ⟨k', j, b⟩ := z
  rw [Matrix.mul_assoc, pairingMatrix_mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, actionMatrix, Matrix.of_apply, kernelTensor]
  cases k <;> cases k' <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, false_and,
      true_and, if_true, if_false, ResidualSpace.actionCoefficient, zero_mul, mul_zero, ite_self,
      Finset.sum_const_zero, add_zero, zero_add]
  all_goals
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Ne.symm hl, hl])
      fun h => absurd (Finset.mem_univ _) h]
    by_cases hij : i = j
    swap
    · simp [hij]
    subst hij
    simp only [if_true, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : W.deg x = W.deg a + 1
    swap
    · simp [W.differential_eq_zero a x hx]
    have key := pairing_action_sign_false n (W.deg a)
    rw [actionSign] at key
    rw [hx, Nat.cast_succ]
    linear_combination (W.differential a x * K b x) * key
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : W.deg a = W.deg x + 1
    swap
    · simp [W.differential_eq_zero x a hx]
    rw [hx]
    have key := pairing_action_sign_true n (W.deg x)
    rw [actionSign] at key
    linear_combination (W.differential x a * K x b) * key

/-- **The product of the tensor of a kernel, the action and the pairing.** -/
theorem kernelTensor_action_pairing_apply (hK : ∀ r r', K r r' ≠ 0 → W.deg r' = W.deg r + 1)
    (y z : Bool × ι × W.Res) :
    (kernelTensor ι W K * actionMatrix W ι * pairingMatrix (ι := ι) n W.deg) y z =
      if z.1 = !y.1 ∧ y.2.1 = z.2.1 then
        if y.1 then (-1) ^ n * ∑ r, K y.2.2 r * W.differential z.2.2 r
        else ∑ s, K s y.2.2 * W.differential s z.2.2
      else 0 := by
  obtain ⟨k, i, a⟩ := y
  obtain ⟨k', j, b⟩ := z
  rw [mul_pairingMatrix_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, actionMatrix, Matrix.of_apply, kernelTensor]
  cases k <;> cases k' <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, false_and,
      true_and, if_true, if_false, ResidualSpace.actionCoefficient, zero_mul, mul_zero, ite_self,
      Finset.sum_const_zero, add_zero, zero_add]
  all_goals
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Ne.symm hl])
      fun h => absurd (Finset.mem_univ _) h]
    by_cases hij : i = j
    swap
    · simp [hij, Ne.symm hij]
    subst hij
    simp only [if_true, Finset.mul_sum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : W.deg b = W.deg x + 1
    swap
    · simp [W.differential_eq_zero x b hx]
    rw [hx, Nat.cast_succ]
    have key := kernel_action_sign n (W.deg x)
    rw [actionSign] at key
    linear_combination (K x a * W.differential x b) * key
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : W.deg x = W.deg b + 1
    swap
    · simp [W.differential_eq_zero b x hx]
    by_cases hk : K a x = 0
    · simp [hk]
    rw [show W.deg a = W.deg b by have := hK a x hk; omega]
    have key := pairing_actionSign n (W.deg b)
    rw [actionSign] at key
    linear_combination (K a x * W.differential b x) * key

/-- Sums of products of the differential and a kernel couple one form degree. -/
theorem differential_mul_kernel_eq_zero (hK : ∀ r r', K r r' ≠ 0 → W.deg r' = W.deg r + 1)
    {a b : W.Res} (hab : W.deg a ≠ W.deg b) :
    ∑ s, W.differential s a * K s b = 0 ∧ ∑ r, K a r * W.differential b r = 0 := by
  refine ⟨Finset.sum_eq_zero fun s _ => ?_, Finset.sum_eq_zero fun r _ => ?_⟩
  · by_cases hk : K s b = 0
    · rw [hk, mul_zero]
    · rw [W.differential_eq_zero s a fun e => hab (e.trans (hK s b hk).symm), zero_mul]
  · by_cases hk : K a r = 0
    · rw [hk, zero_mul]
    · rw [W.differential_eq_zero b r fun e => hab (by have := hK a r hk; omega), mul_zero]

/-- **The tensor of a kernel is a homotopy.** -/
theorem IsReducedKernel.isHomotopyTensor (hM : IsResidualReduction W W' M)
    (hK : IsReducedKernel W W' M K) : IsHomotopyTensor W W' M (kernelTensor ι W K) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, i, a⟩ ⟨k', j, b⟩ h
    by_contra hne
    refine h ?_
    cases k <;> cases k' <;> simp [kernelTensor] at hne <;>
      simp [coordinateDegree, hK.deg_eq _ _ hne.2] <;> ring
  · ext ⟨k, i, a⟩ ⟨k', j, b⟩
    rw [Matrix.add_apply, Matrix.sub_apply, transpose_mul_pairingMatrix_mul_apply _ _ hM,
      pairing_action_kernelTensor_apply, kernelTensor_action_pairing_apply hK.deg_eq]
    simp only [pairingMatrix, Matrix.of_apply, Prod.mk.injEq]
    by_cases h : k' = !k ∧ i = j
    swap
    · rw [if_neg h, if_neg h, if_neg h, if_neg fun e => h ⟨e.1, e.2.1.symm⟩]
      simp
    rw [if_pos h, if_pos h, if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    simp only [true_and]
    by_cases hab : W.deg a = W.deg b
    · have h₁ := hK.homotopy a b hab
      have h₂ := hK.homotopy b a hab.symm
      simp only [mul_sub, mul_ite, mul_one, mul_zero, hab, eq_comm (a := a)] at h₁ h₂ ⊢
      cases k
      · simp only [Bool.false_eq_true, if_false, Bool.not_false]
        simp only [mul_comm (M false _ a), mul_comm (W.differential a _), mul_comm (K _ a)]
        linear_combination h₂
      · simp only [if_true, Bool.not_true]
        linear_combination h₁
    · have h₁ := differential_mul_kernel_eq_zero hK.deg_eq hab
      have h₂ := differential_mul_kernel_eq_zero hK.deg_eq (Ne.symm hab)
      have hterm : ∀ t, M k t a * M (!k) t b = 0 := fun t => by
        by_cases ht : W.deg a = W'.deg t
        · rw [hM.1 (!k) t b (by omega), mul_zero]
        · rw [hM.1 k t a ht, zero_mul]
      rw [if_neg (c := b = a) fun e => hab (by rw [e]), Finset.sum_eq_zero fun t _ => hterm t,
        mul_zero, sub_zero]
      cases k
      · simp only [Bool.false_eq_true, if_false, mul_comm (W.differential a _), mul_comm (K _ a)]
        rw [h₂.1, h₂.2, mul_zero, add_zero]
      · simp only [if_true]
        rw [h₁.1, h₁.2, mul_zero, add_zero]
  · ext ⟨k, i, t⟩ ⟨k', j, b⟩
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.zero_apply]
    simp only [pairingMatrix_mul_apply, reductionMatrix, Matrix.of_apply, componentMatrix,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [Ne.symm hl])
      fun h => absurd (Finset.mem_univ _) h,
      Finset.sum_eq_single i (fun l _ hl => by simp [Ne.symm hl])
      fun h => absurd (Finset.mem_univ _) h]
    simp only [and_self, if_true, kernelTensor, Matrix.of_apply]
    by_cases hij : i = j
    swap
    · simp [hij]
    simp only [hij, if_true]
    cases k <;> cases k' <;>
      simp only [Bool.not_false, Bool.not_true, mul_zero, Finset.sum_const_zero]
    · have h : ∀ r, M false t r * (pairingSign n (W.deg r) *
          ((-1) ^ (n + 1) * (-1) ^ (W.deg r + 1) * K r b)) =
          (pairingSign n (W'.deg t) * ((-1) ^ (n + 1) * (-1) ^ (W'.deg t + 1))) *
            (M false t r * K r b) := fun r => by
        by_cases hr : W.deg r = W'.deg t
        · rw [hr]; ring
        · simp [hM.1 false t r hr]
      rw [Finset.sum_congr rfl fun r _ => h r, ← Finset.mul_sum, hK.image_false, mul_zero]
    · have h : ∀ r, M true t r * (pairingSign n (W.deg r) * ((-1) ^ (n + 1) * K b r)) =
          (pairingSign n (W'.deg t) * (-1) ^ (n + 1)) * (M true t r * K b r) := fun r => by
        by_cases hr : W.deg r = W'.deg t
        · rw [hr]; ring
        · simp [hM.1 true t r hr]
      rw [Finset.sum_congr rfl fun r _ => h r, ← Finset.mul_sum, hK.image_true, mul_zero]

omit [Fintype ι] in
/-- **Every reduction has a kernel.** -/
theorem exists_isReducedKernel (hM : IsResidualReduction W W' M) :
    ∃ K, IsReducedKernel W W' M K := by
  obtain ⟨m, de, e, f, σ, hdeg, horth, hdual, -, -, -, hdet, -⟩ := exists_frame (ι := Unit) hM
  set q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s => actionValue W (e r) (e s)
  have hq : ∀ r s, de r + de s ≠ 0 → q r s = 0 := fun r s h =>
    actionValue_eq_zero W _ _ (fun y => (hdeg r y).1) (fun y => (hdeg s y).1) h
  have hc := isHomotopyTensor_contractionTensor hM σ hdeg horth hdual hdet hq
    (fun r s => by simp only [q, Matrix.of_apply]; congr!)
  set c := contractionTensor e q
  -- the tensor is orthogonal to the image on either side
  have himage : ∀ x z, ∑ y, componentMatrix Unit M x (!y.1, y.2) *
      pairingSign n (W.deg y.2.2) * c z y = 0 := fun x z => by
    have hP : ∀ s, ∑ y, componentMatrix Unit M x (!y.1, y.2) * pairingSign n (W.deg y.2.2) *
        e s y = coordinatePairing n W.deg (e s) (componentMatrix Unit M x) := fun s => by
      rw [← pairingMatrix_apply_pairing]
      simp only [pairingMatrix, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun y _ => by ring
    calc _ = ∑ r, ∑ s, q⁻¹ r s * e r z * ∑ y, componentMatrix Unit M x (!y.1, y.2) *
          pairingSign n (W.deg y.2.2) * e s y := by
          simp only [c, contractionTensor_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring
      _ = 0 := Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
          rw [hP, (horth s x).1, mul_zero]
  let K : W.Res → W.Res → ℝ := fun r r' => (-1) ^ (n + 1) * c (false, (), r') (true, (), r)
  have hKdeg : ∀ r r', K r r' ≠ 0 → W.deg r' = W.deg r + 1 := fun r r' h => by
    by_contra hne
    refine h ?_
    simp only [K]
    rw [hc.homogeneous _ _ (by simp [coordinateDegree]; omega), mul_zero]
  have hentry : ∀ r r', c (false, (), r') (true, (), r) = kernelTensor Unit W K (false, (), r')
      (true, (), r) := fun r r' => by
    simp only [kernelTensor, Matrix.of_apply, if_true, K, ← mul_assoc, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_mul]
  refine ⟨K, hKdeg, fun a b hab => ?_, fun t a => ?_, fun t b => ?_⟩
  · have h := congrFun (congrFun hc.homotopy (false, (), b)) (true, (), a)
    have hP : (pairingMatrix (ι := Unit) n W.deg * actionMatrix W Unit * c)
        (false, (), b) (true, (), a) =
      (pairingMatrix (ι := Unit) n W.deg * actionMatrix W Unit * kernelTensor Unit W K)
        (false, (), b) (true, (), a) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨_ | _, ⟨⟩, r⟩ := w
      · rw [hentry]
      · rw [pairingMatrix_mul_apply]
        simp [actionMatrix, ResidualSpace.actionCoefficient]
    have hQ : (c * actionMatrix W Unit * pairingMatrix (ι := Unit) n W.deg)
        (false, (), b) (true, (), a) =
      (kernelTensor Unit W K * actionMatrix W Unit * pairingMatrix (ι := Unit) n W.deg)
        (false, (), b) (true, (), a) := by
      rw [mul_pairingMatrix_apply, mul_pairingMatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨_ | _, ⟨⟩, r⟩ := w
      · simp [actionMatrix, ResidualSpace.actionCoefficient]
      · rw [hentry]
    rw [Matrix.add_apply, hP, hQ, pairing_action_kernelTensor_apply,
      kernelTensor_action_pairing_apply hKdeg, Matrix.sub_apply,
      transpose_mul_pairingMatrix_mul_apply _ _ hM] at h
    simp only [pairingMatrix, Matrix.of_apply, Prod.mk.injEq, Bool.not_false, and_self, if_true,
      Bool.false_eq_true, if_false, true_and, mul_comm (M false _ b)] at h
    simp only [mul_sub, mul_ite, mul_one, mul_zero, ← hab] at h ⊢
    simp only [mul_comm (W.differential b _), mul_comm (K _ b)] at h
    linear_combination h
  · have h := congrFun (congrFun hc.image (true, (), t)) (true, (), a)
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool] at h
    simp only [pairingMatrix_mul_apply, reductionMatrix, Matrix.of_apply, componentMatrix,
      Matrix.zero_apply, Fintype.sum_prod_type, Fintype.sum_unique, Bool.not_true, and_self,
      if_true, Bool.true_eq_false, false_and, if_false, zero_mul, Finset.sum_const_zero,
      add_zero] at h
    have hterm : ∀ r, M true t r * (pairingSign n (W.deg r) * c (false, (), r) (true, (), a)) =
        pairingSign n (W'.deg t) * (-1) ^ (n + 1) * (M true t r * K a r) := fun r => by
      by_cases hr : W.deg r = W'.deg t
      · rw [hr, hentry]; simp only [kernelTensor, Matrix.of_apply, if_true]; ring
      · simp [hM.1 true t r hr]
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero
      (left_ne_zero_of_mul_eq_one (pairingSign_mul_self n _)) (pow_ne_zero _ (by norm_num)))
  · have h := himage (false, (), t) (false, (), b)
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at h
    simp only [componentMatrix, Fintype.sum_prod_type, Fintype.sum_unique, Bool.not_false,
      Bool.not_true, and_self, if_true, Bool.false_eq_true, false_and, if_false, zero_mul,
      Finset.sum_const_zero, add_zero] at h
    have hterm : ∀ r, M false t r * pairingSign n (W.deg r) * c (false, (), b) (true, (), r) =
        pairingSign n (W'.deg t) * (-1) ^ (n + 1) * (M false t r * K r b) := fun r => by
      by_cases hr : W.deg r = W'.deg t
      · rw [hr, hentry]; simp only [kernelTensor, Matrix.of_apply, if_true]; ring
      · simp [hM.1 false t r hr]
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero
      (left_ne_zero_of_mul_eq_one (pairingSign_mul_self n _)) (pow_ne_zero _ (by norm_num)))

end QuantisationTheory.BVBFV
