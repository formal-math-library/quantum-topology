/-
Lusztig's form has integral expansions on the integral form of `U̇`.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Support

/-!
# Integral expansions on the integral form of `U̇`

The values of Lusztig's form of `U̇` on the integral form `AU̇` have Laurent expansions at `q = 0`
with integer coefficients: the vectors `u (1 ⊗ 1)` of `f ⊗ f`, for `u` in the integral form, are
combinations with such coefficients of tensors of two elements of the integral form of `f`.

## Main definitions and results

* `QuantumGroup.LowestHighest.expansionLattice`: these combinations.
* `QuantumGroup.LowestHighest.form_mem_integerExpansion`: the integrality of the form.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LowestHighest

open LusztigAlgebraB Udot Udot.TensorRep

/-- The inverses of the quantum factorials have integral expansions. -/
theorem inv_qFactorial_mem_integerExpansion {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Ring.inverse (qFactorial (genericParameter ℚ ^ d) n : RatFunc ℚ) ∈ integerExpansion := by
  rw [Ring.inverse_eq_inv', qFactorial, ← Finset.prod_inv_distrib]
  refine prod_mem fun a _ => ?_
  have hd' : (1 : RatFunc ℚ) - (RatFunc.X ^ d) ^ 2 ≠ 0 := by
    rw [← pow_mul]
    exact (isOnePlusExpansion_one_sub_X_pow (by positivity)).ne_zero
  have h1 : (qInt (genericParameter ℚ ^ d) ((a : ℤ) + 1) : RatFunc ℚ)⁻¹ =
      RatFunc.X ^ (d * a) * (1 - RatFunc.X ^ (d * (2 * (a + 1))))⁻¹ *
        (1 - (RatFunc.X ^ d) ^ 2) := by
    rw [← inv_qInt_mul_inv_one_sub_sq hd a, inv_mul_cancel_right₀ hd']
  rw [h1]
  exact mul_mem (mul_mem (X_pow_mem_integerExpansion _)
    (inv_one_sub_X_pow_mem_integerExpansion (by positivity)))
    (sub_mem (one_mem _) (pow_mem (X_pow_mem_integerExpansion _) _))

variable {I : Type*} (C : CartanDatum I)

/-- The inverse of the twist `τ_i` acts on `f_ν` by `q^(i·ν)`. -/
theorem twistInv_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    twistInv C i x = (RatFunc.X : RatFunc ℚ) ^ (ν.sum fun j k => (k : ℤ) * C.pairing i j) • x := by
  have h1 := congrArg (twistInv C i) (twist_of_mem_weightSpace C i hx)
  rw [twistInv_twist, map_smul, zpow_neg] at h1
  conv_rhs => rw [h1]
  rw [smul_inv_smul₀ (zpow_ne_zero _ RatFunc.X_ne_zero)]

/-- The integral form of `f` is stable under the inverse of the twist `τ_i`. -/
theorem twistInv_mem_integralForm (i : I) {x : LusztigAlgebraB C} (hx : x ∈ integralForm C) :
    twistInv C i x ∈ integralForm C := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, m, rfl⟩ := hx
    rw [twistInv_of_mem_weightSpace C i (dividedPower_theta_mem_weightSpace C _ j m)]
    exact smul_mem_integralForm C _ (X_zpow_mem_of_mem (X_mem_laurentSubalgebra ℤ)
      (inv_X_mem_laurentSubalgebra ℤ) _) (dividedPower_theta_mem_integralForm C _ j m)
  | algebraMap r =>
    have h : algebraMap _ (LusztigAlgebraB C) r = (r : RatFunc ℚ) • (1 : LusztigAlgebraB C) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h, map_smul, map_one]
    exact smul_mem_integralForm C _ r.2 (one_mem _)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- The combinations of the tensors of two elements of the integral form of `f` whose coefficients
have integral expansions. -/
noncomputable def expansionLattice :
    Submodule integerExpansion (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  Submodule.span integerExpansion {t | ∃ x ∈ integralForm C, ∃ y ∈ integralForm C,
    t = x ⊗ₜ[RatFunc ℚ] y}

/-- The form of `f ⊗ f` has integral expansions on these combinations. -/
theorem tensorForm_mem_integerExpansion {t t' : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ expansionLattice C) (ht' : t' ∈ expansionLattice C) :
    tensorForm C t t' ∈ integerExpansion := by
  unfold expansionLattice at ht ht'
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    induction ht' using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x', hx', y', hy', rfl⟩ := ht
      rw [tensorForm_tmul]
      exact mul_mem (LusztigAlgebraB.form_mem_integerExpansion C hx hx')
        (LusztigAlgebraB.form_mem_integerExpansion C hy hy')
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha =>
      have e : c • a = (c : RatFunc ℚ) • a := rfl
      rw [e, map_smul, smul_eq_mul]
      exact mul_mem c.2 ha
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul c a _ ha =>
    have e : c • a = (c : RatFunc ℚ) • a := rfl
    rw [e, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_mem c.2 ha

variable {X : Type*} [AddCommGroup X] (α : I → X) (h : I → X →+ ℤ) (lam : X)

/-- The operators `E_i` preserve these combinations. -/
theorem eOp_mem_expansionLattice (i : I) {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ expansionLattice C) : eOp C h lam i t ∈ expansionLattice C := by
  unfold expansionLattice at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    rw [eOp_tmul]
    refine add_mem
      (Submodule.subset_span ⟨_, mul_mem (theta_mem_integralForm C _ i) hx, _, hy, rfl⟩) ?_
    have h1 : coeffE C h lam i ∈ integerExpansion := by
      rw [coeffE, ← pow_mul]
      exact mul_mem (X_zpow_mem_integerExpansion _)
        (inv_one_sub_X_pow_mem_integerExpansion (by have := C.d_pos i; positivity))
    rw [derTw_apply]
    exact Submodule.smul_mem _ (⟨_, h1⟩ : integerExpansion) (Submodule.subset_span
      ⟨_, twist_mem_dividedPowerSubalgebra C _ (X_mem_laurentSubalgebra ℤ)
        (inv_X_mem_laurentSubalgebra ℤ) i hx, _,
        der_mem_integralForm C i (twistInv_mem_integralForm C i hy), rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    have e : c • a = (c : RatFunc ℚ) • a := rfl
    rw [e, map_smul]
    exact Submodule.smul_mem _ c ha

variable (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- The divided powers of the `E_i` preserve the elements of `U̇ 1_lam` that send `1 ⊗ 1` to such a
combination. -/
theorem toTensor_sideHom_dividedPower_mem (i : I) (m : ℕ)
    {u : UdotOver.From C α h (RatFunc ℚ) indeterminate lam}
    (hu : toTensor C α h hα lam u ∈ expansionLattice C) :
    toTensor C α h hα lam (sideHom C α h lam 1
      (dividedPowerB (genericParameter ℚ ^ C.d i) (theta C i) m) u) ∈ expansionLattice C := by
  have h1 : toTensor C α h hα lam (sideHom C α h lam 1 (theta C i ^ m) u) ∈ expansionLattice C := by
    induction m with
    | zero => rwa [pow_zero, map_one, Module.End.one_apply]
    | succ m ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, sideHom_theta, toTensor_smul, rep_ι_one]
      exact eOp_mem_expansionLattice C h lam i ih
  rw [dividedPowerB, map_smul, LinearMap.smul_apply, map_smul]
  exact Submodule.smul_mem _
    (⟨_, inv_qFactorial_mem_integerExpansion (C.d_pos i) m⟩ : integerExpansion) h1

/-- The vectors `x⁺ y⁻ (1 ⊗ 1)`, for `x` and `y` in the integral form of `f`, are such combinations.
-/
theorem toTensor_fromTensor_mem_expansionLattice {x y : LusztigAlgebraB C} (hx : x ∈ integralForm C)
    (hy : y ∈ integralForm C) :
    toTensor C α h hα lam (fromTensor C α h lam (x ⊗ₜ[RatFunc ℚ] y)) ∈ expansionLattice C := by
  have hx' : x ∈ Subalgebra.toSubmodule (integralForm C) := hx
  rw [integralForm_toSubmodule_eq_span] at hx'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    induction w with
    | nil =>
      beta_reduce
      rw [List.map_nil, List.prod_nil, toTensor_fromTensor_one_tmul]
      exact Submodule.subset_span ⟨_, one_mem _, _, hy, rfl⟩
    | cons p w ih =>
      beta_reduce at ih ⊢
      rw [List.map_cons, List.prod_cons, fromTensor_tmul, map_mul, Module.End.mul_apply]
      exact toTensor_sideHom_dividedPower_mem C α h lam hα p.1 p.2 ih
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [TensorProduct.add_tmul, map_add, map_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    have e : c • a = (c : RatFunc ℚ) • a := rfl
    rw [e, ← TensorProduct.smul_tmul', map_smul, map_smul]
    exact Submodule.smul_mem _
      (⟨_, mem_integerExpansion_of_mem_laurentSubalgebra c.2⟩ : integerExpansion) ha

/-- The vectors `u (1 ⊗ 1)`, for `u` in the integral form of `U̇`, are such combinations. -/
theorem toTensor_mem_expansionLattice {mu : X} (u : AUdot.Hom C α h lam mu) :
    toTensor C α h hα lam u.1.1 ∈ expansionLattice C := by
  have hB : ∀ b : LusztigAlgebraB.canonicalBasis C, (b : LusztigAlgebraB C) ∈ integralForm C :=
    fun b => (canonicalBasis_subset_signedBasis C b.2).2.1
  obtain ⟨c, hc, h1⟩ := exists_fromTensor_eq C α h lam u
  rw [← h1, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
  refine sum_mem fun r _ => ?_
  rw [map_smul, map_smul]
  exact Submodule.smul_mem _
    (⟨_, mem_integerExpansion_of_mem_laurentSubalgebra (hc r)⟩ : integerExpansion)
    (toTensor_fromTensor_mem_expansionLattice C α h lam hα (hB r.1) (hB r.2))

include hα in
/-- **Integrality of the form of `U̇`**: its values on the integral form have integral expansions.
-/
theorem form_mem_integerExpansion {mu : X} (u u' : AUdot.Hom C α h lam mu) :
    Udot.form C α h lam mu u.1 u'.1 ∈ integerExpansion := by
  rw [Udot.form_eq_lusztigForm hα]
  exact tensorForm_mem_integerExpansion C (toTensor_mem_expansionLattice C α h lam hα u)
    (toTensor_mem_expansionLattice C α h lam hα u')

end LowestHighest

end QuantumGroup
