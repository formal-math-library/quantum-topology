/-
The lowering operators on the first factors of a tensor product: closed formula.
-/
import Canon.QuantumGroup.TensorLower
import Canon.Lemmas.QuantumGroup.CanonicalAction
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.LusztigSerre
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.QBinomialTheorem
import Canon.Lemmas.QuantumGroup.TensorLower

/-!
# `F_i` on the first `r` factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`: closed formula

The operator `QuantumGroup.IntegrableModule.RootForm.lowerGen C lam r i`, defined by recursion on
`r`
through the coproduct `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, is the sum over the factors `m` among
the first `r` of the operators that act by `F_i` on the factor `m`, by `K_i⁻¹` on the factors
between `m` and the `r`-th, and by the identity on all other factors.

## Main results

* `lowerGen_eq_sum`, `lowerGen_tprod`: the closed formula, and the value on pure tensors.
* `lowerGen_eq_piTensorF`: on all factors, `lowerGen` is the operator `Carrier.piTensorF` of the
  tensor product.
* `lowerGen_snocTensor`: the operator on the first `r ≤ l` factors does not touch the last of
  `l + 1` factors.
* `lowerGen_mem_piTensorIntegralForm`: the integral form is stable under these operators.
* `qSerre_piTensorF`: the operators `F_i` of the tensor product satisfy the quantum Serre
  relations.
* `dividedPower_piTensorF_mem_piTensorIntegralForm`: the integral form is stable under the
  divided powers `F_i^(n)`, by the quantum binomial theorem for `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I)

section Initial

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- On no factors, `F_i` is zero. -/
theorem lowerGen_zero (i : I) : lowerGen C lam 0 i = 0 :=
  rfl

/-- The recursion `Δ^(r+1) = (Δ^(r) ⊗ 1) ∘ Δ` read on `F_i`. -/
theorem lowerGen_succ (i : I) {r : ℕ} (hr : r < l) :
    lowerGen C lam (r + 1) i =
      lowerGen C lam r i * factorEnd C lam ⟨r, hr⟩ (opKInv C (lam ⟨r, hr⟩) i) +
        factorEnd C lam ⟨r, hr⟩ (opF C (lam ⟨r, hr⟩) i) := by
  rw [lowerGen, dif_pos hr]

/-- Beyond the last factor the operators `F_i` on the first `r` factors are constant. -/
theorem lowerGen_succ_of_le (i : I) {r : ℕ} (hr : l ≤ r) :
    lowerGen C lam (r + 1) i = lowerGen C lam r i := by
  rw [lowerGen, dif_neg (not_lt.mpr hr)]

/-- The summand of `F_i` on the first `r` factors with `F_i` on the factor `m`, on a pure
tensor. -/
theorem map_lowerSummand_tprod (i : I) (r : ℕ) (m : Fin l)
    (x : ∀ m, IntegrableModule.RootForm C (lam m)) :
    (PiTensorProduct.map fun m' =>
        if m' < m then (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m')))
        else if m' = m then opF C (lam m') i
        else if m'.val < r then opKInv C (lam m') i else 1)
        (PiTensorProduct.tprod (RatFunc ℚ) x) =
      PiTensorProduct.tprod (RatFunc ℚ) fun m' =>
        if m' < m then x m' else if m' = m then opF C (lam m') i (x m')
        else if m'.val < r then opKInv C (lam m') i (x m') else x m' := by
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext m'
  split_ifs <;> rfl

/-- The operator `F_i` on the first `r` factors is the sum over the factors `m` among the first
`r` of the operators that act by `F_i` on the factor `m`, by `K_i⁻¹` on the factors between `m`
and the `r`-th, and by the identity on all other factors. -/
theorem lowerGen_eq_sum (i : I) (r : ℕ) :
    lowerGen C lam r i = ∑ m : Fin l with m.val < r, PiTensorProduct.map fun m' =>
      if m' < m then 1 else if m' = m then opF C (lam m') i
      else if m'.val < r then opKInv C (lam m') i else 1 := by
  induction r with
  | zero =>
    rw [lowerGen_zero]
    refine (Finset.sum_eq_zero fun m hm => ?_).symm
    rw [Finset.mem_filter] at hm
    exact absurd hm.2 (Nat.not_lt_zero _)
  | succ r ih =>
    by_cases hr : r < l
    · rw [lowerGen_succ C lam i hr, ih]
      ext x
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, Module.End.mul_apply,
        LinearMap.sum_apply]
      rw [factorEnd_tprod, factorEnd_tprod]
      simp only [map_lowerSummand_tprod]
      have hfilter : (Finset.univ.filter fun m : Fin l => m.val < r + 1) =
          insert ⟨r, hr⟩ (Finset.univ.filter fun m : Fin l => m.val < r) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨r, hr⟩ : Fin l) ∉ Finset.univ.filter fun m : Fin l => m.val < r := by simp
      rw [hfilter, Finset.sum_insert hnot]
      refine Eq.symm ?_
      rw [add_comm (PiTensorProduct.tprod (RatFunc ℚ) _) (Finset.sum _ _)]
      congr 1
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_filter] at hm
        congr 1
        funext m'
        by_cases h1 : m' < m
        · have hne : m' ≠ ⟨r, hr⟩ := by
            intro h; rw [h, Fin.lt_def] at h1; simp at h1; omega
          simp only [h1, if_true, Function.update_of_ne hne]
        · by_cases h2 : m' = m
          · subst h2
            have hne : m' ≠ ⟨r, hr⟩ := by
              intro h; rw [h] at hm; simp at hm
            simp only [lt_irrefl, if_false, if_true, Function.update_of_ne hne]
          · simp only [h1, h2, if_false]
            by_cases h3 : m'.val < r
            · have hne : m' ≠ ⟨r, hr⟩ := by
                intro h; rw [h] at h3; simp at h3
              rw [if_pos (by omega), if_pos h3, Function.update_of_ne hne]
            · rw [if_neg h3]
              by_cases h4 : m' = ⟨r, hr⟩
              · subst h4
                rw [if_pos (by simp), Function.update_self]
              · rw [if_neg (by rw [Fin.ext_iff] at h4; simp at h4; omega),
                  Function.update_of_ne h4]
      · congr 1
        funext m'
        by_cases h4 : m' = ⟨r, hr⟩
        · subst h4
          simp
        · have h5 : m'.val ≠ r := by rw [Fin.ext_iff] at h4; simpa using h4
          rw [Function.update_of_ne h4]
          by_cases h1 : m' < ⟨r, hr⟩
          · rw [if_pos h1]
          · rw [if_neg h1, if_neg h4, if_neg (by rw [Fin.lt_def] at h1; simp at h1; omega)]
    · have hl : l ≤ r := not_lt.mp hr
      have hlt : ∀ m : Fin l, m.val < r := fun m => lt_of_lt_of_le m.isLt hl
      rw [lowerGen_succ_of_le C lam i hl, ih,
        Finset.filter_true_of_mem fun m _ => hlt m,
        Finset.filter_true_of_mem fun m _ => Nat.lt_succ_of_lt (hlt m)]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      funext m'
      rw [if_pos (hlt m'), if_pos (Nat.lt_succ_of_lt (hlt m'))]

/-- The value of `F_i` on the first `r` factors of a pure tensor. -/
theorem lowerGen_tprod (i : I) (r : ℕ) (x : ∀ m, IntegrableModule.RootForm C (lam m)) :
    lowerGen C lam r i (PiTensorProduct.tprod (RatFunc ℚ) x) =
      ∑ m : Fin l with m.val < r, PiTensorProduct.tprod (RatFunc ℚ) fun m' =>
        if m' < m then x m' else if m' = m then opF C (lam m') i (x m')
        else if m'.val < r then opKInv C (lam m') i (x m') else x m' := by
  rw [lowerGen_eq_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun m _ => map_lowerSummand_tprod C lam i r m x

/-- On all factors, `F_i` is the operator `F_i` of the tensor product. -/
theorem lowerGen_eq_piTensorF {r : ℕ} (h : l ≤ r) (i : I) :
    lowerGen C lam r i = Carrier.piTensorF C lam i := by
  have hlt : ∀ m : Fin l, m.val < r := fun m => lt_of_lt_of_le m.isLt h
  rw [lowerGen_eq_sum, piTensorF_eq_sum_ite, Finset.filter_true_of_mem fun m _ => hlt m]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext m'
  rw [if_pos (hlt m')]

/-- The integral form of the tensor product is stable under `F_i` on the first `r` factors. -/
theorem lowerGen_mem_piTensorIntegralForm (i : I) (r : ℕ)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈ Carrier.piTensorIntegralForm
        C lam) :
    lowerGen C lam r i x ∈ Carrier.piTensorIntegralForm C lam := by
  refine map_mem_of_mem_piTensorIntegralForm C lam (lowerGen C lam r i) _
    (fun y hy => ?_) hx
  rw [lowerGen_tprod]
  refine Submodule.sum_mem _ fun m _ => tprod_mem_piTensorIntegralForm C lam fun m' => ?_
  split_ifs
  · exact hy m'
  · exact opF_mem_integralForm C (lam m') i (hy m')
  · exact opKInv_mem_integralForm C (lam m') i (hy m')
  · exact hy m'

/-- The operators `F_i` of the tensor product satisfy the quantum Serre relations
`∑ₖ (-1)ᵏ [1 - a_ij choose k]_(q_i) F_i^(1 - a_ij - k) F_j F_i^k = 0` for `i ≠ j`: Lusztig's
algebra `f`, in which they hold, acts on the tensor product through the `F_i`. -/
theorem qSerre_piTensorF {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (C.serreExp i j) (Carrier.piTensorF C lam i) (Carrier.piTensorF C lam j) = 0 := by
  rw [← lowerGen_eq_piTensorF C lam le_rfl i, ← lowerGen_eq_piTensorF C lam le_rfl j,
    ← lowerUpTo_theta, ← lowerUpTo_theta, ← map_qSerre, LusztigAlgebraB.qSerre_theta C hij,
    map_zero]

/-- An operator of one factor that preserves the integral form of that factor preserves the
integral form of the tensor product. -/
theorem factorEnd_mem_piTensorIntegralForm (m : Fin l)
    {g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))}
    (hg : ∀ y ∈ integralForm C (lam m), g y ∈ integralForm C (lam m))
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈ Carrier.piTensorIntegralForm
        C lam) :
    factorEnd C lam m g x ∈ Carrier.piTensorIntegralForm C lam := by
  refine map_mem_of_mem_piTensorIntegralForm C lam (factorEnd C lam m g) _ (fun y hy => ?_) hx
  rw [factorEnd_tprod]
  refine tprod_mem_piTensorIntegralForm C lam fun m' => ?_
  by_cases h : m' = m
  · subst h
    rw [Function.update_self]
    exact hg _ (hy m')
  · rw [Function.update_of_ne h]
    exact hy m'

/-- The operator on a factor is compatible with powers. -/
theorem factorEnd_pow (m : Fin l) (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (k : ℕ) : factorEnd C lam m (g ^ k) = factorEnd C lam m g ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, factorEnd_one]
  | succ k ih => rw [pow_succ, pow_succ, factorEnd_mul, ih]

/-- The integral form of the tensor product is stable under the divided powers
`F_i^(n) = F_i^n / [n]_{q_i}!` of `F_i` acting on the first `r` factors. -/
theorem dividedPower_lowerGen_mem_piTensorIntegralForm (i : I) (r : ℕ) :
    ∀ (n : ℕ) {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)},
      x ∈ Carrier.piTensorIntegralForm C lam →
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (lowerGen C lam r i) n x ∈ Carrier.piTensorIntegralForm C lam := by
  induction r with
  | zero =>
    intro n x hx
    cases n with
    | zero =>
      rw [dividedPower_zero]
      exact hx
    | succ n =>
      rw [dividedPowerB, lowerGen_zero, pow_succ, mul_zero, smul_zero]
      exact zero_mem _
  | succ r ih =>
    intro n x hx
    by_cases hr : r < l
    · have hq : lowerGen C lam r i * factorEnd C lam ⟨r, hr⟩ (opKInv C (lam ⟨r, hr⟩) i) *
            factorEnd C lam ⟨r, hr⟩ (opF C (lam ⟨r, hr⟩) i) =
          ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
              RatFunc ℚ) ^ 2 •
            (factorEnd C lam ⟨r, hr⟩ (opF C (lam ⟨r, hr⟩) i) *
              (lowerGen C lam r i * factorEnd C lam ⟨r, hr⟩ (opKInv C (lam ⟨r, hr⟩) i))) := by
        rw [mul_assoc, ← factorEnd_mul, opKInv_mul_opF, map_smul, mul_smul_comm, ← mul_assoc,
          ← (lowerGen_commute C lam r i ⟨r, hr⟩ le_rfl _).eq, mul_assoc, ← factorEnd_mul]
      rw [lowerGen_succ C lam i hr, add_comm, dividedPower_eq_inv_smul,
        inv_qFactorial_smul_add_pow_of_qcomm _ hq n (qFactorial_X_pow_ne_zero (C.d_pos i) n),
        LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun s _ => ?_
      have ha : ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) ^ (s * (n - s)) ∈ laurentSubalgebra ℤ ℚ := by
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← pow_mul, ← zpow_natCast]
        exact X_zpow_mem_laurentSubalgebra _
      rw [LinearMap.smul_apply, Module.End.mul_apply, ← dividedPower_eq_inv_smul,
        ← dividedPower_eq_inv_smul]
      have h1 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (lowerGen C lam r i * factorEnd C lam ⟨r, hr⟩ (opKInv C (lam ⟨r, hr⟩) i)) (n - s) x ∈
          Carrier.piTensorIntegralForm C lam := by
        rw [dividedPowerB, (lowerGen_commute C lam r i ⟨r, hr⟩ le_rfl _).mul_pow,
          ← smul_mul_assoc, Module.End.mul_apply, ← factorEnd_pow]
        refine ih (n - s) (factorEnd_mem_piTensorIntegralForm C lam _ (fun y hy => ?_) hx)
        induction n - s with
        | zero => rwa [pow_zero]
        | succ k ihk =>
          rw [pow_succ', Module.End.mul_apply]
          exact opKInv_mem_integralForm C _ i ihk
      have h2 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (factorEnd C lam ⟨r, hr⟩ (opF C (lam ⟨r, hr⟩) i)) s =
          factorEnd C lam ⟨r, hr⟩
            (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (opF C (lam ⟨r, hr⟩) i) s) := by
        rw [dividedPowerB, dividedPowerB, map_smul, factorEnd_pow]
      rw [h2]
      have h3 := factorEnd_mem_piTensorIntegralForm C lam ⟨r, hr⟩
        (fun y hy => dividedPower_opF_mem_integralForm C (lam ⟨r, hr⟩) i s hy) h1
      have h4 := (Carrier.piTensorIntegralForm C lam).smul_mem ⟨_, ha⟩ h3
      rwa [laurent_smul_eq] at h4
    · rw [lowerGen_succ_of_le C lam i (not_lt.mp hr)]
      exact ih n hx

/-- The integral form of the tensor product is stable under the divided powers
`F_i^(n) = F_i^n / [n]_{q_i}!` of the operators `F_i`. -/
theorem dividedPower_piTensorF_mem_piTensorIntegralForm (i : I) (n : ℕ)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈ Carrier.piTensorIntegralForm
        C lam) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (Carrier.piTensorF C lam i) n x ∈ Carrier.piTensorIntegralForm C lam := by
  rw [← lowerGen_eq_piTensorF C lam le_rfl i]
  exact dividedPower_lowerGen_mem_piTensorIntegralForm C lam i l n hx

end Initial

section Snoc

variable {l : ℕ} (lam : Fin (l + 1) → I → ℕ)

/-- The operator `F_i` on the first `r ≤ l` factors does not touch the last of `l + 1`
factors. -/
theorem lowerGen_snocTensor (i : I) {r : ℕ} (hr : r ≤ l)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    lowerGen C lam r i
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (lowerGen C (fun m => lam m.castSucc) r i x) y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    rw [PiTensorProduct.snocTensor_tprod, lowerGen_tprod, lowerGen_tprod,
      Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc, map_sum,
      LinearMap.sum_apply, if_neg (by simpa using hr), add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m.val < r
    · rw [if_pos (by simpa using hm), if_pos hm, PiTensorProduct.snocTensor_tprod]
      congr 1
      funext m'
      cases m' using Fin.lastCases with
      | last =>
        have h1 : ¬ Fin.last l < m.castSucc := not_lt.mpr (Fin.le_last _)
        have h2 : Fin.last l ≠ m.castSucc := (Fin.castSucc_lt_last m).ne'
        have h3 : ¬ (Fin.last l).val < r := by simpa using hr
        simp only [h1, h2, h3, if_false, Fin.snoc_last]
      | cast k =>
        simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj, Fin.snoc_castSucc,
          Fin.val_castSucc]
    · rw [if_neg (by simpa using hm), if_neg hm, map_zero, LinearMap.zero_apply]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]

end Snoc

end IntegrableModule.RootForm

end QuantumGroup
