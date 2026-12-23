import Canon.Lemmas.QuantumGroup.IntegrableBraid
import Canon.Lemmas.QuantumGroup.IntegrableFormStable
import Canon.Lemmas.QuantumGroup.IntegralFormOperator

/-!
# The braid operators and the integral form of `V(λ)`

Lusztig's integral form `V_A(λ)` of an integrable highest weight module, over `A = ℤ[q, q⁻¹]`, is
stable under the divided powers of the `E_i` and of the `F_i` and under the projections onto the
weight spaces.  The braid operator `T_i` of the module and its inverse are sums of products of
these with coefficients `± q ^ k`, so they preserve the integral form as well.  No finiteness of
the Cartan datum is needed: a braid element is a finite sum, or zero.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.braidOp_mem_integralForm`,
  `QuantumGroup.IntegrableModule.RootForm.braidOpInv_mem_integralForm`: `T_i^{±1} V_A(λ) ⊆ V_A(λ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- A diagonal operator of `V(λ)` with coefficients in `ℤ[q, q⁻¹]` preserves Lusztig's integral
form. -/
private theorem diag_mem_integralForm (c : (I →₀ ℕ) → RatFunc ℚ)
    (hc : ∀ ν, c ν ∈ laurentSubalgebra ℤ ℚ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ integralForm C n) : diag C n c x ∈ integralForm C n := by
  have hx' := integralForm_le_integralWeightSpan C n hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hy1, ν, hy2⟩ := hy
    rw [diag_of_mem C n c hy2]
    exact (integralForm C n).smul_mem (⟨_, hc ν⟩ : laurentSubalgebra ℤ ℚ) hy1
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    have h : diag C n c (a • y) = a • diag C n c y := map_smul (diag C n c) (a : RatFunc ℚ) y
    rw [h]
    exact Submodule.smul_mem _ a hy

/-- A term of a braid element of operators preserving Lusztig's integral form of `V(λ)`, at a
parameter whose integer powers lie in `ℤ[q, q⁻¹]`, preserves the integral form. -/
private theorem braidTerm_mem_integralForm {v : (RatFunc ℚ)ˣ}
    (hv : ∀ m : ℤ, ((v ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ)
    {e f : ℕ → Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n)}
    {P : ℤ → Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n)}
    (he : ∀ (a : ℕ), ∀ x ∈ integralForm C n, e a x ∈ integralForm C n)
    (hf : ∀ (a : ℕ), ∀ x ∈ integralForm C n, f a x ∈ integralForm C n)
    (hP : ∀ (m : ℤ), ∀ x ∈ integralForm C n, P m x ∈ integralForm C n)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ integralForm C n) (a b c : ℕ) :
    braidTerm v e f P a b c x ∈ integralForm C n := by
  rw [braidTerm, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply]
  exact (integralForm C n).smul_mem
    (⟨_, mul_mem (pow_mem (neg_mem (one_mem _)) _) (hv _)⟩ : laurentSubalgebra ℤ ℚ)
    (he _ _ (hf _ _ (he _ _ (hP _ _ hx))))

/-- The projections of `V(λ)` onto the sums of the weight spaces with a given value of
`⟨h_i, ·⟩` preserve Lusztig's integral form. -/
private theorem coordProj_mem_integralForm (i : I) (m : ℤ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ integralForm C n) : coordProj C n i m x ∈ integralForm C n := by
  refine diag_mem_integralForm C n _ (fun ν => ?_) hx
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- Lusztig's integral form of `V(λ)` is stable under the braid operator `T_i`. -/
theorem braidOp_mem_integralForm (i : I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ integralForm C n) : braidOp C n i x ∈ integralForm C n := by
  refine finsum_induction (· ∈ integralForm C n) (zero_mem _) (fun _ _ => add_mem) fun t =>
    braidTerm_mem_integralForm C n (fun m => ?_)
      (fun a y hy => dividedPower_opE_mem_integralForm C n i a hy)
      (fun a y hy => dividedPower_opF_mem_integralForm C n i a hy)
      (fun m y hy => coordProj_mem_integralForm C n i m hy) hx _ _ _
  rw [LusztigAlgebraB.val_mk0_X_pow_zpow]
  exact X_zpow_mem_laurentSubalgebra _

/-- Lusztig's integral form of `V(λ)` is stable under the inverse of the braid operator `T_i`. -/
theorem braidOpInv_mem_integralForm (i : I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ integralForm C n) : braidOpInv C n i x ∈ integralForm C n := by
  refine finsum_induction (· ∈ integralForm C n) (zero_mem _) (fun _ _ => add_mem) fun t =>
    braidTerm_mem_integralForm C n (fun m => ?_)
      (fun a y hy => dividedPower_opF_mem_integralForm C n i a hy)
      (fun a y hy => dividedPower_opE_mem_integralForm C n i a hy)
      (fun m y hy => coordProj_mem_integralForm C n i (-m) hy) hx _ _ _
  rw [inv_zpow', LusztigAlgebraB.val_mk0_X_pow_zpow]
  exact X_zpow_mem_laurentSubalgebra _

end IntegrableModule.RootForm

end QuantumGroup
