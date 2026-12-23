/-
The q-Shapovalov form on Lusztig's integral form of an integrable highest weight module.
-/
import Canon.Lemmas.QuantumGroup.Shapovalov
import Canon.Lemmas.QuantumGroup.IntegrableFormStable
import Canon.Lemmas.QuantumGroup.IntegralFormOperator

/-!
# The q-Shapovalov form on Lusztig's integral form

Let `V_A(λ) = U_A⁻ • v_λ` be Lusztig's integral form of the integrable highest weight module
`V(λ)` over `A = ℤ[q, q⁻¹]`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.shapovalov_mem_laurentSubalgebra`: the q-Shapovalov form
takes
  values in `ℤ[q, q⁻¹]` on `V_A(λ)`.  The adjoint of the divided power `F_i^(m)` is
  `q_i ^ (-m²) K_i ^ m E_i^(m)`, which preserves `V_A(λ)`, and `⟨v_λ, y⟩` is the coefficient of
  `v_λ` in `y`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- `⟨F_i ^ m x, y⟩ = ⟨x, (q_i⁻¹ K_i E_i) ^ m y⟩`. -/
theorem shapovalov_opF_pow (i : I) (m : ℕ) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n ((opF C n i ^ m) x) y =
      Carrier.shapovalov C n x
        (((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (opK C n i * opE C n i)) ^ m) y) := by
  induction m generalizing x with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, shapovalov_opF, pow_succ', Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.mul_apply]

/-- `E_i K_i ^ m = q_i ^ (-2 m) K_i ^ m E_i` as operators of `V(λ)`. -/
theorem opE_mul_opK_pow (i : I) (m : ℕ) :
    opE C n i * opK C n i ^ m =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * m))⁻¹ • (opK C n i ^ m * opE C n i) := by
  have hQ : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h1 : opE C n i * opK C n i =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • (opK C n i * opE C n i) := by
    have h := opK_mul_opE C n i
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, zpow_ofNat] at h
    rw [h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hQ), one_smul]
  induction m with
  | zero => rw [pow_zero, mul_one, one_mul, mul_zero, pow_zero, inv_one, one_smul]
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul,
      ← mul_assoc, ← mul_inv, ← pow_add, Nat.mul_succ]

/-- `(q_i⁻¹ K_i E_i) ^ m = q_i ^ (-m²) K_i ^ m E_i ^ m` as operators of `V(λ)`. -/
theorem inv_smul_opK_mul_opE_pow (i : I) (m : ℕ) :
    (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (opK C n i * opE C n i)) ^ m =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (m ^ 2))⁻¹ • (opK C n i ^ m * opE C n i ^ m) := by
  have hQ : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  induction m with
  | zero => simp
  | succ m ih =>
    have hop : opK C n i * (opK C n i ^ m * opE C n i * opE C n i ^ m) =
        opK C n i ^ (m + 1) * opE C n i ^ (m + 1) := by
      rw [pow_succ', pow_succ']
      simp only [mul_assoc]
    have hsc : ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ *
        (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ m ^ 2)⁻¹ *
          (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * m))⁻¹ =
        (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (m + 1) ^ 2)⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← pow_succ', ← pow_add]
      congr 2
      ring
    rw [pow_succ', ih, smul_mul_smul_comm, mul_assoc, ← mul_assoc (opE C n i), opE_mul_opK_pow,
      smul_mul_assoc, mul_smul_comm, smul_smul, hop, hsc]

/-- The adjoint of the divided power `F_i^(m)` for the q-Shapovalov form preserves Lusztig's
integral form: `(q_i⁻¹ K_i E_i) ^ m / [m]_{q_i}!` maps `V_A(λ)` to itself. -/
theorem inv_qFactorial_smul_adjoint_pow_mem_integralForm (i : I) (m : ℕ)
    {y : IntegrableModule.RootForm C n} (hy : y ∈ integralForm C n) :
    ((qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) m :
        RatFunc ℚ))⁻¹ •
      ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (opK C n i * opE C n i)) ^ m) y ∈
        integralForm C n := by
  have hK : ∀ (k : ℕ) {z : IntegrableModule.RootForm C n}, z ∈ integralForm C n →
      (opK C n i ^ k) z ∈ integralForm C n := by
    intro k
    induction k with
    | zero =>
      intro z hz
      rwa [pow_zero, Module.End.one_apply]
    | succ k ih =>
      intro z hz
      rw [pow_succ, Module.End.mul_apply]
      exact ih (opK_mem_integralForm C n i hz)
  have h := hK m (dividedPower_opE_mem_integralForm C n i m hy)
  rw [dividedPower_eq_inv_smul, LinearMap.smul_apply, map_smul] at h
  have hs : ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (m ^ 2))⁻¹ : RatFunc ℚ) ∈
      laurentSubalgebra ℤ ℚ := by
    have h1 := X_zpow_mem_laurentSubalgebra (-((C.d i * m ^ 2 : ℕ) : ℤ))
    rwa [zpow_neg, zpow_natCast, pow_mul] at h1
  have h2 := (integralForm C n).smul_mem (⟨_, hs⟩ : laurentSubalgebra ℤ ℚ) h
  rw [inv_smul_opK_mul_opE_pow, LinearMap.smul_apply, Module.End.mul_apply, smul_comm]
  exact h2

/-- If `⟨x, y⟩` is a Laurent polynomial with integer coefficients for every `y` in Lusztig's
integral form of `V(λ)`, the same holds for `P • x` with `P` in the integral form of `f`. -/
theorem shapovalov_smul_mem_laurentSubalgebra {P : LusztigAlgebraB C}
    (hP : P ∈ LusztigAlgebraB.integralForm C) {x : IntegrableModule.RootForm C n}
    (hx : ∀ y ∈ integralForm C n, Carrier.shapovalov C n x y ∈ laurentSubalgebra ℤ ℚ)
    {y : IntegrableModule.RootForm C n} (hy : y ∈ integralForm C n) :
    Carrier.shapovalov C n (P • x) y ∈ laurentSubalgebra ℤ ℚ := by
  induction hP using Algebra.adjoin_induction generalizing x y with
  | mem P hP =>
    obtain ⟨i, m, rfl⟩ := hP
    rw [dividedPower_eq_inv_smul, smul_assoc, ← opF_pow_apply, shapovalov_smul_left,
      shapovalov_opF_pow, map_inv₀, LusztigAlgebraB.ratFuncBar_qFactorial, ← shapovalov_smul_right]
    exact hx _ (inv_qFactorial_smul_adjoint_pow_mem_integralForm C n i m hy)
  | algebraMap r =>
    rw [algebraMap_smul]
    have h : (r • x : IntegrableModule.RootForm C n) = (r : RatFunc ℚ) • x := rfl
    rw [h, shapovalov_smul_left]
    exact mul_mem (ratFuncBar_mem_laurentSubalgebra_int r.2) (hx y hy)
  | add P Q _ _ hP hQ =>
    rw [add_smul, map_add, LinearMap.add_apply]
    exact add_mem (hP hx hy) (hQ hx hy)
  | mul P Q _ _ hP hQ =>
    rw [mul_smul]
    exact hP (fun z hz => hQ hx hz) hy

/-- **The q-Shapovalov form takes values in `ℤ[q, q⁻¹]` on Lusztig's integral form** `V_A(λ)` of
the integrable highest weight module `V(λ)`. -/
theorem shapovalov_mem_laurentSubalgebra {x y : IntegrableModule.RootForm C n}
    (hx : x ∈ integralForm C n) (hy : y ∈ integralForm C n) :
    Carrier.shapovalov C n x y ∈ laurentSubalgebra ℤ ℚ := by
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n _ hx
  refine shapovalov_smul_mem_laurentSubalgebra C n hP (fun z hz => ?_) hy
  rw [shapovalov_vector_left]
  exact counit_mem_of_mem_dividedPowerSpan C n _ hz

end IntegrableModule.RootForm

end QuantumGroup
