/-
Operators on Lusztig's integral form of an integrable highest weight module.
-/
import Canon.Lemmas.QuantumGroup.BarOperator
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.Loop.TensorModule
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Operators on the integral form of `V(λ)`

Lusztig's integral form `QuantumGroup.IntegrableModule.RootForm.integralForm C n` of `V(λ)` over
`ℤ[q, q⁻¹]` is spanned by weight vectors; hence it is stable under `K_i` and `K_i⁻¹`, and it is
stable under `F_i` and, by the commutation of `E_i` with the divided powers of the `F_j`, under
`E_i` (`opE_mem_integralForm`).  The generators of the quantum group `QuantumGroup.Uq` of the
root lattice act on `V(λ)` by these operators (`lsmul_E`, `lsmul_F`, `lsmul_K_root`,
`lsmul_K_neg_root`), and a pure tensor of elements of the quantum group acts on a tensor product
of modules `V(λ_m)` factor by factor (`piTensorHomMap₂_lsmul_tprod`).  The file also contains
two maps on the tensor product over `ℚ(q)` of a family of modules `V(λ_m)`: the coefficient of
the tensor product of the highest weight vectors (`piTensorCounit`) and the natural map from the
tensor product over `ℤ[q, q⁻¹]` of the integral forms (`integralPiTensorMap`).
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

section IntegralForm

/-- The powers of `q` with integer exponents are Laurent polynomials. -/
theorem X_zpow_mem_laurentSubalgebra (e : ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ e ∈ laurentSubalgebra ℤ ℚ := by
  have hX : (RatFunc.X : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
    Algebra.subset_adjoin (Or.inl (by simp))
  have hXinv := inv_X_mem_laurentSubalgebra ℤ
  induction e using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact one_mem _
  | succ k ih =>
    rw [zpow_add_one₀ RatFunc.X_ne_zero]
    exact mul_mem ih hX
  | pred k ih =>
    rw [zpow_sub_one₀ RatFunc.X_ne_zero]
    exact mul_mem ih hXinv

/-- Lusztig's integral form of `V(λ)` is stable under `F_i`. -/
theorem opF_mem_integralForm (i : I) {x : IntegrableModule.RootForm C n} (hx : x ∈ integralForm C n) :
    opF C n i x ∈ integralForm C n :=
  smul_mem_dividedPowerSpan C n _ (LusztigAlgebraB.theta_mem_integralForm C _ i) hx

/-- Lusztig's integral form of `V(λ)` is stable under the divided powers
`F_i^(m) = F_i^m / [m]_{q_i}!`. -/
theorem dividedPower_opF_mem_integralForm (i : I) (m : ℕ) {y : IntegrableModule.RootForm C n}
    (hy : y ∈ integralForm C n) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) m y ∈
      integralForm C n := by
  have h : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) m y =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • y := by
    rw [dividedPowerB, dividedPowerB, LinearMap.smul_apply, opF_pow_apply, smul_assoc]
  rw [h]
  exact smul_mem_dividedPowerSpan C n _
    (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i m) hy

/-- `K_i⁻¹ F_i = q_i² F_i K_i⁻¹` on `V(λ)`. -/
theorem opKInv_mul_opF (i : I) :
    opKInv C n i * opF C n i =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) ^ 2 • (opF C n i * opKInv C n i) := by
  ext x
  have hp : C.pairing i i = ((2 * C.d i : ℕ) : ℤ) := by
    rw [CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, opKInv_opF_pair, hp,
    zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, ← pow_mul, mul_comm 2]

/-- The span over `ℤ[q, q⁻¹]` of the weight vectors in Lusztig's integral form of `V(λ)`. -/
noncomputable def integralWeightSpan : Submodule (laurentSubalgebra ℤ ℚ) (IntegrableModule.RootForm C n) :=
  Submodule.span (laurentSubalgebra ℤ ℚ)
    {x | x ∈ integralForm C n ∧ ∃ ν, x ∈ weightSpace C n ν}

/-- The span of the integral weight vectors is stable under the integral form of `f`. -/
theorem smul_mem_integralWeightSpan {P : LusztigAlgebraB C}
    (hP : P ∈ LusztigAlgebraB.integralForm C) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ integralWeightSpan C n) : P • x ∈ integralWeightSpan C n := by
  induction hP using Algebra.adjoin_induction generalizing x with
  | mem P hP =>
    obtain ⟨i, m, rfl⟩ := hP
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨hy1, ν, hy2⟩ := hy
      refine Submodule.subset_span ⟨smul_mem_dividedPowerSpan C n _
        (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i m) hy1, ?_⟩
      have hpow : ∀ k : ℕ, LusztigAlgebraB.theta C i ^ k • y ∈
          weightSpace C n (ν + Finsupp.single i k) := by
        intro k
        induction k with
        | zero => rwa [pow_zero, one_smul, Finsupp.single_zero, add_zero]
        | succ k ih =>
          rw [pow_succ', mul_smul, Finsupp.single_add, ← add_assoc]
          exact theta_smul_mem_weightSpace C n i ih
      refine ⟨ν + Finsupp.single i m, ?_⟩
      rw [dividedPowerB, smul_assoc]
      exact Submodule.smul_mem _ _ (hpow m)
    | zero =>
      rw [smul_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [smul_add]
      exact add_mem hy hz
    | smul a y _ hy =>
      rw [smul_comm]
      exact Submodule.smul_mem _ a hy
  | algebraMap r =>
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ r hx
  | add P Q _ _ hP hQ =>
    rw [add_smul]
    exact add_mem (hP hx) (hQ hx)
  | mul P Q _ _ hP hQ =>
    rw [mul_smul]
    exact hP (hQ hx)

/-- Lusztig's integral form of `V(λ)` is spanned over `ℤ[q, q⁻¹]` by its weight vectors. -/
theorem integralForm_le_integralWeightSpan : integralForm C n ≤ integralWeightSpan C n := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨P, hP, rfl⟩
  refine smul_mem_integralWeightSpan C n hP (Submodule.subset_span ⟨?_, 0, ?_⟩)
  · exact vector_mem_dividedPowerSpan C n _
  · exact vector_mem_weightSpace C n

/-- Lusztig's integral form of `V(λ)` is stable under `K_i⁻¹`. -/
theorem opKInv_mem_integralForm (i : I) {x : IntegrableModule.RootForm C n} (hx : x ∈ integralForm C n) :
    opKInv C n i x ∈ integralForm C n := by
  have hx' := integralForm_le_integralWeightSpan C n hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hy1, ν, hy2⟩ := hy
    rw [opKInv_of_mem_weightSpace C n i hy2, ← zpow_neg]
    exact (integralForm C n).smul_mem
      (⟨_, X_zpow_mem_laurentSubalgebra _⟩ : laurentSubalgebra ℤ ℚ) hy1
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    have h : opKInv C n i (a • y) = a • opKInv C n i y := map_smul (opKInv C n i) (a : RatFunc ℚ) y
    rw [h]
    exact Submodule.smul_mem _ a hy

/-- Lusztig's integral form of `V(λ)` is stable under `K_i`. -/
theorem opK_mem_integralForm (i : I) {x : IntegrableModule.RootForm C n} (hx : x ∈ integralForm C n) :
    opK C n i x ∈ integralForm C n := by
  have hx' := integralForm_le_integralWeightSpan C n hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hy1, ν, hy2⟩ := hy
    rw [opK_of_mem_weightSpace C n i hy2]
    exact (integralForm C n).smul_mem
      (⟨_, X_zpow_mem_laurentSubalgebra _⟩ : laurentSubalgebra ℤ ℚ) hy1
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    have h : opK C n i (a • y) = a • opK C n i y := map_smul (opK C n i) (a : RatFunc ℚ) y
    rw [h]
    exact Submodule.smul_mem _ a hy

end IntegralForm

section Raise

/-- `E_i θ_j^(m) = θ_j^(m) E_i` on `V(λ)` for `j ≠ i`. -/
theorem opE_dividedPower_smul_of_ne {i j : I} (h : j ≠ i) (m : ℕ) (x : IntegrableModule.RootForm C n) :
    opE C n i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (LusztigAlgebraB.theta C j) m • x) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (LusztigAlgebraB.theta C j) m • opE C n i x := by
  rw [dividedPower_eq_inv_smul, smul_assoc, smul_assoc, map_smul]
  congr 1
  induction m with
  | zero => rw [pow_zero, one_smul, one_smul]
  | succ m ih => rw [pow_succ', mul_smul, mul_smul, opE_theta_smul_of_ne C n h, ih]

/-- `E_i (θ_i^(m+1) • u) = θ_i^(m+1) • E_i u + [l - m]_(q_i) θ_i^(m) • u` when
`K_i u = q_i ^ l • u`. -/
theorem opE_dividedPower_succ_smul_add (i : I) {l : ℤ} {u : IntegrableModule.RootForm C n}
    (hK : opK C n i u =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ l : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • u) (m : ℕ) :
    opE C n i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) (m + 1) • u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (m + 1) • opE C n i u +
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (l - m) •
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) m • u) := by
  have h := Crystal.raise_pow_lower_succ (opK_opF_of_eigen C n i)
    (fun m x hx => opE_opF_sub C n i hx) hK m
  rw [opF_pow_apply, opF_pow_apply, opF_pow_apply] at h
  rw [dividedPower_eq_inv_smul, dividedPower_eq_inv_smul, smul_assoc, smul_assoc, smul_assoc,
    map_smul, h, smul_add, smul_smul, smul_smul, qFactorial_succ]
  congr 2
  have h1 := qInt_X_pow_ne_zero (C.d_pos i) m
  have h2 := qFactorial_X_pow_ne_zero (C.d_pos i) m
  field_simp

/-- The quantum integers at `q_i = q ^ d` are Laurent polynomials with integer coefficients. -/
theorem qInt_X_pow_mem_laurentSubalgebra (d : ℕ) (a : ℤ) :
    qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) a ∈ laurentSubalgebra ℤ ℚ := by
  refine qInt_mem (laurentSubalgebra ℤ ℚ) _ ?_ ?_ a
  · rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast]
    exact X_zpow_mem_laurentSubalgebra _
  · rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← zpow_natCast, ← zpow_neg]
    exact X_zpow_mem_laurentSubalgebra _

/-- The span over `ℤ[q, q⁻¹]` of the weight vectors in Lusztig's integral form of `V(λ)` that
all the operators `E_i` send into the integral form. -/
noncomputable def integralRaiseSpan : Submodule (laurentSubalgebra ℤ ℚ) (IntegrableModule.RootForm C n) :=
  Submodule.span (laurentSubalgebra ℤ ℚ)
    {x | x ∈ integralForm C n ∧ (∃ ν, x ∈ weightSpace C n ν) ∧
      ∀ i, opE C n i x ∈ integralForm C n}

/-- The span of the integral weight vectors that the `E_i` keep integral is stable under the
integral form of `f`. -/
theorem smul_mem_integralRaiseSpan {P : LusztigAlgebraB C}
    (hP : P ∈ LusztigAlgebraB.integralForm C) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ integralRaiseSpan C n) : P • x ∈ integralRaiseSpan C n := by
  induction hP using Algebra.adjoin_induction generalizing x with
  | mem P hP =>
    obtain ⟨j, m, rfl⟩ := hP
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨hy1, ⟨ν, hy2⟩, hy3⟩ := hy
      refine Submodule.subset_span ⟨smul_mem_dividedPowerSpan C n _
        (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ j m) hy1,
        ⟨ν + Finsupp.single j m, dividedPower_theta_smul_mem_weightSpace C n j m hy2⟩,
        fun i => ?_⟩
      by_cases hji : j = i
      · subst hji
        cases m with
        | zero =>
          rw [dividedPower_zero, one_smul]
          exact hy3 j
        | succ m =>
          rw [opE_dividedPower_succ_smul_add C n j
            (opK_eq_val_zpow_of_mem_weightSpace C n j hy2) m]
          refine add_mem (smul_mem_dividedPowerSpan C n _
            (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ j (m + 1)) (hy3 j)) ?_
          exact (integralForm C n).smul_mem
            (⟨_, qInt_X_pow_mem_laurentSubalgebra (C.d j) _⟩ : laurentSubalgebra ℤ ℚ)
            (smul_mem_dividedPowerSpan C n _
              (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ j m) hy1)
      · rw [opE_dividedPower_smul_of_ne C n hji]
        exact smul_mem_dividedPowerSpan C n _
          (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ j m) (hy3 i)
    | zero =>
      rw [smul_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [smul_add]
      exact add_mem hy hz
    | smul a y _ hy =>
      rw [smul_comm]
      exact Submodule.smul_mem _ a hy
  | algebraMap r =>
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ r hx
  | add P Q _ _ hP hQ =>
    rw [add_smul]
    exact add_mem (hP hx) (hQ hx)
  | mul P Q _ _ hP hQ =>
    rw [mul_smul]
    exact hP (hQ hx)

/-- Lusztig's integral form of `V(λ)` is spanned over `ℤ[q, q⁻¹]` by weight vectors that the
operators `E_i` send into the integral form. -/
theorem integralForm_le_integralRaiseSpan : integralForm C n ≤ integralRaiseSpan C n := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨P, hP, rfl⟩
  refine smul_mem_integralRaiseSpan C n hP (Submodule.subset_span ⟨?_, ⟨0, ?_⟩, fun i => ?_⟩)
  · exact vector_mem_dividedPowerSpan C n _
  · exact vector_mem_weightSpace C n
  · rw [opE_vector]
    exact zero_mem _

/-- Lusztig's integral form of `V(λ)` is stable under `E_i`. -/
theorem opE_mem_integralForm (i : I) {x : IntegrableModule.RootForm C n} (hx : x ∈ integralForm C n) :
    opE C n i x ∈ integralForm C n := by
  have hx' := integralForm_le_integralRaiseSpan C n hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hy.2.2 i
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    have h : opE C n i (a • y) = a • opE C n i y := map_smul (opE C n i) (a : RatFunc ℚ) y
    rw [h]
    exact Submodule.smul_mem _ a hy

end Raise

section Generators

/-- The generator `E_i` of the quantum group acts on `V(λ)` by the operator `opE`. -/
theorem lsmul_E (i : I) :
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n)
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i) = opE C n i :=
  LinearMap.ext fun x =>
    LinearMap.congr_fun (rep_E C n (RootDatum.rootLattice C) (rootWeight_root C n) i) x

/-- The generator `F_i` of the quantum group acts on `V(λ)` by the operator `opF`. -/
theorem lsmul_F (i : I) :
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i) = opF C n i :=
  LinearMap.ext fun x =>
    LinearMap.congr_fun (rep_F C n (RootDatum.rootLattice C) (rootWeight_root C n) i) x

/-- The generator `K_μ` of the quantum group at the simple root `μ = α_i` acts on `V(λ)` by the
operator `opK`. -/
theorem lsmul_K_root (i : I) :
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n)
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) = opK C n i :=
  LinearMap.ext fun x =>
    LinearMap.congr_fun (rep_K_root C n (RootDatum.rootLattice C) (rootWeight_root C n) i) x

/-- The generator `K_μ` of the quantum group at `μ = -α_i` acts on `V(λ)` by the operator
`opKInv`. -/
theorem lsmul_K_neg_root (i : I) :
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n)
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) = opKInv C n i := by
  refine LinearMap.ext fun x => ?_
  refine (LinearMap.congr_fun
    (rep_K C n (RootDatum.rootLattice C) (rootWeight_root C n) _) x).trans ?_
  rw [opTorus_neg_root C n (RootDatum.rootLattice C) (rootWeight_root C n) i]

/-- The generator `F_i` of the quantum group acts on a vector of `V(λ)` by the operator `opF`. -/
theorem F_smul (i : I) (x : IntegrableModule.RootForm C n) :
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • x = opF C n i x :=
  LinearMap.congr_fun (lsmul_F C n i) x

end Generators

section TensorPower

variable {C} {l : ℕ} (lam : Fin l → I → ℕ)

/-- A pure tensor `u₁ ⊗ ⋯ ⊗ u_ℓ` of elements of `U_q(𝔤)` acts on the tensor product of the
modules by `u_m` on the factor `m`. -/
theorem piTensorHomMap₂_lsmul_tprod
    (u : Fin l → Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) :
    PiTensorProduct.piTensorHomMap₂
        (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))).toLinearMap)
        (PiTensorProduct.tprod (RatFunc ℚ) u) =
      PiTensorProduct.map fun m =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)) (u m) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod]
  exact PiTensorProduct.piTensorHomMap₂_tprod_tprod_tprod _ _ _

end TensorPower

section Functional

/-- `q ^ k - q ^ (-k)` is not zero for `k ≠ 0`. -/
theorem X_pow_sub_inv_ne_zero {k : ℕ} (hk : k ≠ 0) :
    (RatFunc.X : RatFunc ℚ) ^ k - ((RatFunc.X : RatFunc ℚ) ^ k)⁻¹ ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : RatFunc ℚ) ^ k = ((RatFunc.X : RatFunc ℚ) ^ k)⁻¹ := sub_eq_zero.mp h
  have h2 : (RatFunc.X : RatFunc ℚ) ^ (k + k) = 1 := by
    rw [pow_add]
    nth_rewrite 2 [h1]
    exact mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero)
  exact LusztigFree.X_pow_ne_one (by omega) h2

/-- `K_i⁻¹ v_λ = q_i ^ (-n i) • v_λ`. -/
theorem opKInv_vector (i : I) :
    opKInv C n i (vector C n) = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹ • vector C n := by
  have h := opKInv_opK C n i (vector C n)
  rw [opK_vector, map_smul] at h
  rw [eq_inv_smul_iff₀ (pow_ne_zero _ RatFunc.X_ne_zero)]
  exact h

/-- The quantum integer `[n i]_{q_i}` is not zero when `n i ≥ 1`. -/
theorem qInt_ne_zero (i : I) (h : 1 ≤ n i) :
    ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹) ≠ 0 := by
  have hd := C.d_pos i
  refine mul_ne_zero (inv_ne_zero (X_pow_sub_inv_ne_zero (by omega))) (X_pow_sub_inv_ne_zero ?_)
  exact Nat.mul_ne_zero (by omega) (by omega)

/-- The coefficient of `v_λ` in `F_i x` is zero. -/
theorem counit_opF (i : I) (x : IntegrableModule.RootForm C n) : counit C n (opF C n i x) = 0 :=
  counit_theta_smul C n i x

/-- The functional giving the coefficient of `v_λ` in `E_i x`. -/
noncomputable def lowCoeff (i : I) : IntegrableModule.RootForm C n →ₗ[RatFunc ℚ] RatFunc ℚ :=
  counit C n ∘ₗ opE C n i

/-- The functional `lowCoeff` vanishes on the highest weight vector. -/
theorem lowCoeff_vector (i : I) : lowCoeff C n i (vector C n) = 0 := by
  rw [lowCoeff, LinearMap.comp_apply, opE_vector, map_zero]

/-- The functional `lowCoeff` takes the value `[n i]_{q_i}` on `F_i v_λ`. -/
theorem lowCoeff_opF_vector (i : I) :
    lowCoeff C n i (opF C n i (vector C n)) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹) := by
  rw [lowCoeff, LinearMap.comp_apply, opE_opF_vector, map_smul, counit_vector, smul_eq_mul,
    mul_one]

end Functional

section PiTensor

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The tensor product of a family of linear functionals: it sends `x₁ ⊗ ⋯ ⊗ x_ℓ` to the
product of the values `φ_m (x_m)`. -/
noncomputable def piTensorFunctional
    (φ : ∀ m, IntegrableModule.RootForm C (lam m) →ₗ[RatFunc ℚ] RatFunc ℚ) :
    (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra (RatFunc ℚ) (Fin l) (RatFunc ℚ)).compLinearMap φ)

/-- The value of a tensor product of functionals on a pure tensor. -/
theorem piTensorFunctional_tprod (φ : ∀ m, IntegrableModule.RootForm C (lam m) →ₗ[RatFunc ℚ] RatFunc ℚ)
    (y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    piTensorFunctional C lam φ (PiTensorProduct.tprod (RatFunc ℚ) y) = ∏ m, φ m (y m) := by
  rw [piTensorFunctional, PiTensorProduct.lift.tprod]
  rfl

/-- The tensor product of the functionals giving the coefficient of the highest weight vector:
it sends `x₁ ⊗ ⋯ ⊗ x_ℓ` to the product of the coefficients of `v_{λ_m}` in `x_m`. -/
noncomputable def piTensorCounit :
    (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ :=
  piTensorFunctional C lam fun m => counit C (lam m)

/-- The value of `piTensorCounit` on a pure tensor. -/
theorem piTensorCounit_tprod (y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    piTensorCounit C lam (PiTensorProduct.tprod (RatFunc ℚ) y) = ∏ m, counit C (lam m) (y m) :=
  piTensorFunctional_tprod C lam _ y

/-- The natural map from the tensor product over `ℤ[q, q⁻¹]` of the integral forms of the
factors to the tensor product over `ℚ(q)` of the modules `V(λ_m)`: it sends `x₁ ⊗ ⋯ ⊗ x_ℓ` to
`x₁ ⊗ ⋯ ⊗ x_ℓ`. -/
noncomputable def integralPiTensorMap :
    (⨂[laurentSubalgebra ℤ ℚ] m, integralForm C (lam m)) →ₗ[laurentSubalgebra ℤ ℚ]
      ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m) :=
  PiTensorProduct.lift
    (((PiTensorProduct.tprod (RatFunc ℚ)).restrictScalars (laurentSubalgebra ℤ ℚ)).compLinearMap
      fun m => (integralForm C (lam m)).subtype)

/-- The natural map sends a pure tensor of integral vectors to the same pure tensor. -/
theorem integralPiTensorMap_tprod (y : ∀ m, integralForm C (lam m)) :
    integralPiTensorMap C lam (PiTensorProduct.tprod (laurentSubalgebra ℤ ℚ) y) =
      PiTensorProduct.tprod (RatFunc ℚ) fun m => (y m : IntegrableModule.RootForm C (lam m)) := by
  rw [integralPiTensorMap, PiTensorProduct.lift.tprod]
  rfl

end PiTensor

section Two

variable (lam : Fin 2 → I → ℕ)

/-- The functional on two factors that reads off the coefficient of `F_i v ⊗ v'`: the
coefficient of `v` in `E_i x` on the first factor times the coefficient of `v'` on the second. -/
noncomputable def lowCoeffTwo (i : I) :
    (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ :=
  piTensorFunctional C lam fun m => if m = 0 then lowCoeff C (lam m) i else counit C (lam m)

/-- The functional `lowCoeffTwo` takes the value `[⟨h_i, λ₁⟩]_{q_i}` on `F_i v ⊗ v'`. -/
theorem lowCoeffTwo_update_zero (i : I) :
    lowCoeffTwo C lam i (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i (vector C (lam 0))))) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i))⁻¹) := by
  rw [lowCoeffTwo, piTensorFunctional_tprod, Fin.prod_univ_two]
  simp [lowCoeff_opF_vector, counit_vector]

/-- The functional `lowCoeffTwo` vanishes on `v ⊗ F_i v'`. -/
theorem lowCoeffTwo_update_one (i : I) :
    lowCoeffTwo C lam i (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 1 (opF C (lam 1) i (vector C (lam 1))))) =
      0 := by
  rw [lowCoeffTwo, piTensorFunctional_tprod, Fin.prod_univ_two]
  simp [lowCoeff_vector]

end Two

end IntegrableModule.RootForm

end QuantumGroup
