import Canon.Models.QuantumSl2H.HopfCounit
import Canon.Models.QuantumSl2H.Topological

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace HopfCoassoc

open Completed HopfAux

section Generic

attribute [local instance] Completed.psAlgebra

variable {B : Type*} [Ring B] [Algebra ℚ B] {A : Type*} [AddCommGroup A] [Module ℚ⟦X⟧ A]
  [IsHausdorff 𝔥 A]

/-- A `ℚ⟦h⟧`-linear map `B⟦h⟧ → A`, `A` h-adically separated, is determined on constants. -/
theorem linearMap_ext_C {ψ₁ ψ₂ : B⟦X⟧ →ₗ[ℚ⟦X⟧] A} (h : ∀ b, ψ₁ (C b) = ψ₂ (C b)) :
    ψ₁ = ψ₂ := by
  ext x
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := 𝔥) _ fun n => ?_
  rw [SModEq.zero]
  have hm := (Approx.self B).sub_part_mem n x
  set p := part (Approx.self B).incl n ((Approx.self B).toFun x)
  have e : ψ₁ p = ψ₂ p := by
    simp only [p, part, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (h _)
  have : ψ₁ x - ψ₂ x = ψ₁ (x - p) - ψ₂ (x - p) := by rw [map_sub, map_sub, e]; abel
  rw [this]
  exact sub_mem (map_mem_pow_smul_top ψ₁ hm) (map_mem_pow_smul_top ψ₂ hm)

end Generic

/-- `hⁿ (r • aⁿ) = (r hⁿ) • aⁿ` in `𝕌`. -/
theorem monomial_smul_pow (r : ℚ) (a : U) (n : ℕ) :
    (monomial n (r • a ^ n) : UU) = (monomial n r : ℚ⟦X⟧) • C a ^ n := by
  ext m
  rw [Topo.smul_eq, ← map_pow, coeff_mul_C, coeff_map, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [Algebra.smul_def]

/-- The `hᵏ` coefficient of `(r hⁿ) • C z` in `(U ⊗ U)⟦h⟧`. -/
theorem coeff_monomial_smul_C (r : ℚ) (n k : ℕ) (z : U ⊗[ℚ] U) :
    coeff k ((monomial n r : ℚ⟦X⟧) • (C z : UU2)) = if k = n then r • z else 0 := by
  show coeff k (PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) (monomial n r) * C z) = _
  rw [coeff_mul_C, coeff_map, coeff_monomial]
  split_ifs <;> simp [Algebra.smul_def]

/-- `Σ_{a+b=k} (sᵃ/a!) Hᵃ ⊗ (sᵇ/b!) Hᵇ = (sᵏ/k!) (H ⊗ 1 + 1 ⊗ H)ᵏ`. -/
theorem sum_antidiagonal_h2 (s : ℚ) (k : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ((s ^ p.1 / p.1.factorial : ℚ) • hU ^ p.1) ⊗ₜ[ℚ]
      ((s ^ p.2 / p.2.factorial : ℚ) • hU ^ p.2) = (s ^ k / k.factorial : ℚ) • h2 ^ k := by
  have hc : Commute (hU ⊗ₜ[ℚ] (1 : U)) (1 ⊗ₜ hU) := by
    simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hc.add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have hf := Nat.choose_mul_factorial_mul_factorial hmk
  have h1 : (k.factorial : ℚ) = k.choose m * m.factorial * (k - m).factorial := by
    exact_mod_cast hf.symm
  have h2' : s ^ k = s ^ m * s ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmk]
  rw [h1, h2']
  have h3 : (k.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmk).ne'
  field_simp

theorem liftU2_H_pow (n : ℕ) : liftU2 comulU (H ^ n) = C (h2 ^ n) := by
  rw [map_pow, (comul_eq_iff H _).1 comul_H, tau_prim_H, map_pow]

theorem coeff_liftU2_expH (s : ℚ) (k : ℕ) :
    coeff k (liftU2 comulU (expH s)) = ((s ^ k / k.factorial : ℚ) • h2 ^ k) := by
  have hd := Deform.UU_decomp (k + 1) (expH s)
  rw [show (X : UU) ^ (k + 1) * _ = ((X ^ (k + 1) : ℚ⟦X⟧) • _) by
    rw [Topo.smul_eq, map_pow, map_X]] at hd
  rw [hd, map_add, map_add, map_smul, map_sum, map_sum]
  have h0 : ∀ z : UU2, coeff k ((X ^ (k + 1) : ℚ⟦X⟧) • z) = 0 := fun z => by
    show coeff k (PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) (X ^ (k + 1)) * z) = 0
    rw [map_pow, map_X, coeff_X_pow_mul']
    simp
  rw [h0, add_zero]
  have hn : ∀ n, coeff k (liftU2 comulU (monomial n (coeff n (expH s)))) =
      if k = n then ((s ^ n / n.factorial : ℚ) • h2 ^ n) else 0 := fun n => by
    rw [show coeff n (expH s) = (s ^ n / n.factorial : ℚ) • hU ^ n from coeff_mk _ _,
      monomial_smul_pow, map_smul, show C hU = H from rfl, liftU2_H_pow,
      coeff_monomial_smul_C]
  simp only [hn]
  rw [Finset.sum_ite_eq]
  simp

/-- `Δ exp(s h H) = exp(s h H) ⊗ exp(s h H)`, in `(U ⊗ U)⟦h⟧`. -/
theorem liftU2_expH (s : ℚ) : liftU2 comulU (expH s) = conv U U (expH s) (expH s) := by
  ext k
  rw [coeff_liftU2_expH, coeff_conv, ← sum_antidiagonal_h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [show ∀ n, coeff n (expH s) = ((s ^ n / n.factorial : ℚ) • hU ^ n) from
    fun n => coeff_mk _ _]

/-- `Δ K = K ⊗ K`. -/
theorem comul_K : comul K = ιc _ (K ⊗ₜ K) := by
  rw [comul_eq_iff, tau_tmul]
  exact liftU2_expH _

/-- `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`. -/
theorem comul_Kinv : comul Kinv = ιc _ (Kinv ⊗ₜ Kinv) := by
  rw [comul_eq_iff, tau_tmul]
  exact liftU2_expH _

end HopfCoassoc

end UhSl2
