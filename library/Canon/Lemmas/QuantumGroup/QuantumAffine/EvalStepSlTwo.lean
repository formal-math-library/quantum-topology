/-
The rational series of the q-difference equation on a product of two evaluation modules.
-/
import Canon.Analysis.RationalSeries
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalRMatrixSlTwo
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.GeomSum

/-!
# The step series on the two highest weight vectors

For `q = 2` and the evaluation modules of spin `1/2` and `1` the logarithm of the operator of the
`q`-difference equation has on the two highest weight vectors the series of
`(1 - 64 ζ) (1 - ζ) / ((1 - 16 ζ) (1 - 4 ζ))`.  A series of operators with these eigenvalues can
take only two values there: that of the rational function, or `0` where it has a pole.

## Main results

* `QuantumAffine.value_expCoeff_zero`: the series of `exp 0 - 1` has the value `0`.
* `QuantumAffine.EvalRMatrix.expCoeff_topStep`: the coefficients on the highest weight vectors.
* `QuantumAffine.EvalRMatrix.value_apply_top`: the values.
-/

noncomputable section

open Polynomial TensorProduct LinearRecurrence

namespace QuantumGroup.QuantumAffine

/-- The exponential of zero has no higher coefficients. -/
theorem value_expCoeff_zero {U : Type*} [AddCommGroup U] [Module ℂ U] (A : ℕ → Module.End ℂ U)
    (h : ∀ m, m ≠ 0 → A m = 0) (u : ℂ) :
    RationalSeries.value (fun n : ℕ => expCoeff A (n + 1)) u = 0 := by
  have hz : (PowerSeries.mk fun m => if m = 0 then (0 : Module.End ℂ U) else A m) = 0 := by
    ext1 m
    rcases eq_or_ne m 0 with hm | hm <;> simp [hm, h]
  have e : (fun n : ℕ => expCoeff A (n + 1)) = fun _ => 0 := funext fun n => by
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hz]
    rcases l with _ | l <;> simp
  rw [e, RationalSeries.value]
  split_ifs <;> simp [RationalSeries.numerator, Polynomial.sum]

namespace EvalRMatrix

open EvalTensor

/-- The coefficients on the two highest weight vectors. -/
theorem expCoeff_topStep (a : ℕ → ℂ)
    (ha : ∀ m, m ≠ 0 → a m = ((16 : ℂ) ^ m - 1) * logValue 0 0 m) (n : ℕ) :
    expCoeff a (n + 1) = -(15 / 4) * ((16 : ℂ) ^ (n + 1) - 4 ^ (n + 1)) := by
  set b : ℕ → ℂ := fun m => (16 : ℂ) ^ m * (1 - 4 ^ m) / m
  set b' : ℕ → ℂ := fun m => (4 : ℂ) ^ m * (1 - 4⁻¹ ^ m) / m
  have hsum : expCoeff a (n + 1) = expCoeff (fun m => b m + b' m) (n + 1) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 3
    ext m
    simp only [PowerSeries.coeff_mk]
    split_ifs with hm
    · rfl
    · have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
      have h := natCast_mul_logValue 0 0 m hm
      simp [ratios, hm] at h
      apply mul_left_cancel₀ hm'
      rw [ha m hm, mul_left_comm, h]
      simp only [b, b', mul_add, mul_div_cancel₀ _ hm', inv_pow]
      field_simp
      ring
  have hf : ∀ N, ∑ p ∈ Finset.range (N + 1),
      (if p = 0 then 1 else (1 - 4) * (16 : ℂ) ^ p) * 4 ^ (N - p) =
        (4 : ℂ) ^ N - 4 * (16 ^ N - 4 ^ N) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun p => 4 *
        ((if p = 0 then 1 else (1 - 4) * (16 : ℂ) ^ p) * 4 ^ (N - p))) fun p hp => by
          rw [Nat.succ_sub (Finset.mem_range_succ_iff.1 hp), pow_succ]; ring,
        ← Finset.mul_sum, ih, if_neg N.succ_ne_zero, Nat.sub_self]
      ring
  rw [hsum, expCoeff_add]
  simp only [b, b',
      expCoeff_ratio _ (16 : ℂ) 4 (fun m hm => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm)),
    expCoeff_ratio _ (4 : ℂ) 4⁻¹ (fun m hm => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm))]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun p => (3 / 4) *
    ((if p = 0 then 1 else (1 - 4) * (16 : ℂ) ^ p) * 4 ^ (n + 1 - p))) fun p hp => by
      rw [if_neg (show n + 1 - p ≠ 0 by have := Finset.mem_range.1 hp; omega)]; ring,
    ← Finset.mul_sum, Nat.sub_self, if_pos rfl, if_neg n.succ_ne_zero]
  have h := hf (n + 1)
  rw [Finset.sum_range_succ, Nat.sub_self, if_neg n.succ_ne_zero] at h
  linear_combination (3 / 4 : ℂ) * h

/-- The two highest weight vectors give a non-zero vector. -/
theorem top_tmul_ne_zero : basis 0 ⊗ₜ[ℂ] spinBasis 0 ≠ 0 := fun h =>
  one_ne_zero (topCoord_apply.symm.trans (by rw [h, map_zero]))

/-- The values on the two highest weight vectors. -/
theorem value_apply_top (S : ℕ → Module.End ℂ (Factor ⊗[ℂ] Spin))
    (hS : ∀ n, S n (basis 0 ⊗ₜ spinBasis 0) =
      (-(15 / 4) * ((16 : ℂ) ^ (n + 1) - 4 ^ (n + 1))) • (basis 0 ⊗ₜ spinBasis 0))
    {u : ℂ} (h16 : u ≠ 16) (h4 : u ≠ 4) :
    RationalSeries.value S u (basis 0 ⊗ₜ spinBasis 0) = 0 ∨
      RationalSeries.value S u (basis 0 ⊗ₜ spinBasis 0) =
        (-45 * u / ((u - 16) * (u - 4))) • (basis 0 ⊗ₜ spinBasis 0) := by
  set x := basis 0 ⊗ₜ[ℂ] spinBasis 0
  rw [RationalSeries.value]
  split_ifs with h
  swap
  · exact Or.inl rfl
  obtain ⟨hg, hu⟩ := h.choose_spec
  set g := h.choose
  have hstar : ∀ f : ℂ[X], starProd f S x =
      (-(15 / 4) * (16 * f.eval 16 - 4 * f.eval 4)) • x := fun f => by
    simp only [starProd, eval_eq_sum, Polynomial.sum, LinearMap.sum_apply, LinearMap.smul_apply,
      hS, smul_smul, ← Finset.sum_smul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact congrArg (· • x) (Finset.sum_congr rfl fun k _ => by ring)
  have hz : ∀ i : ℕ, (-(15 / 4) * (16 * (X ^ i * g).eval 16 - 4 * (X ^ i * g).eval 4) : ℂ) = 0 :=
    fun i => by
      have h' := congrArg (fun f : Module.End ℂ _ => f x) (hg i)
      rw [hstar, LinearMap.zero_apply] at h'
      exact (smul_eq_zero.1 h').resolve_right top_tmul_ne_zero
  have h0 := hz 0
  have h1 := hz 1
  simp only [pow_zero, one_mul, pow_one, eval_mul, eval_X] at h0 h1
  have hg4 : g.eval 4 = 0 := by linear_combination (16 * h0 - h1) / 180
  have hg16 : g.eval 16 = 0 := by linear_combination -h0 / 60 + hg4 / 4
  right
  rw [LinearMap.smul_apply, RationalSeries.numerator, Polynomial.sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hS, smul_smul, ← Finset.sum_smul]
  refine congrArg (· • x) ?_
  have d16 : u - 16 ≠ 0 := sub_ne_zero.2 h16
  have d4 : u - 4 ≠ 0 := sub_ne_zero.2 h4
  have key : ∀ k : ℕ, ∑ r ∈ Finset.range k,
      u ^ (k - 1 - r) * (-(15 / 4) * ((16 : ℂ) ^ (r + 1) - 4 ^ (r + 1))) =
        -(15 / 4) * (16 * ((u ^ k - 16 ^ k) / (u - 16)) - 4 * ((u ^ k - 4 ^ k) / (u - 4))) := by
    intro k
    have e16 : (∑ r ∈ Finset.range k, (16 : ℂ) ^ r * u ^ (k - 1 - r)) * (u - 16) =
        u ^ k - 16 ^ k := by linear_combination -(geom_sum₂_mul (16 : ℂ) u k)
    have e4 : (∑ r ∈ Finset.range k, (4 : ℂ) ^ r * u ^ (k - 1 - r)) * (u - 4) =
        u ^ k - 4 ^ k := by linear_combination -(geom_sum₂_mul (4 : ℂ) u k)
    rw [← e16, ← e4, mul_div_cancel_right₀ _ d16, mul_div_cancel_right₀ _ d4, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_congr rfl fun k _ => by rw [key k]]
  have hsum : ∀ a : ℂ, ∑ k ∈ g.support, g.coeff k * a ^ k = g.eval a := fun a =>
    (eval_eq_sum (p := g) (x := a)).symm
  calc (g.eval u)⁻¹ * ∑ k ∈ g.support, g.coeff k *
        (-(15 / 4) * (16 * ((u ^ k - 16 ^ k) / (u - 16)) - 4 * ((u ^ k - 4 ^ k) / (u - 4))))
      = (g.eval u)⁻¹ * (-(15 / 4) * (16 * ((g.eval u - g.eval 16) / (u - 16)) -
          4 * ((g.eval u - g.eval 4) / (u - 4)))) := by
        rw [Finset.sum_congr rfl (g := fun k =>
          (-(15 / 4) * 16 / (u - 16)) * (g.coeff k * u ^ k) -
            (-(15 / 4) * 16 / (u - 16)) * (g.coeff k * 16 ^ k) -
            ((-(15 / 4) * 4 / (u - 4)) * (g.coeff k * u ^ k) -
            (-(15 / 4) * 4 / (u - 4)) * (g.coeff k * 4 ^ k))) fun k _ => by ring]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
        ring
    _ = -45 * u / ((u - 16) * (u - 4)) := by
        rw [hg4, hg16]
        field_simp
        ring

end EvalRMatrix

end QuantumGroup.QuantumAffine

end
