import Canon.Other.Proofs.Lemmas.Analysis.SimplePole
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Invertibility of the normalised solution at a simple pole

The series solving the transposed equation is a two-sided inverse of the holomorphic part of the
normalised solution, so the solution is invertible on the whole disc of convergence.
-/

noncomputable section

open Set Filter Topology Finset PowerSeries

namespace Canon.SimplePole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The coefficients of the series that solves the transposed equation. -/
def invCoeff (C : 𝔸) (r : ℕ → 𝔸) : ℕ → 𝔸
  | 0 => 1
  | m + 1 => Ring.inverse (shifted C (m + 1)) (-∑ j : Fin (m + 1), invCoeff C r (m - j) * r j)
  termination_by m => m

variable {C : 𝔸} {r : ℕ → 𝔸}

theorem invCoeff_zero (C : 𝔸) (r : ℕ → 𝔸) : invCoeff C r 0 = 1 := by
  rw [invCoeff]

theorem invCoeff_succ (C : 𝔸) (r : ℕ → 𝔸) (m : ℕ) :
    invCoeff C r (m + 1) = Ring.inverse (shifted C (m + 1))
      (-∑ j ∈ range (m + 1), invCoeff C r (m - j) * r j) := by
  rw [invCoeff, Fin.sum_univ_eq_sum_range fun j => invCoeff C r (m - j) * r j]

theorem shifted_apply (C x : 𝔸) (m : ℕ) :
    shifted C m x = (m : ℂ) • x - (C * x - x * C) := by
  simp [shifted, bracket_apply]

/-- The shifted brackets are a derivation of the Cauchy product. -/
theorem shifted_coeff_mul (C : 𝔸) (P Q : PowerSeries 𝔸) (m : ℕ) :
    shifted C m (PowerSeries.coeff m (P * Q)) =
      PowerSeries.coeff m (PowerSeries.mk (fun i => shifted C i (PowerSeries.coeff i P)) * Q) +
        PowerSeries.coeff m (P * PowerSeries.mk fun i => shifted C i (PowerSeries.coeff i Q)) := by
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have : (m : ℂ) = (p.1 : ℂ) + p.2 := by
    rw [Finset.mem_antidiagonal] at hp
    exact_mod_cast hp.symm
  simp only [shifted_apply, this, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, add_smul,
    mul_assoc]
  abel

/-- The two series are inverse to each other. -/
theorem mk_coeff_mul_mk_invCoeff (hC : IsNonResonant C) (r : ℕ → 𝔸) :
    PowerSeries.mk (coeff C r) * PowerSeries.mk (invCoeff C r) = 1 ∧
      PowerSeries.mk (invCoeff C r) * PowerSeries.mk (coeff C r) = 1 := by
  set H := PowerSeries.mk (coeff C r)
  set K := PowerSeries.mk (invCoeff C r)
  set R := PowerSeries.mk r
  have hap : ∀ m (y : 𝔸), shifted C (m + 1) (Ring.inverse (shifted C (m + 1)) y) = y := fun m y =>
    congrArg (fun T : 𝔸 →L[ℂ] 𝔸 => T y) (Ring.mul_inverse_cancel _ (hC _ m.succ_pos))
  have hH : PowerSeries.mk (fun i => shifted C i (PowerSeries.coeff i H)) = X * (R * H) := by
    ext i
    cases i with
    | zero => simp [H, shifted_apply, coeff_zero]
    | succ m =>
      simp only [H, R, PowerSeries.coeff_mk, coeff_succ, hap]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => r i * coeff C r j)]
  have hK : PowerSeries.mk (fun i => shifted C i (PowerSeries.coeff i K)) = -(X * (K * R)) := by
    ext i
    cases i with
    | zero => simp [K, shifted_apply, invCoeff_zero]
    | succ m =>
      simp only [K, R, PowerSeries.coeff_mk, invCoeff_succ, hap]
      rw [map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      rw [← Finset.Nat.sum_antidiagonal_swap]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => invCoeff C r j * r i)]
  have key : ∀ P Q : PowerSeries 𝔸, PowerSeries.coeff 0 (P * Q) = 1 →
      (∀ m, shifted C (m + 1) (PowerSeries.coeff (m + 1) (P * Q)) = 0) → P * Q = 1 := by
    intro P Q h0 h
    ext i
    cases i with
    | zero => simpa using h0
    | succ m =>
      have := congrArg (fun y => Ring.inverse (shifted C (m + 1)) y) (h m)
      have hl := congrArg (fun T : 𝔸 →L[ℂ] 𝔸 => T (PowerSeries.coeff (m + 1) (P * Q)))
        (Ring.inverse_mul_cancel (shifted C (m + 1)) (hC _ m.succ_pos))
      simp only [mul_apply_eq_comp, one_apply_eq_self, map_zero] at this hl
      rw [← hl, this]
      simp
  have hKH : K * H = 1 := by
    refine key _ _ (by simp [H, K, PowerSeries.coeff_mul, coeff_zero, invCoeff_zero]) fun m => ?_
    rw [shifted_coeff_mul, hK, hH, ← map_add]
    rw [show -(X * (K * R)) * H + K * (X * (R * H)) = 0 by
      rw [← mul_assoc K, (PowerSeries.commute_X K).eq]
      simp [mul_assoc]]
    exact map_zero _
  refine ⟨?_, hKH⟩
  refine key _ _ (by simp [H, K, PowerSeries.coeff_mul, coeff_zero, invCoeff_zero]) fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hlow : ∀ i ≤ m, PowerSeries.coeff i (H * K) = PowerSeries.coeff i (1 : PowerSeries 𝔸) := by
      intro i hi
      cases i with
      | zero => simp [H, K, PowerSeries.coeff_mul, coeff_zero, invCoeff_zero]
      | succ l =>
        have := congrArg (fun y => Ring.inverse (shifted C (l + 1)) y) (ih l (by omega))
        have hl := congrArg (fun T : 𝔸 →L[ℂ] 𝔸 => T (PowerSeries.coeff (l + 1) (H * K)))
          (Ring.inverse_mul_cancel (shifted C (l + 1)) (hC _ l.succ_pos))
        simp only [mul_apply_eq_comp, one_apply_eq_self, map_zero] at this hl
        rw [← hl, this]
        simp
    rw [shifted_coeff_mul, hK, hH, ← map_add]
    have e : X * (R * H) * K + H * -(X * (K * R)) = X * (R * (H * K) - H * K * R) := by
      rw [mul_neg, ← mul_assoc H X, (PowerSeries.commute_X H).eq]
      simp only [mul_assoc, sub_eq_add_neg, mul_add, mul_neg]
    rw [e, PowerSeries.coeff_succ_X_mul, map_sub]
    have e1 : PowerSeries.coeff m (R * (H * K)) = PowerSeries.coeff m (R * 1) := by
      simp only [PowerSeries.coeff_mul m R]
      exact Finset.sum_congr rfl fun p hp => by
        rw [hlow p.2 (by rw [Finset.mem_antidiagonal] at hp; omega)]
    have e2 : PowerSeries.coeff m (H * K * R) = PowerSeries.coeff m (1 * R) := by
      simp only [PowerSeries.coeff_mul m _ R]
      exact Finset.sum_congr rfl fun p hp => by
        rw [hlow p.1 (by rw [Finset.mem_antidiagonal] at hp; omega)]
    rw [e1, e2, mul_one, one_mul, sub_self]

variable [CompleteSpace 𝔸] {ρ M : ℝ}

/-- The holomorphic part is invertible inside the disc of convergence. -/
theorem isUnit_holomorphicPart (hC : IsNonResonant C) (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) {t : ℂ}
    (ht : ‖t‖ < ρ) : IsUnit (holomorphicPart C r t) := by
  obtain ⟨s, hts, hsρ⟩ := exists_between ht
  have hs : 0 ≤ s := (norm_nonneg _).trans hts.le
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht
  obtain ⟨B, hB⟩ := exists_norm_coeff_mul_pow_le hC hr hs hsρ
  obtain ⟨K, hK⟩ := exists_eventually_norm_inverse_shifted_le (D := id) continuousAt_id hC
  replace hK : ∀ m, 0 < m → ‖Ring.inverse (shifted C m)‖ ≤ K / m := hK.self_of_nhds.2
  have hB' := norm_mul_pow_le (a := invCoeff C r) (r := r) (M := M) (q := s / ρ)
    (by simpa using (norm_nonneg _).trans (hK 1 one_pos)) (by simp [invCoeff_zero])
    (fun m => by
      rw [invCoeff_succ]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hK _ m.succ_pos) ?_
        (norm_nonneg _) ((norm_nonneg _).trans (hK _ m.succ_pos)))
      rw [norm_neg]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_mul_le _ _).trans_eq (mul_comm _ _)))
    (fun j => by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hρ j), mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hr j) (pow_nonneg hs j))
    hs (by positivity) ((div_lt_one hρ).2 hsρ)
  have sh := summable_norm_pow_smul hB hts
  have sk := summable_norm_pow_smul hB' hts
  obtain ⟨h1, h2⟩ := mk_coeff_mul_mk_invCoeff hC r
  have hcomb : ∀ {a b : ℕ → 𝔸}, PowerSeries.mk a * PowerSeries.mk b = 1 →
      Summable (fun m => ‖t ^ m • a m‖) → Summable (fun m => ‖t ^ m • b m‖) →
      (∑' m, t ^ m • a m) * (∑' m, t ^ m • b m) = 1 := by
    intro a b hab sa sb
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm sa sb, tsum_eq_single 0]
    · simpa [PowerSeries.coeff_mul] using congrArg (PowerSeries.coeff 0) hab
    · intro m hm
      have e := congrArg (PowerSeries.coeff m) hab
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg hm,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (mk a) *
          PowerSeries.coeff j (mk b))] at e
      simp only [PowerSeries.coeff_mk] at e
      rw [← smul_zero (t ^ m), ← e, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  exact ⟨⟨_, _, hcomb h1 sh sk, hcomb h2 sk sh⟩, rfl⟩

/-- The normalised solution is invertible on `(0, ρ)`. -/
theorem isUnit_solution (hC : IsNonResonant C) (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) {t : ℝ}
    (ht : |t| < ρ) : IsUnit (solution C r t) :=
  (isUnit_holomorphicPart hC hr (by simpa using ht)).mul
    (NilpotentODE.isUnit_exp_smul C _)

omit [CompleteSpace 𝔸] in
/-- A nilpotent residue is non-resonant. -/
theorem isNonResonant_of_isNilpotent (hC : IsNilpotent C) : IsNonResonant C := by
  intro m hm
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hL : IsNilpotent (ContinuousLinearMap.mul ℂ 𝔸 C) := by
    obtain ⟨k, hk⟩ := hC
    refine ⟨k, ?_⟩
    suffices ∀ x, (ContinuousLinearMap.mul ℂ 𝔸 C ^ k) x = C ^ k * x from
      ContinuousLinearMap.ext fun x => by simp [this, hk]
    intro x
    clear hk
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]; simp [mul_assoc]
  have hR : IsNilpotent ((ContinuousLinearMap.mul ℂ 𝔸).flip C) := by
    obtain ⟨k, hk⟩ := hC
    refine ⟨k, ?_⟩
    suffices ∀ x, ((ContinuousLinearMap.mul ℂ 𝔸).flip C ^ k) x = x * C ^ k from
      ContinuousLinearMap.ext fun x => by simp [this, hk]
    intro x
    clear hk
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ, mul_apply_eq_comp, ih]; simp [mul_assoc]
  have hcomm : Commute (ContinuousLinearMap.mul ℂ 𝔸 C) ((ContinuousLinearMap.mul ℂ 𝔸).flip C) :=
    ContinuousLinearMap.ext fun x => by simp [mul_apply_eq_comp, mul_assoc]
  have hb : IsNilpotent ((m : ℂ)⁻¹ • bracket C) := (Commute.isNilpotent_sub hcomm hL hR).smul _
  have := ((IsUnit.mk0 _ hm').map (algebraMap ℂ (𝔸 →L[ℂ] 𝔸))).mul (IsNilpotent.isUnit_one_sub hb)
  rwa [← Algebra.smul_def, smul_sub, smul_smul, mul_inv_cancel₀ hm', one_smul] at this

end Canon.SimplePole
