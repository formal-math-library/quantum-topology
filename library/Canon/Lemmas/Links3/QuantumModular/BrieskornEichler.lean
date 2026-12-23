/-
The radial limits of the Eichler integrals of a Brieskorn sphere.
-/
import Canon.Lemmas.EichlerIntegral.GaussianLimit
import Canon.Published3.QuantumModular.BrieskornEichler
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The radial limits of the Eichler integrals of a Brieskorn sphere

## Main results

* `Published3.brieskornEichlerValue_eq`: the value at `1/N` as a sum over a full period.
* `Published3.tendsto_brieskornEichler`: it is the limit of the Eichler integral.
-/

open Complex Filter Finset QuantumModular Topology
open scoped Real

noncomputable section

namespace Published3

variable (p ℓ : Fin 3 → ℕ) (N : ℕ)

/-- The sign of a triple is odd. -/
theorem sign_neg (n : ℤ) : brieskornSign p ℓ (-n) = -brieskornSign p ℓ n := by
  rw [brieskornSign, brieskornSign, ← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun e => ?_
  simp only [Equiv.neg_apply, Pi.neg_apply, Units.val_neg, mul_neg, neg_mul, neg_neg]
  rw [apply_ite Neg.neg, neg_zero]
  refine if_congr ?_ rfl rfl
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨1 - k, by linear_combination -hk⟩

/-- The sign of a triple has period `2P`. -/
theorem sign_periodic : Function.Periodic (brieskornSign p ℓ) (2 * (p 0 * p 1 * p 2 : ℕ)) := fun n =>
  sum_congr rfl fun e _ => if_congr (by rw [Int.ModEq, Int.ModEq, Int.add_emod_right]) rfl rfl

/-- The coefficients of the Eichler integral at `1/N`. -/
def phase (n : ℕ) : ℂ :=
  brieskornSign p ℓ n * cexp (π * I * (n ^ 2 / (2 * (p 0 * p 1 * p 2) * N)))

variable {p N}

/-- The coefficients at `1/N` have period `2PN`. -/
theorem phase_periodic (hp : ∀ i, 0 < p i) (hN : 0 < N) :
    Function.Periodic (phase p ℓ N) (2 * (p 0 * p 1 * p 2) * N) := fun n => by
  have h0 : (p 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 0).ne'
  have h1 : (p 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 1).ne'
  have h2 : (p 2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 2).ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hs : brieskornSign p ℓ ((n + 2 * (p 0 * p 1 * p 2) * N : ℕ) : ℤ) = brieskornSign p ℓ n := by
    have := (sign_periodic p ℓ).nat_mul N n
    rw [← this]
    congr 1
    push_cast
    ring
  rw [phase, phase, hs]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨(n + (p 0 * p 1 * p 2) * N : ℕ), ?_⟩
  push_cast
  field_simp
  ring

/-- The coefficients at `1/N` are antisymmetric. -/
theorem phase_reflect (hp : ∀ i, 0 < p i) (hN : 0 < N) {n : ℕ}
    (hn : n ≤ 2 * (p 0 * p 1 * p 2) * N) :
    phase p ℓ N (2 * (p 0 * p 1 * p 2) * N - n) = -phase p ℓ N n := by
  have h0 : (p 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 0).ne'
  have h1 : (p 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 1).ne'
  have h2 : (p 2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 2).ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hs : brieskornSign p ℓ ((2 * (p 0 * p 1 * p 2) * N - n : ℕ) : ℤ) =
      -brieskornSign p ℓ n := by
    have := (sign_periodic p ℓ).nat_mul N (-n)
    rw [← sign_neg, ← this, Nat.cast_sub hn]
    congr 1
    push_cast
    ring
  rw [phase, phase, hs, Int.cast_neg, neg_mul]
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨((p 0 * p 1 * p 2) * N : ℕ) - n, ?_⟩
  rw [Nat.cast_sub hn]
  push_cast
  field_simp
  ring

/-- The coefficients at `1/N` have mean zero. -/
theorem sum_phase (hp : ∀ i, 0 < p i) (hN : 0 < N) :
    ∑ n ∈ range (2 * (p 0 * p 1 * p 2) * N), phase p ℓ N n = 0 := by
  set L := 2 * (p 0 * p 1 * p 2) * N with hL
  have hr : ∀ n ∈ range L, phase p ℓ N (L - n) = -phase p ℓ N n := fun n hn =>
    phase_reflect ℓ hp hN (mem_range.1 hn).le
  have e1 := sum_range_succ' (fun n => phase p ℓ N (L - n)) L
  have e2 := sum_range_succ (fun n => phase p ℓ N (L - n)) L
  rw [e1, Nat.sub_zero, Nat.sub_self, show phase p ℓ N L = phase p ℓ N 0 by
    simpa using phase_periodic ℓ hp hN 0, sum_congr rfl hr, sum_neg_distrib] at e2
  have e3 : ∑ n ∈ range L, phase p ℓ N (L - (n + 1)) = ∑ n ∈ range L, phase p ℓ N n := by
    rw [← sum_range_reflect (phase p ℓ N) L]
    exact sum_congr rfl fun n _ => congrArg _ (by omega)
  rw [e3] at e2
  linear_combination (1 / 2 : ℂ) * e2

/-- A symmetric sum over a period is twice the sum over half of it, less the two ends. -/
theorem sum_range_two_mul {h : ℕ → ℂ} {K : ℕ} (hs : ∀ n ≤ 2 * K, h (2 * K - n) = h n) :
    ∑ n ∈ range (2 * K), h n = 2 * ∑ n ∈ range (K + 1), h n - h 0 - h K := by
  have e : ∑ x ∈ range K, h (K + x) = ∑ x ∈ range K, h (x + 1) := by
    rw [← sum_range_reflect (fun x => h (x + 1)) K]
    refine sum_congr rfl fun x hx => ?_
    have hx := mem_range.1 hx
    rw [← hs (K + x) (by omega)]
    congr 1
    omega
  have e1 := sum_range_succ' h K
  have e2 := sum_range_succ h K
  rw [two_mul K, sum_range_add, e]
  linear_combination -e1 - e2

/-- The value at `1/N` as a sum over a full period. -/
theorem brieskornEichlerValue_eq (hp : ∀ i, 0 < p i) (hN : 0 < N) :
    brieskornEichlerValue p ℓ N = -(∑ n ∈ range (2 * (p 0 * p 1 * p 2) * N),
      (n : ℂ) * phase p ℓ N n) / (2 * (p 0 * p 1 * p 2) * N : ℕ) := by
  have h0 : (p 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 0).ne'
  have h1 : (p 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 1).ne'
  have h2 : (p 2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 2).ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set K := p 0 * p 1 * p 2 * N with hK
  have hL : 2 * (p 0 * p 1 * p 2) * N = 2 * K := by rw [hK]; ring
  have hKC : (K : ℂ) = p 0 * p 1 * p 2 * N := by rw [hK]; push_cast; rfl
  have hK0 : (K : ℂ) ≠ 0 := by rw [hKC]; positivity
  have hz : phase p ℓ N 0 = 0 := by
    have := phase_reflect ℓ hp hN (n := 0) (Nat.zero_le _)
    rw [Nat.sub_zero, show phase p ℓ N (2 * (p 0 * p 1 * p 2) * N) = phase p ℓ N 0 by
      simpa using phase_periodic ℓ hp hN 0] at this
    linear_combination (1 / 2 : ℂ) * this
  have hsym : ∀ n ≤ 2 * K, (1 - ((2 * K - n : ℕ) : ℂ) / K) * phase p ℓ N (2 * K - n) =
      (1 - (n : ℂ) / K) * phase p ℓ N n := fun n hn => by
    rw [← hL, phase_reflect ℓ hp hN (hL ▸ hn), hL, Nat.cast_sub hn]
    push_cast
    field_simp
    ring
  have key := sum_range_two_mul (h := fun n => (1 - (n : ℂ) / K) * phase p ℓ N n) hsym
  have hsum := sum_phase (ℓ := ℓ) hp hN
  rw [hL] at hsum ⊢
  have hv : brieskornEichlerValue p ℓ N =
      ∑ n ∈ range (K + 1), (1 - (n : ℂ) / K) * phase p ℓ N n :=
    sum_congr rfl fun n _ => by rw [phase, hKC]; ring
  simp only [sub_mul, one_mul, sum_sub_distrib, hsum, hz, Nat.cast_zero, zero_div, zero_mul,
    div_self hK0, sub_self, sub_zero, zero_sub] at key hv
  have e : ∑ n ∈ range (2 * K), (n : ℂ) / K * phase p ℓ N n =
      (∑ n ∈ range (2 * K), (n : ℂ) * phase p ℓ N n) / K := by
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun n _ => by ring
  rw [hv]
  rw [e] at key
  push_cast
  field_simp at key ⊢
  linear_combination -key

variable (p) in
/-- The Eichler integral of a triple, a series that converges in the upper half-plane. -/
def brieskornEichler (τ : ℂ) : ℂ :=
  ∑' n : ℕ, brieskornSign p ℓ n * cexp (2 * π * I * τ * (n ^ 2 / (4 * (p 0 * p 1 * p 2))))

/-- The value at `1/N` is the radial limit of the Eichler integral. -/
theorem tendsto_brieskornEichler (hp : ∀ i, 0 < p i) (hN : 0 < N) :
    Tendsto (fun t : ℝ => brieskornEichler p ℓ (1 / N + t * I)) (𝓝[>] 0)
      (𝓝 (brieskornEichlerValue p ℓ N)) := by
  have h0 : (0 : ℝ) < p 0 := Nat.cast_pos.2 (hp 0)
  have h1 : (0 : ℝ) < p 1 := Nat.cast_pos.2 (hp 1)
  have h2 : (0 : ℝ) < p 2 := Nat.cast_pos.2 (hp 2)
  have h0' : (p 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 0).ne'
  have h1' : (p 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 1).ne'
  have h2' : (p 2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp 2).ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hL : 0 < 2 * (p 0 * p 1 * p 2) * N :=
    Nat.mul_pos (Nat.mul_pos two_pos (Nat.mul_pos (Nat.mul_pos (hp 0) (hp 1)) (hp 2))) hN
  have hs : Tendsto (fun t : ℝ => ((π * t / (2 * (p 0 * p 1 * p 2)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun t : ℝ =>
      ((π * t / (2 * (p 0 * p 1 * p 2)) : ℝ) : ℂ)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
  rw [brieskornEichlerValue_eq ℓ hp hN]
  refine (EichlerIntegral.tendsto_tsum_mul_exp_sq hL (phase_periodic ℓ hp hN) (sum_phase ℓ hp hN)
    one_pos hs ?_).congr fun t => tsum_congr fun n => ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    have h : 0 < π * t / (2 * (p 0 * p 1 * p 2)) := by positivity
    rw [Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg h.le, one_mul]
    exact ⟨h, le_rfl⟩
  · rw [phase, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    linear_combination (-(4 * (n : ℂ) ^ 2 * t * N)) * I_sq

end Published3
