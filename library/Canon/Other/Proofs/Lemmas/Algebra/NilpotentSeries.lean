import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Evaluation of power series at a nilpotent element

An algebra map out of `B` and an element `x` with `x ^ N = 0` commuting with its image give an
algebra map out of the power series over `B`, and this is the only one with these values.
-/

noncomputable section

namespace PowerSeries

open Finset

variable {k : Type*} [CommRing k] {B Q : Type*} [Ring B] [Algebra k B] [Ring Q] [Algebra k Q]

/-- Two algebra maps out of power series which agree on constants and on the variable agree, if a
power of the variable is sent to zero. -/
theorem algHom_ext_of_nilpotent {ψ ψ' : PowerSeries B →ₐ[k] Q} {N : ℕ} (hN : ψ X ^ N = 0)
    (hC : ∀ b, ψ (C b) = ψ' (C b)) (hX : ψ X = ψ' X) : ψ = ψ' := by
  refine AlgHom.ext fun u ↦ sub_eq_zero.1 ?_
  suffices ∀ (m : ℕ) (v : PowerSeries B), ∃ w, ψ v - ψ' v = (ψ w - ψ' w) * ψ X ^ m by
    obtain ⟨w, hw⟩ := this N u
    rw [hw, hN, mul_zero]
  intro m
  induction m with
  | zero => exact fun v ↦ ⟨v, by simp⟩
  | succ m ih =>
    intro v
    obtain ⟨w, hw⟩ := ih (mk fun p ↦ coeff (p + 1) v)
    refine ⟨w, ?_⟩
    rw [pow_succ, ← mul_assoc, ← hw, sub_mul]
    conv_lhs => rw [eq_shift_mul_X_add_const v]
    rw [map_add, map_add, map_mul, map_mul, hC, hX]
    abel

/-- The evaluation of power series over `B` at a nilpotent element `x`, coefficients being read
through `P`. -/
def nilpotentEval (P : B →ₐ[k] Q) (x : Q) (hx : ∀ b, Commute x (P b)) {N : ℕ} (hN : x ^ N = 0) :
    PowerSeries B →ₐ[k] Q :=
  AlgHom.ofLinearMap
    { toFun := fun u ↦ ∑ i ∈ range N, x ^ i * P (coeff i u)
      map_add' := fun u v ↦ by simp [mul_add, sum_add_distrib]
      map_smul' := fun r u ↦ by simp [smul_sum] }
    (by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · simpa using hN.symm
      · simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [sum_eq_single 0 (fun i _ hi ↦ by simp [coeff_one, hi]) (by simp [hpos.ne'])]
        simp)
    fun u v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_mul_sum]
      simp only [coeff_mul, map_sum, map_mul, mul_sum, sum_sigma']
      rw [← sum_filter_add_sum_filter_not ((range N).sigma fun _ ↦ range N)
          (fun p ↦ p.1 + p.2 < N), eq_comm]
      refine (congrArg₂ (· + ·) ?_ (sum_eq_zero fun p hp ↦ ?_)).trans (add_zero _)
      · apply sum_nbij' (fun p ↦ ⟨p.1 + p.2, (p.1, p.2)⟩) (fun p ↦ ⟨p.2.1, p.2.2⟩)
        · intro p hp
          simp only [mem_filter, mem_sigma, mem_range] at hp
          simpa using hp.2
        · rintro ⟨i, a, b⟩ hp
          simp only [mem_sigma, mem_range, mem_antidiagonal] at hp
          simp only [mem_filter, mem_sigma, mem_range]
          omega
        · simp
        · rintro ⟨i, a, b⟩ hp
          simp only [mem_sigma, mem_range, mem_antidiagonal] at hp
          simp [hp.2]
        · intro p _
          rw [pow_add, mul_assoc, mul_assoc, ← mul_assoc (P _) (x ^ p.2),
            ((hx _).pow_left _).symm.eq, mul_assoc]
      · simp only [mem_filter, not_lt] at hp
        rw [mul_assoc, ← mul_assoc (P _) (x ^ p.2), ((hx _).pow_left _).symm.eq, mul_assoc,
          ← mul_assoc, ← pow_add, pow_eq_zero_of_le hp.2 hN, zero_mul]

variable {P : B →ₐ[k] Q} {x : Q} {hx : ∀ b, Commute x (P b)} {N : ℕ} {hN : x ^ N = 0}

/-- The evaluation is given by `P` on constants. -/
@[simp]
theorem nilpotentEval_C (b : B) : nilpotentEval P x hx hN (C b) = P b := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp only [pow_zero] at hN
    exact (subsingleton_of_zero_eq_one hN.symm).elim _ _
  · change ∑ i ∈ range N, x ^ i * P (coeff i (C b)) = _
    rw [sum_eq_single 0 (fun i _ hi ↦ by simp [coeff_C, hi]) (by simp [hpos.ne'])]
    simp

/-- The evaluation sends the variable to `x`. -/
@[simp]
theorem nilpotentEval_X : nilpotentEval P x hx hN X = x := by
  change ∑ i ∈ range N, x ^ i * P (coeff i X) = _
  rcases lt_or_ge 1 N with h | h
  · rw [sum_eq_single 1 (fun i _ hi ↦ by simp [coeff_X, hi]) (by simp; omega)]
    simp
  · rw [show x = 0 by simpa using pow_eq_zero_of_le h hN]
    refine sum_eq_zero fun i hi ↦ ?_
    rw [show i = 0 by simp at hi; omega]
    simp

end PowerSeries

end
