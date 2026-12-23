/-
Moving the exponential of a series past a sequence that its exponents shift.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction
import Canon.Lemmas.QuantumLoop.Exponential

/-!
# Exponentials and shifted sequences

If `[L m, u r] = u (r + ε m) h m`, the exponential of `∑ L m z ^ m` moves past `u r` by the
exponential of `∑ h m z ^ m` with the shifts: `exp L * u r = (∑ u (r + ε p) H p z ^ p) * exp L`.

## Main results

* `StatementNotions.MeromorphicTensor.expCoeff_mul_eq_sum`
-/

open Finset PowerSeries
open QuantumGroup QuantumGroup.QuantumAffine

namespace StatementNotions.MeromorphicTensor

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The recursion of the exponential with commuting exponents. -/
theorem natCast_smul_expCoeff {a : ℕ → A} (ha : ∀ i j, Commute (a i) (a j)) (n : ℕ) :
    (n : ℂ) • expCoeff a n =
      ∑ x ∈ antidiagonal n, (x.1 : ℂ) • (a x.1 * expCoeff a x.2) := by
  have h := QuantumLoop.natCast_smul_expCoeff (K := ℂ)
    (G := PowerSeries.mk fun m => if m = 0 then 0 else a m) (by simp) (fun i j => by
      simp only [coeff_mk]
      split_ifs
      exacts [Commute.zero_left _, Commute.zero_left _, Commute.zero_right _, ha i j]) n
  refine h.trans ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
  simp only [Nat.cast_zero, zero_smul, add_zero, coeff_mk, Nat.succ_ne_zero, if_false]
  refine sum_congr rfl fun t _ => ?_
  rw [show n - 1 - t = n - (t + 1) by omega]
  rfl

/-- A series is determined by its constant term and its Euler derivative. -/
theorem eq_of_euler_eq_mul {Λ F G : A⟦X⟧} (h0 : coeff 0 Λ = 0) (hFG : coeff 0 F = coeff 0 G)
    (hF : QuantumLoop.euler F = Λ * F) (hG : QuantumLoop.euler G = Λ * G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact hFG
    have h1 := congrArg (coeff (n + 1)) hF
    have h2 := congrArg (coeff (n + 1)) hG
    rw [coeff_mul] at h1 h2
    have h3 : (n + 1) • coeff (n + 1) F = (n + 1) • coeff (n + 1) G := by
      simp only [QuantumLoop.euler, coeff_mk] at h1 h2
      rw [h1, h2]
      refine sum_congr rfl fun x hx => ?_
      rw [mem_antidiagonal] at hx
      rcases Nat.eq_zero_or_pos x.1 with hz | hz
      · rw [hz, h0, zero_mul, zero_mul]
      · rw [ih x.2 (by omega)]
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at h3
    exact smul_right_injective A (Nat.cast_ne_zero.2 n.succ_ne_zero) h3

/-- What commutes with the exponents commutes with the exponential. -/
theorem commute_expCoeff {a : ℕ → A} {x : A} (h : ∀ m, Commute x (a m)) (n : ℕ) :
    Commute x (expCoeff a n) :=
  (Subalgebra.mem_centralizer_iff ℂ).1 (expCoeff_mem (Subalgebra.centralizer ℂ {x}) (fun m => by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact (h m).eq) n) x rfl

/-- **The exponential moves past a sequence that its exponents shift.** -/
theorem expCoeff_mul_eq_sum {L h : ℕ → A} {u : ℤ → A} {ε : ℤ}
    (hL : ∀ i j, Commute (L i) (L j)) (hh : ∀ i j, Commute (h i) (h j))
    (hLh : ∀ i j, Commute (L i) (h j))
    (hu : ∀ m r, L m * u r - u r * L m = u (r + ε * m) * h m) (n : ℕ) (r : ℤ) :
    expCoeff L n * u r =
      ∑ x ∈ antidiagonal n, u (r + ε * x.1) * expCoeff h x.1 * expCoeff L x.2 := by
  set E : A⟦X⟧ := PowerSeries.mk (expCoeff L)
  set Λ : A⟦X⟧ := PowerSeries.mk fun m => (m : ℂ) • L m
  set P : A⟦X⟧ := PowerSeries.mk fun p => u (r + ε * p) * expCoeff h p
  have hE : QuantumLoop.euler E = Λ * E := by
    ext n
    rw [coeff_mul]
    simp only [QuantumLoop.euler, coeff_mk, E, Λ, ← Nat.cast_smul_eq_nsmul ℂ,
      natCast_smul_expCoeff hL, smul_mul_assoc]
  have hLH : ∀ i j, Commute (L i) (expCoeff h j) := fun i => commute_expCoeff (hLh i)
  have hP : QuantumLoop.euler P = Λ * P - P * Λ := by
    ext n
    rw [map_sub, coeff_mul, coeff_mul,
      ← Nat.sum_antidiagonal_swap (f := fun x => coeff x.1 P * coeff x.2 Λ), ← sum_sub_distrib]
    simp only [QuantumLoop.euler, coeff_mk, P, Λ, ← Nat.cast_smul_eq_nsmul ℂ, Prod.fst_swap,
      Prod.snd_swap]
    rw [← mul_smul_comm, natCast_smul_expCoeff hh, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have h1 := hu x.1 (r + ε * x.2)
    rw [show r + ε * x.2 + ε * x.1 = r + ε * n by
      rw [← mem_antidiagonal.1 hx]; push_cast; ring] at h1
    rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_assoc _ _ (L x.1),
      ← (hLH x.1 x.2).eq, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← sub_mul, h1]
  have key : E * PowerSeries.C (u r) = P * E := by
    refine eq_of_euler_eq_mul (Λ := Λ) (by simp [Λ]) (by simp [E, P, expCoeff]) ?_ ?_
    · have : QuantumLoop.euler (PowerSeries.C (u r)) = 0 := by
        ext n
        rcases n with _ | n <;> simp [QuantumLoop.euler, coeff_C]
      rw [QuantumLoop.euler_mul, hE, this, mul_zero, add_zero, mul_assoc]
    · rw [QuantumLoop.euler_mul, hE, hP]
      noncomm_ring
  have := congrArg (coeff n) key
  rw [coeff_mul_C, coeff_mul] at this
  simpa only [E, P, coeff_mk] using this

end StatementNotions.MeromorphicTensor
