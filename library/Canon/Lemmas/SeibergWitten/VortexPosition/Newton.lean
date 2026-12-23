/-
The coefficients of a polynomial as functions of the power sums of its roots.
-/
import Canon.Lemmas.SymmetricProduct.Transition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The coefficients of a polynomial and the power sums of its roots

The coefficients of a monic polynomial are polynomials in the power sums of its roots. So there are
monic polynomials for all values of the power sums, and they depend smoothly on them.

## Main definition

* `SeibergWitten.VortexPosition.monicOfFn`: the monic polynomial with given coefficients.

## Main result

* `SeibergWitten.VortexPosition.exists_toFn_eq`: **the coefficients** are polynomials in the power
  sums.
-/

open Polynomial
open scoped ContDiff

namespace SeibergWitten.VortexPosition

/-- **Newton's identities**: elementary symmetric functions are polynomials in the power sums. -/
theorem exists_esymm_eq {m k : ℕ} (hk : k ≤ m) : ∃ E : (Fin (m + 1) → ℂ) → ℂ, ContDiff ℂ ∞ E ∧
    (∀ s : Multiset ℂ, E (fun i => (s.map (· ^ (i : ℕ))).sum) = s.esymm k) ∧
      ∀ (t : ℂ) p, E (fun i => t ^ (i : ℕ) * p i) = t ^ k * E p := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨fun _ => 1, contDiff_const, fun s => by simp [Multiset.esymm], fun t p => by simp⟩
    have ih' (a : ℕ) (ha : a < k) := ih a ha (ha.le.trans hk)
    choose! E hE hE1 hE2 using ih'
    have hN (a : ℕ × ℕ) (ha : a ∈ {a ∈ Finset.antidiagonal k | a.1 < k}) :
        a.1 + a.2 = k ∧ a.1 < k ∧ (Fin.ofNat (m + 1) a.2 : ℕ) = a.2 := by
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      exact ⟨ha.1, ha.2, Nat.mod_eq_of_lt (by omega)⟩
    refine ⟨fun p => (k : ℂ)⁻¹ * ((-1) ^ (k + 1) * ∑ a ∈ Finset.antidiagonal k with a.1 < k,
      (-1) ^ a.1 * E a.1 p * p (Fin.ofNat (m + 1) a.2)), ?_, fun s => ?_, fun t p => ?_⟩
    · refine contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun a ha => ?_))
      exact (contDiff_const.mul (hE a.1 (hN a ha).2.1)).mul (contDiff_apply _ _ _)
    · beta_reduce
      rw [inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 hk0.ne'), Multiset.mul_esymm_eq_sum]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hE1 a.1 (hN a ha).2.1, (hN a ha).2.2]
    · beta_reduce
      rw [mul_left_comm (t ^ k), mul_left_comm (t ^ k), Finset.mul_sum _ _ (t ^ k)]
      refine congrArg (fun x => (k : ℂ)⁻¹ * ((-1) ^ (k + 1) * x))
        (Finset.sum_congr rfl fun a ha => ?_)
      rw [hE2 a.1 (hN a ha).2.1, (hN a ha).2.2, ← (hN a ha).1, pow_add]
      ring

/-- **The coefficients of a monic polynomial** are polynomials in the power sums of its roots. -/
theorem exists_toFn_eq (m : ℕ) : ∃ E : (Fin (m + 1) → ℂ) → Fin m → ℂ, ContDiff ℂ ∞ E ∧
    (∀ P : ℂ[X], P.Monic → P.natDegree = m →
      E (fun i => (P.roots.map (· ^ (i : ℕ))).sum) = toFn m P) ∧
      ∀ (t : ℂ) p j, E (fun i => t ^ (i : ℕ) * p i) j = t ^ (m - j : ℕ) * E p j := by
  choose E hE h1 h2 using fun j : Fin m => exists_esymm_eq (Nat.sub_le m j)
  refine ⟨fun p j => (-1) ^ (m - j : ℕ) * E j p, contDiff_pi.2 fun j => contDiff_const.mul (hE j),
    fun P hP hm => funext fun j => ?_, fun t p j => ?_⟩
  · beta_reduce
    rw [h1, toFn, LinearMap.pi_apply, lcoeff_apply, coeff_eq_esymm_roots_of_card
      (IsAlgClosed.splits P).natDegree_eq_card_roots.symm (hm ▸ j.2.le), hP.leadingCoeff, hm,
      one_mul]
  · beta_reduce
    rw [h2, mul_left_comm]

variable {m : ℕ}

/-- The monic polynomial with the coefficients `c`. -/
noncomputable def monicOfFn (c : Fin m → ℂ) : ℂ[X] := X ^ m + ofFn m c

theorem monic_monicOfFn (c : Fin m → ℂ) : (monicOfFn c).Monic := monic_X_pow_add (ofFn_degree_lt c)

theorem natDegree_monicOfFn (c : Fin m → ℂ) : (monicOfFn c).natDegree = m := by
  rw [monicOfFn, natDegree_eq_of_degree_eq_some (n := m)]
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact ofFn_degree_lt c

theorem coeff_monicOfFn (c : Fin m → ℂ) (j : ℕ) :
    (monicOfFn c).coeff j = if h : j < m then c ⟨j, h⟩ else if j = m then 1 else 0 := by
  rw [monicOfFn, coeff_add, coeff_X_pow]
  split_ifs with h1 h2 h2
  · omega
  · rw [ofFn_coeff_eq_zero_of_ge c h1.ge, add_zero]
  · rw [ofFn_coeff_eq_val_of_lt c h2, zero_add]
  · rw [ofFn_coeff_eq_zero_of_ge c (not_lt.1 h2), add_zero]

theorem monicOfFn_toFn {P : ℂ[X]} (hP : P.Monic) (hm : P.natDegree = m) :
    monicOfFn (toFn m P) = P := by
  ext j
  rw [coeff_monicOfFn]
  split_ifs with h1 h2
  · rfl
  · rw [h2, ← hm, hP.coeff_natDegree]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Polynomials with nearby coefficients are near each other. -/
theorem norm_eval_monicOfFn_sub_le (c c' : Fin m → ℂ) {x : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) :
    ‖(monicOfFn c).eval x - (monicOfFn c').eval x‖ ≤ m * (1 + R) ^ m * ‖c - c'‖ := by
  have h1 : (monicOfFn c).eval x - (monicOfFn c').eval x = ∑ i, (c - c') i * x ^ (i : ℕ) := by
    rw [← eval_sub, monicOfFn, monicOfFn, add_sub_add_left_eq_sub, ← map_sub, ofFn_eq_sum_monomial,
      eval_finsetSum]
    simp only [eval_monomial]
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have h2 (i : Fin m) : ‖(c - c') i * x ^ (i : ℕ)‖ ≤ ‖c - c'‖ * (1 + R) ^ m := by
    rw [norm_mul, norm_pow]
    refine mul_le_mul (norm_le_pi_norm _ i) ?_ (by positivity) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg x) (hx.trans (by linarith)) _).trans
      (pow_le_pow_right₀ (by linarith) i.2.le)
  rw [h1]
  refine (norm_sum_le_of_le _ fun i _ => h2 i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

end SeibergWitten.VortexPosition
