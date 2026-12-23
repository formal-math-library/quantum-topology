import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Linearly recurrent sequences

A sequence satisfies the recurrence of a polynomial `p` when `p`, evaluated at the shift, kills
it.  Sequences that satisfy one of a nonzero polynomial are the coefficient sequences of rational
functions, and the solutions of `E (n + 1) = M E n + R n` with `R` recurrent, in finite dimension,
are recurrent.

## Main statements

* `QuantumAffine.Recurrent.eq_zero_of_initial`.
* `QuantumAffine.Recurrent.exists_annihilator_of_step`.
* `QuantumAffine.Recurrent.exists_annihilator_coeff_iff`.
-/

open Polynomial Module

namespace QuantumAffine.Recurrent

variable (M : Type*) [AddCommGroup M] [Module ℂ M]

/-- The shift of sequences. -/
def shift : End ℂ (ℕ → M) :=
  LinearMap.funLeft ℂ M (· + 1)

variable {M}

/-- A polynomial in the shift, on a sequence. -/
theorem aeval_shift_apply (p : ℂ[X]) (f : ℕ → M) (t : ℕ) :
    aeval (shift M) p f t = p.sum fun a c => c • f (t + a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq,
      Polynomial.sum_add_index p q _ (fun i => zero_smul ℂ (f (t + i))) fun i a b => add_smul a b _]
  | monomial a c =>
    rw [Polynomial.sum_monomial_index c _ (zero_smul ℂ (f (t + a))), aeval_monomial,
      End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply]
    congr 1
    induction a generalizing t with
    | zero => rfl
    | succ a ih =>
      rw [pow_succ', End.mul_apply]
      show (shift M ^ a) f (t + 1) = _
      rw [ih (t + 1)]
      congr 1
      omega

/-- Multiples of an annihilator annihilate. -/
theorem aeval_eq_zero_of_dvd {p r : ℂ[X]} {f : ℕ → M} (h : aeval (shift M) p f = 0)
    (hd : p ∣ r) : aeval (shift M) r f = 0 := by
  obtain ⟨c, rfl⟩ := hd
  rw [mul_comm, map_mul, End.mul_apply, h, map_zero]

/-- Linear maps commute with the polynomials in the shift. -/
theorem aeval_shift_comp {M' : Type*} [AddCommGroup M'] [Module ℂ M'] (L : M →ₗ[ℂ] M')
    (p : ℂ[X]) (f : ℕ → M) (t : ℕ) :
    aeval (shift M') p (fun n => L (f n)) t = L (aeval (shift M) p f t) := by
  simp [aeval_shift_apply, Polynomial.sum_def]

/-- The shifted sequences: annihilated by a power of `X` times an annihilator. -/
theorem aeval_X_pow_mul_of_shift {p : ℂ[X]} {f : ℕ → M} (h : aeval (shift M) p f = 0) {N : ℕ}
    {s : ℤ} (hs : -(N : ℤ) ≤ s) {g : ℕ → M}
    (hg : ∀ n : ℕ, 0 ≤ (n : ℤ) + s → g n = f ((n : ℤ) + s).toNat) :
    aeval (shift M) (X ^ N * p) g = 0 := by
  funext t
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (N : ℤ) + s by omega)
  have hpow : ∀ (a : ℕ) (u : ℕ → M) (t : ℕ), ((shift M) ^ a) u t = u (t + a) := by
    intro a u t
    have := aeval_shift_apply (X ^ a) u t
    rwa [map_pow, aeval_X, X_pow_eq_monomial,
      Polynomial.sum_monomial_index _ _ (zero_smul ℂ _), one_smul] at this
  rw [map_mul, map_pow, aeval_X, End.mul_apply, hpow, Pi.zero_apply, aeval_shift_apply]
  have h' := congrFun h (t + e)
  rw [aeval_shift_apply] at h'
  refine Eq.trans ?_ h'
  simp only [Polynomial.sum_def]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [hg _ (by push_cast; omega)]
  congr 1
  push_cast
  omega

/-- A recurrent sequence with vanishing initial terms is zero. -/
theorem eq_zero_of_initial {p : ℂ[X]} (hp : p ≠ 0) {f : ℕ → M}
    (h : aeval (shift M) p f = 0) (h0 : ∀ t < p.natDegree, f t = 0) : f = 0 := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  rcases lt_or_ge t p.natDegree with ht | ht
  · exact h0 t ht
  have h' := congrFun h (t - p.natDegree)
  rw [aeval_shift_apply, Pi.zero_apply, Polynomial.sum_def,
    Finset.sum_eq_single_of_mem p.natDegree (Polynomial.natDegree_mem_support_of_nonzero hp),
    Nat.sub_add_cancel ht] at h'
  · exact (smul_eq_zero.1 h').resolve_left (Polynomial.leadingCoeff_ne_zero.2 hp)
  · intro a ha hne
    have hlt : a < p.natDegree :=
      lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp _ ha) hne
    rw [show f (t - p.natDegree + a) = 0 from ih _ (by omega), smul_zero]

/-- **A first order recursion with a recurrent inhomogeneity has recurrent solutions.** -/
theorem exists_annihilator_of_step {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (L : End ℂ W) {E R : ℕ → End ℂ W}
    (hE : ∀ n, E (n + 1) = L * E n + R n) {p : ℂ[X]} (hp : p ≠ 0)
    (hR : aeval (shift (End ℂ W)) p R = 0) :
    ∃ r : ℂ[X], r ≠ 0 ∧ aeval (shift (End ℂ W)) r E = 0 := by
  set F := aeval (shift (End ℂ W)) p E with hF
  refine ⟨L.charpoly * p, mul_ne_zero (LinearMap.charpoly_monic L).ne_zero hp, ?_⟩
  have hstep : ∀ n, F (n + 1) = L * F n := by
    intro n
    simp only [hF, aeval_shift_apply, Polynomial.sum_def]
    have hR' := congrFun hR n
    rw [aeval_shift_apply, Pi.zero_apply, Polynomial.sum_def] at hR'
    simp only [add_right_comm n 1]
    simp only [hE, smul_add, Finset.sum_add_distrib, hR', add_zero, Finset.mul_sum, mul_smul_comm]
  have hpow : ∀ n a, F (n + a) = L ^ a * F n := by
    intro n a
    induction a with
    | zero => simp
    | succ a ih => rw [← add_assoc, hstep, ih, pow_succ', mul_assoc]
  funext n
  rw [map_mul, End.mul_apply, ← hF, aeval_shift_apply, Pi.zero_apply]
  have hch := congrArg (· * F n) (LinearMap.aeval_self_charpoly L)
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, zero_mul, Finset.sum_mul] at hch
  rw [Polynomial.sum_def]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hch
  rw [hpow, ← Algebra.smul_def, smul_mul_assoc]

/-- **A series is rational, regular at the origin, exactly when its coefficients are recurrent.** -/
theorem exists_annihilator_coeff_iff (Ψ : PowerSeries ℂ) :
    (∃ p : ℂ[X], p ≠ 0 ∧ aeval (shift ℂ) p (fun n => PowerSeries.coeff n Ψ) = 0) ↔
      ∃ P Q : ℂ[X], Q.coeff 0 ≠ 0 ∧ Ψ * (Q : PowerSeries ℂ) = (P : PowerSeries ℂ) := by
  have key : ∀ (p : ℂ[X]) (t : ℕ), aeval (shift ℂ) p (fun n => PowerSeries.coeff n Ψ) t =
      PowerSeries.coeff (t + p.natDegree) (Ψ * (p.reverse : PowerSeries ℂ)) := by
    intro p t
    rw [aeval_shift_apply,
      Polynomial.sum_over_range p (fun n => zero_smul ℂ (PowerSeries.coeff (t + n) Ψ)), mul_comm,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      omega
    · intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      simp only [Polynomial.coeff_coe, Polynomial.coeff_reverse]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (show p.natDegree < Polynomial.revAt p.natDegree j by
          rw [Polynomial.revAt_eq_self_of_lt (by omega)]; omega), zero_mul]
    · intro j hj _
      simp only [Finset.mem_range] at hj
      simp only [Polynomial.coeff_coe, smul_eq_mul, Polynomial.coeff_reverse]
      rw [Polynomial.revAt_le (by omega), show p.natDegree + 1 - 1 - j = p.natDegree - j by omega,
        show t + (p.natDegree - j) = t + p.natDegree - j by omega]
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨PowerSeries.trunc p.natDegree (Ψ * (p.reverse : PowerSeries ℂ)), p.reverse,
      by rwa [Polynomial.coeff_zero_reverse, Polynomial.leadingCoeff_ne_zero], ?_⟩
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
      rw [add_comm, ← key, h]
      rfl
  · rintro ⟨P, Q, hQ, h⟩
    have hrev : Q.reverse ≠ 0 := fun h0 => hQ <| by
      rw [Polynomial.reverse_eq_zero] at h0
      simp [h0]
    have hQrev : Q.reverse.natDegree = Q.natDegree := by
      rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.2 (.inr hQ), tsub_zero]
    have hQ2 : Q.reverse.reverse = Q := by
      rw [Polynomial.reverse, hQrev, Polynomial.reverse, Polynomial.reflect_reflect]
    refine ⟨X ^ (P.natDegree + 1) * Q.reverse, mul_ne_zero (pow_ne_zero _ X_ne_zero) hrev, ?_⟩
    funext t
    have hpow : ∀ (a : ℕ) (u : ℕ → ℂ) (t : ℕ), ((shift ℂ) ^ a) u t = u (t + a) := by
      intro a u t
      have := aeval_shift_apply (X ^ a) u t
      rwa [map_pow, aeval_X, X_pow_eq_monomial,
        Polynomial.sum_monomial_index _ _ (zero_smul ℂ _), one_smul] at this
    rw [map_mul, map_pow, aeval_X, End.mul_apply, hpow, key, hQ2, h, Polynomial.coeff_coe,
      Pi.zero_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end QuantumAffine.Recurrent
