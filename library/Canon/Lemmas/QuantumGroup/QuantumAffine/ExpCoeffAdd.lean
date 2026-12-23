/-
Sums and rescalings in exponential series.
-/
import Canon.Lemmas.QuantumGroup.GTL.LogCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Sums and rescalings in exponential series

For pairwise commuting exponents the exponential of a sum is the product of the exponentials;
multiplying the `m`-th exponent by `h ^ m` multiplies the `n`-th coefficient by `h ^ n`.

## Main statements

* `QuantumGroup.QuantumAffine.expCoeff_pow_smul`, `expCoeff_add_of_commute`.
-/

open Finset

namespace QuantumGroup.QuantumAffine

/-- The exponential coefficients are homogeneous. -/
theorem expCoeff_pow_smul {A : Type*} [Ring A] [Algebra ℂ A] (h : ℂ) (e : ℕ → A) (n : ℕ) :
    expCoeff (fun m => h ^ m • e m) n = h ^ n • expCoeff e n := by
  have key : ∀ l n : ℕ,
      PowerSeries.coeff n ((PowerSeries.mk fun m => if m = 0 then 0 else h ^ m • e m) ^ l) =
        h ^ n • PowerSeries.coeff n ((PowerSeries.mk fun m => if m = 0 then 0 else e m) ^ l) := by
    intro l
    induction l with
    | zero =>
      intro n
      rcases n with _ | n <;> simp
    | succ l ih =>
      intro n
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [ih, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.mem_antidiagonal.1 hx]
      split_ifs
      · simp
      · rw [smul_mul_smul_comm, pow_add]
  simp only [expCoeff, key, Finset.smul_sum, smul_comm (h ^ n)]

/-- In a commutative algebra the exponential of a sum is the product of the exponentials. -/
theorem mk_expCoeff_add_of_commRing {R : Type*} [CommRing R] [Algebra ℂ R] (a b : ℕ → R) :
    PowerSeries.mk (expCoeff fun m => a m + b m) =
      PowerSeries.mk (expCoeff a) * PowerSeries.mk (expCoeff b) := by
  have hd : ∀ a : ℕ → R, PowerSeries.derivative R (PowerSeries.mk (expCoeff a)) =
      PowerSeries.mk (fun i => ((i : R) + 1) * a (i + 1)) * PowerSeries.mk (expCoeff a) := by
    intro a
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, mul_comm,
      show ((n : R) + 1) * expCoeff a (n + 1) = ((n : ℂ) + 1) • expCoeff a (n + 1) by
        simp [Algebra.smul_def],
      GTL.expCoeff_succ, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Algebra.smul_def, mul_assoc]
  set P := PowerSeries.mk (expCoeff a) * PowerSeries.mk (expCoeff b) with hP
  have hPd : PowerSeries.derivative R P =
      PowerSeries.mk (fun i => ((i : R) + 1) * (a (i + 1) + b (i + 1))) * P := by
    rw [hP, Derivation.leibniz, hd a, hd b, smul_eq_mul, smul_eq_mul,
      show PowerSeries.mk (fun i : ℕ => ((i : R) + 1) * (a (i + 1) + b (i + 1))) =
        PowerSeries.mk (fun i : ℕ => ((i : R) + 1) * a (i + 1)) +
          PowerSeries.mk (fun i : ℕ => ((i : R) + 1) * b (i + 1)) by ext n; simp [mul_add]]
    ring
  clear_value P
  ext n
  rw [PowerSeries.coeff_mk]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [expCoeff_zero, hP, PowerSeries.coeff_mul]
      simp [expCoeff_zero]
    · refine smul_right_injective R (Nat.cast_add_one_ne_zero n : (n : ℂ) + 1 ≠ 0) ?_
      simp only [GTL.expCoeff_succ]
      have h := congrArg (PowerSeries.coeff n) hPd
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_comm] at h
      rw [Algebra.smul_def, map_add, map_natCast, map_one, h]
      refine sum_congr rfl fun i hi => ?_
      rw [PowerSeries.coeff_mk, ih _ (by simp at hi; omega)]
      simp [Algebra.smul_def, mul_assoc]

/-- The exponential of a sum of commuting exponents is the product of the exponentials. -/
theorem expCoeff_add_of_commute {A : Type*} [Ring A] [Algebra ℂ A] {a b : ℕ → A}
    (haa : ∀ i j, Commute (a i) (a j)) (hbb : ∀ i j, Commute (b i) (b j))
    (hab : ∀ i j, Commute (a i) (b j)) (n : ℕ) :
    expCoeff (fun m => a m + b m) n = ∑ x ∈ antidiagonal n, expCoeff a x.1 * expCoeff b x.2 := by
  set s : Set A := Set.range a ∪ Set.range b
  have hs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    exacts [haa i j, hab i j, (hab j i).symm, hbb i j]
  let : CommRing (Algebra.adjoin ℂ s) :=
    { (inferInstance : Ring (Algebra.adjoin ℂ s)) with
      mul_comm := fun x y => Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2
        fun z hz => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
          fun w hw => hs z hz w hw).symm) }
  set a' : ℕ → Algebra.adjoin ℂ s := fun i => ⟨a i, Algebra.subset_adjoin (.inl ⟨i, rfl⟩)⟩
  set b' : ℕ → Algebra.adjoin ℂ s := fun i => ⟨b i, Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩
  have h := congrArg (PowerSeries.coeff n) (mk_expCoeff_add_of_commRing a' b')
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at h
  have h' := congrArg (Algebra.adjoin ℂ s).val h
  simp only [PowerSeries.coeff_mk, map_sum, map_mul, map_expCoeff, map_add] at h'
  exact h'

end QuantumGroup.QuantumAffine
