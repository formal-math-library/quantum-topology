/-
The principal specialisation is evaluation at a geometric progression.
-/
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.SymmetricFunction.Macdonald
import Canon.SymmetricFunction.PowerSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# The principal specialisation

## Main results

* `SymmetricFunction.principalSpecialization_pow_X`: at `a = t^N` the complete functions become
  those of `1, t, …, t^(N-1)`.
* `SymmetricFunction.principalSpecialization_powerSum`: `p_k ↦ (1 - a^k) / (1 - t^k)`.
-/

noncomputable section

open Finset MvPolynomial JacobiTrudi

namespace SymmetricFunction

/-- The complete functions of a geometric progression. -/
theorem completeHom_geometric_mul_prod {C : Type*} [CommRing C] (t : C) (N k : ℕ) :
    completeHom (fun i : Fin N => t ^ (i : ℕ)) k * ∏ j ∈ range k, (1 - t ^ (j + 1)) =
      ∏ j ∈ range k, (1 - t ^ N * t ^ j) := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp [completeHom_zero]
    | succ k =>
      rw [prod_range_succ' (fun j => 1 - t ^ 0 * t ^ j), completeHom, univ_eq_empty, prod_empty,
        PowerSeries.coeff_one, if_neg k.succ_ne_zero]
      simp
  | succ N ih =>
    induction k with
    | zero => simp [completeHom_zero]
    | succ k ihk =>
      rw [completeHom_succ_eq_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [add_mul, ih (k + 1), prod_range_succ (fun j => 1 - t ^ (j + 1)), mul_assoc (t ^ N),
        ← mul_assoc (completeHom _ k), ihk, prod_range_succ' (fun j => 1 - t ^ N * t ^ j),
        prod_range_succ (fun j => 1 - t ^ (N + 1) * t ^ j),
        Finset.prod_congr rfl fun j _ =>
          show (1 : C) - t ^ N * t ^ (j + 1) = 1 - t ^ (N + 1) * t ^ j by ring]
      ring

variable {K : Type*} [Field K] {t : K}

/-- At `a = t^N` the value of `h_(m+1)` is that at `1, t, …, t^(N-1)`. -/
theorem principalSpecialization_pow_X (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (N m : ℕ) :
    principalSpecialization t (t ^ N) (X m) =
      completeHom (fun i : Fin N => t ^ (i : ℕ)) (m + 1) := by
  have h := completeHom_geometric_mul_prod t N (m + 1)
  rw [principalSpecialization, aeval_X]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, prod_mul_distrib]
  rw [← h, mul_assoc, ← prod_mul_distrib, prod_eq_one fun i _ => mul_inv_cancel₀
    (sub_ne_zero.2 (ht i).symm), mul_one]

/-- An algebra map that sends the complete functions to those of `x` sends the power sums to
theirs. -/
theorem map_powerSum_eq_sum_pow {N : ℕ} (φ : MvPolynomial ℕ K →ₐ[K] K) (x : Fin N → K)
    (hφ : ∀ m, φ (X m) = completeHom x (m + 1)) (k : ℕ) :
    φ (powerSum K (k + 1)) = ∑ i, x i ^ (k + 1) := by
  have hc : ∀ n : ℕ, φ (complete K (n : ℤ)) = completeHom x n := fun n => by
    cases n with
    | zero => simp [complete, completeHom_zero]
    | succ n => rw [complete, if_neg (by omega), if_neg (by omega), hφ]; congr 1
  refine eq_sum_pow_of_newton x (p := fun j => φ (powerSum K j)) (fun j => ?_) k
  have h := congrArg φ (powerSum.eq_2 K j)
  rw [map_sub, map_mul, map_natCast, map_sum,
    show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl, hc] at h
  rw [sum_range_succ, Nat.sub_self, completeHom_zero, mul_one, h, ← Fin.sum_univ_eq_sum_range]
  have e : ∀ i : Fin j, φ (powerSum K ((i : ℕ) + 1) * complete K ((j : ℤ) - (i : ℕ))) =
      φ (powerSum K ((i : ℕ) + 1)) * completeHom x (j - i) := fun i => by
    rw [map_mul, ← Nat.cast_sub i.2.le, hc]
  simp only [e]
  ring

/-- The specialisation at `a` factors through the one at a variable. -/
theorem principalSpecialization_eq_aeval {R : Type*} [CommRing R] [Algebra K R] (t : K) (a : R)
    (P : MvPolynomial ℕ K) :
    principalSpecialization t a P =
      Polynomial.aeval a (principalSpecialization t (Polynomial.X : Polynomial K) P) := by
  rw [← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun m => ?_) P
  simp [principalSpecialization, map_prod]

/-- **The value of the power sum** `p_k`. -/
theorem principalSpecialization_powerSum {R : Type*} [CommRing R] [Algebra K R]
    (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (a : R) (k : ℕ) :
    principalSpecialization t a (powerSum K (k + 1)) * algebraMap K R (1 - t ^ (k + 1)) =
      1 - a ^ (k + 1) := by
  rcases eq_or_ne t 0 with rfl | h0
  · have h1 : ∀ m : ℕ, principalSpecialization (0 : K) a (X m) = 1 - a := fun m => by
      simp [principalSpecialization, prod_range_succ']
    have key : ∀ j, principalSpecialization (0 : K) a (powerSum K (j + 1)) = 1 - a ^ (j + 1) := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        rw [powerSum, map_sub, map_mul, map_natCast, map_sum,
          show complete K ((j : ℤ) + 1) = X j by
            rw [complete, if_neg (by omega), if_neg (by omega)]; congr 1, h1,
          sum_congr rfl fun (i : Fin j) _ => by
            rw [map_mul, ih _ i.2, complete, if_neg (by omega), if_neg (by omega), h1],
          ← sum_mul, sum_sub_distrib, Fin.sum_univ_eq_sum_range fun i => a ^ (i + 1)]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, pow_succ,
          ← sum_mul]
        have hg := geom_sum_mul a j
        push_cast
        linear_combination -a * hg
    simp [key]
  have hpoly : principalSpecialization t (Polynomial.X : Polynomial K) (powerSum K (k + 1)) *
      Polynomial.C (1 - t ^ (k + 1)) = 1 - Polynomial.X ^ (k + 1) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (f := fun N : ℕ => t ^ N) fun i j hij => ?_))
    · rintro _ ⟨N, rfl⟩
      have hN := map_powerSum_eq_sum_pow (principalSpecialization t (t ^ N)) _
        (principalSpecialization_pow_X ht N) k
      simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← Polynomial.coe_aeval_eq_eval, ← principalSpecialization_eq_aeval, hN,
        Fin.sum_univ_eq_sum_range fun i => (t ^ i) ^ (k + 1)]
      have hg := geom_sum_mul (t ^ (k + 1)) N
      simp only [← pow_mul] at hg ⊢
      simp only [Nat.mul_comm _ (k + 1)] at hg ⊢
      linear_combination -hg
    · by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
        exact ht d (mul_left_cancel₀ (pow_ne_zero i h0) (by
          simpa [pow_add, mul_assoc] using hij.symm))
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
        exact ht d (mul_left_cancel₀ (pow_ne_zero j h0) (by
          simpa [pow_add, mul_assoc] using hij))
  have h := congrArg (Polynomial.aeval a) hpoly
  rw [map_mul, ← principalSpecialization_eq_aeval, Polynomial.aeval_C] at h
  simpa using h

end SymmetricFunction
