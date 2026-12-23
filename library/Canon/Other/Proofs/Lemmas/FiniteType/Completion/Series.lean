import Canon.Other.Proofs.FiniteType.GradedCompletion
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.LowDegree
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Nat.Choose.Cast

/-!
# Exponential and logarithm in a graded completion

Evaluation of power series is compatible with substitution and with maps of completions, the
exponential turns sums of commuting elements into products, and it is inverse to the logarithm.
-/

namespace Canon.GradedCompletion

open Finset

open PowerSeries (derivative)

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

@[simp]
theorem evalSeries_X (x : gradedCompletion 𝒜) (hx : component 0 x = 0) :
    evalSeries x hx PowerSeries.X = x := by
  refine ext fun n => ?_
  rw [component_evalSeries]
  rcases n with _ | n
  · simp [hx]
  · rw [sum_eq_single 1 (fun k _ hk => by simp [PowerSeries.coeff_X, hk]) (by simp)]
    simp

theorem component_zero_evalSeries (x : gradedCompletion 𝒜) (hx : component 0 x = 0)
    (f : PowerSeries R) :
    component 0 (evalSeries x hx f) = algebraMap R A (PowerSeries.constantCoeff f) := by
  rw [component_evalSeries]
  simp [component_one, Algebra.algebraMap_eq_smul_one]

theorem evalSeries_subst (x : gradedCompletion 𝒜) (hx : component 0 x = 0) (f g : PowerSeries R)
    (hg : PowerSeries.constantCoeff g = 0) :
    evalSeries (evalSeries x hx g) (by simp [component_zero_evalSeries, hg]) f =
      evalSeries x hx (f.subst g) := by
  refine ext fun n => ?_
  have hlt : ∀ k j : ℕ, j < k → PowerSeries.coeff j (g ^ k) = 0 := by
    intro k j hj
    have hdvd : (PowerSeries.X : PowerSeries R) ^ k ∣ g ^ k :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hg) k
    exact PowerSeries.X_pow_dvd_iff.mp hdvd j hj
  simp only [component_evalSeries, ← map_pow, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_smul, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hg),
    finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · simp
  · intro k hk
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hk
    simp only [mem_range] at hj
    simp only [coe_range, Set.mem_Iio]
    by_contra hk'
    exact hk (by rw [hlt k j (by omega), mul_zero])

theorem evalSeries_congr {x y : gradedCompletion 𝒜} (h : x = y) (hx : component 0 x = 0)
    (f : PowerSeries R) : evalSeries x hx f = evalSeries y (h ▸ hx) f := by
  subst h; rfl

theorem component_zero_add {x y : gradedCompletion 𝒜} (hx : component 0 x = 0)
    (hy : component 0 y = 0) : component 0 (x + y) = 0 := by
  rw [map_add, hx, hy, add_zero]

theorem map_evalSeries {B : Type*} [Ring B] [Algebra R B] {ℬ : ℕ → Submodule R B}
    [SetLike.GradedMonoid ℬ] (φ : A →ₐ[R] B) (hφ : ∀ k, ∀ a ∈ 𝒜 k, φ a ∈ ℬ k)
    (x : gradedCompletion 𝒜) (hx : component 0 x = 0) (f : PowerSeries R) :
    (GradedCompletion.map φ hφ (evalSeries x hx f) : gradedCompletion ℬ) =
      evalSeries (GradedCompletion.map φ hφ x) (by simp [hx]) f := by
  refine ext fun n => ?_
  simp [component_evalSeries, ← map_pow, map_sum]

variable [Algebra ℚ R]

theorem exp_add_of_commute {x y : gradedCompletion 𝒜} (hx : component 0 x = 0)
    (hy : component 0 y = 0) (hc : Commute x y) :
    exp (x + y) (component_zero_add hx hy) = exp x hx * exp y hy := by
  show seriesSum (fun k => PowerSeries.coeff k (PowerSeries.exp R) • (x + y) ^ k) =
    seriesSum (fun k => PowerSeries.coeff k (PowerSeries.exp R) • x ^ k) *
      seriesSum (fun k => PowerSeries.coeff k (PowerSeries.exp R) • y ^ k)
  rw [seriesSum_mul (fun k => Submodule.smul_mem _ _ (pow_mem_degreeGE hx k))
    (fun k => Submodule.smul_mem _ _ (pow_mem_degreeGE hy k))]
  refine congrArg seriesSum (funext fun k => ?_)
  rw [hc.add_pow, Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← nsmul_eq_mul', Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_comm,
    ← smul_assoc]
  congr 1
  simp only [PowerSeries.coeff_exp, nsmul_eq_mul, ← map_natCast (algebraMap ℚ R), ← map_mul]
  refine congrArg _ ?_
  rw [Nat.cast_choose ℚ (by omega : i ≤ k)]
  field_simp

theorem exp_zero : exp (0 : gradedCompletion 𝒜) (map_zero _) = 1 := by
  refine ext fun n => ?_
  rw [exp, component_evalSeries,
    sum_eq_single 0 (fun k _ hk => by simp [zero_pow hk]) (by simp)]
  simp

theorem component_zero_log (x : gradedCompletion 𝒜) (hx : component 0 x = 1) :
    component 0 (log x hx) = 0 := by
  simp [log_eq_evalSeries, component_zero_evalSeries]

theorem logOf_exp : PowerSeries.logOf (PowerSeries.exp R) = PowerSeries.X := by
  have : IsAddTorsionFree R := IsAddTorsionFree.of_module_rat R
  have hsub : PowerSeries.HasSubst (PowerSeries.exp R - 1) := PowerSeries.HasSubst.exp_sub_one
  refine PowerSeries.derivative.ext ?_ ?_
  · have hgeo : (1 + PowerSeries.X) * derivative R (PowerSeries.log R) = 1 := by
      rw [PowerSeries.deriv_log, add_mul, one_mul]
      ext (_ | n) <;> simp [pow_succ]
    have h := congrArg (PowerSeries.subst (PowerSeries.exp R - 1)) hgeo
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_add hsub, PowerSeries.subst_X hsub,
      ← PowerSeries.coe_substAlgHom hsub, map_one, PowerSeries.coe_substAlgHom hsub,
      add_sub_cancel] at h
    rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hsub, map_sub,
      Derivation.map_one_eq_zero, sub_zero, PowerSeries.derivative_exp, mul_comm, h]
    simp
  · simp [PowerSeries.constantCoeff_logOf]

theorem subst_log_exp :
    (PowerSeries.exp R).subst (PowerSeries.log R) = 1 + PowerSeries.X := by
  set g := (PowerSeries.exp R).subst (PowerSeries.log R) with hg
  have hsub : PowerSeries.HasSubst (PowerSeries.log R) := PowerSeries.HasSubst.log
  have hgeo : (1 + PowerSeries.X) * derivative R (PowerSeries.log R) = 1 := by
    rw [PowerSeries.deriv_log, add_mul, one_mul]
    ext (_ | n) <;> simp [pow_succ]
  have hd : (1 + PowerSeries.X) * derivative R g = g := by
    rw [hg, PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, mul_left_comm, hgeo,
      mul_one]
  have h0 : PowerSeries.coeff 0 g = 1 := by
    rw [hg, PowerSeries.coeff_subst' hsub, finsum_eq_single _ 0]
    · simp
    · intro k hk
      simp [PowerSeries.constantCoeff_log, zero_pow hk]
  have hcancel : ∀ (n : ℕ) (c : R), c * ((n : R) + 1) = 0 → c = 0 := by
    intro n c hc
    have h : (n : R) + 1 = algebraMap ℚ R ((n : ℚ) + 1) := by simp
    rw [h] at hc
    have hu : IsUnit (algebraMap ℚ R ((n : ℚ) + 1)) :=
      (IsUnit.mk0 ((n : ℚ) + 1) (by positivity)).map _
    exact hu.mul_left_eq_zero.mp hc
  have h1 : PowerSeries.coeff 1 g = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hd
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_zero_X_mul,
      h0] at h
    simpa using h
  have h2 : ∀ n, PowerSeries.coeff (n + 2) g = 0 := by
    intro n
    induction n with
    | zero =>
      have h := congrArg (PowerSeries.coeff 1) hd
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, h1, zero_add, Nat.cast_zero] at h
      exact hcancel 1 _ (by linear_combination h)
    | succ n ih =>
      have h := congrArg (PowerSeries.coeff (n + 2)) hd
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, ih, zero_mul, add_zero] at h
      exact hcancel (n + 2) _ (by linear_combination h)
  ext (_ | _ | n)
  · simp [h0]
  · simp [h1]
  · simp [h2, PowerSeries.coeff_X]

theorem log_exp (x : gradedCompletion 𝒜) (hx : component 0 x = 0) :
    log (exp x hx) (component_zero_exp x hx) = x := by
  have h : exp x hx - 1 = evalSeries x hx (PowerSeries.exp R - 1) := by simp [exp]
  rw [log_eq_evalSeries, evalSeries_congr h, evalSeries_subst x hx _ _ (by simp),
      ← PowerSeries.logOf_eq,
    logOf_exp, evalSeries_X]

theorem exp_log (x : gradedCompletion 𝒜) (hx : component 0 x = 1) :
    exp (log x hx) (component_zero_log x hx) = x := by
  rw [exp]
  simp only [log_eq_evalSeries]
  rw [evalSeries_subst (x - 1) (by simp [component_one, hx]) (PowerSeries.exp R)
      (PowerSeries.log R) PowerSeries.constantCoeff_log, subst_log_exp, map_add, map_one,
    evalSeries_X]
  simp

theorem log_congr {x y : gradedCompletion 𝒜} (h : x = y) (hx : component 0 x = 1) :
    log x hx = log y (h ▸ hx) := by
  subst h; rfl

theorem exp_congr {x y : gradedCompletion 𝒜} (h : x = y) (hx : component 0 x = 0) :
    exp x hx = exp y (h ▸ hx) := by
  subst h; rfl

theorem log_mul_of_commute {x y : gradedCompletion 𝒜} (hx : component 0 x = 1)
    (hy : component 0 y = 1) (hc : Commute (log x hx) (log y hy)) (h : component 0 (x * y) = 1) :
    log (x * y) h = log x hx + log y hy := by
  have he := exp_add_of_commute (component_zero_log x hx) (component_zero_log y hy) hc
  rw [exp_log, exp_log] at he
  rw [log_congr he.symm, log_exp]

end Canon.GradedCompletion
