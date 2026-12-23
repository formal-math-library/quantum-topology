/-
The series (1 - y)^a and the Euler derivative of Laurent series.
-/
import Canon.Lemmas.SymmetricFunction.CompleteSeries
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.LaurentSeries

/-!
# Powers of `1 - y`

For `a` in a ring over the rational numbers `powOneSub a` is the series `(1 - y)^a`.  Combinations
of such series with polynomial coefficients and exponents in different classes modulo the integers
are independent: differentiating removes one term and keeps the others.  On Laurent series `theta`
is the derivation `y d/dy`.

## Main results

* `TopologicalVertex.Continuation.powOneSub_add`: exponents add.
* `TopologicalVertex.Continuation.eq_zero_of_sum_mul_powOneSub`: independence.
* `TopologicalVertex.Continuation.theta_mul`: the rule of Leibniz.
-/

noncomputable section

open Finset PowerSeries SymmetricFunction

namespace TopologicalVertex.Continuation

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The series `(1 - y)^a`. -/
def powOneSub (a : K) : PowerSeries K :=
  completeSeries fun _ => -a

/-- The exponents add. -/
theorem powOneSub_add (a b : K) : powOneSub (a + b) = powOneSub a * powOneSub b := by
  rw [powOneSub, powOneSub, powOneSub, ← completeSeries_add]
  congr 1
  funext k
  simp
  ring

/-- The exponent `0`. -/
@[simp]
theorem powOneSub_zero : powOneSub (0 : K) = 1 := by
  ext n
  simp [powOneSub, completeSeries, completeOfPowerSum_zero_fun, coeff_one]

/-- The constant term is `1`. -/
@[simp]
theorem constantCoeff_powOneSub (a : K) : constantCoeff (powOneSub a) = 1 :=
  constantCoeff_completeSeries _

/-- The exponent `1`. -/
theorem powOneSub_one : powOneSub (1 : K) = 1 - X := by
  have h := completeSeries_neg_pow (1 : K)
  simpa [powOneSub] using h

/-- The derivative lowers the exponent by `1`. -/
theorem derivative_powOneSub (a : K) :
    d⁄dX K (powOneSub a) = C (-a) * powOneSub (a - 1) := by
  have hgeom : powerSumSeries (fun _ => -a) * powOneSub (1 : K) = C (-a) := by
    rw [powOneSub_one]
    ext n
    rcases n with _ | n <;> simp [powerSumSeries, mul_sub]
  calc d⁄dX K (powOneSub a) = powerSumSeries (fun _ => -a) * powOneSub a := derivative_completeSeries _
    _ = powerSumSeries (fun _ => -a) * powOneSub (1 + (a - 1)) := by rw [add_sub_cancel]
    _ = C (-a) * powOneSub (a - 1) := by rw [powOneSub_add, ← mul_assoc, hgeom]

/-- The derivative of a polynomial times a power of `1 - y`, up to that power lowered by `1`. -/
def derivStep (a : K) (p : Polynomial K) : Polynomial K :=
  Polynomial.derivative p * (1 - Polynomial.X) - Polynomial.C a * p

/-- The derivative of a polynomial times a power of `1 - y`. -/
theorem derivative_mul_powOneSub (a : K) (p : Polynomial K) :
    d⁄dX K ((p : PowerSeries K) * powOneSub a) =
      (derivStep a p : PowerSeries K) * powOneSub (a - 1) := by
  rw [Derivation.leibniz, derivative_powOneSub, smul_eq_mul, smul_eq_mul, derivative_coe, derivStep,
    Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C,
    show powOneSub a = (1 - X) * powOneSub (a - 1) by
      rw [← powOneSub_one, ← powOneSub_add, add_sub_cancel],
    map_neg]
  ring

omit [Algebra ℚ K] in
/-- The coefficients of `derivStep`. -/
theorem coeff_derivStep (a : K) (p : Polynomial K) (n : ℕ) :
    (derivStep a p).coeff n = ((n : K) + 1) * p.coeff (n + 1) - ((n : K) + a) * p.coeff n := by
  rw [derivStep, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_sub, mul_one,
    Polynomial.coeff_sub, Polynomial.coeff_derivative]
  rcases n with _ | n
  · simp
  · rw [Polynomial.coeff_mul_X, Polynomial.coeff_derivative]
    push_cast
    ring

/-- Repeated derivatives of a polynomial times a power of `1 - y`. -/
theorem iterate_derivative_mul_powOneSub (a : K) (p : Polynomial K) (k : ℕ) :
    ∃ p' : Polynomial K, (d⁄dX K)^[k] ((p : PowerSeries K) * powOneSub a) =
        (p' : PowerSeries K) * powOneSub (a - k) ∧
      p'.natDegree ≤ p.natDegree ∧
      p'.coeff p.natDegree = (∏ i ∈ range k, -((p.natDegree : K) + a - i)) * p.coeff p.natDegree := by
  induction k with
  | zero => exact ⟨p, by simp, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq, hdeg, hc⟩ := ih
    have hd : (derivStep (a - k) q).natDegree ≤ p.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
      have e1 : q.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have e2 : q.coeff (N + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_derivStep, e1, e2, mul_zero, mul_zero, sub_zero]
    refine ⟨derivStep (a - k) q, ?_, hd, ?_⟩
    · rw [Function.iterate_succ_apply', hq, derivative_mul_powOneSub, Nat.cast_succ, ← sub_sub]
    · rw [prod_range_succ, mul_right_comm, ← hc]
      have e2 : q.coeff (p.natDegree + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_derivStep, e2]
      ring

/-- **Independence**: exponents whose differences are not integers give independent series over
the polynomials. -/
theorem eq_zero_of_sum_mul_powOneSub {F : Type*} [Field F] [Algebra ℚ F] {ι : Type*}
    (S : Finset ι) (p : ι → Polynomial F) (γ : ι → F)
    (hγ : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ z : ℤ, γ s - γ t ≠ z)
    (h : ∑ s ∈ S, (p s : PowerSeries F) * powOneSub (γ s) = 0) :
    ∀ s ∈ S, p s = 0 := by
  classical
  induction S using Finset.induction_on generalizing p γ with
  | empty => simp
  | @insert t S ht ih =>
    set d := (p t).natDegree + 1 with hd
    have h' : ∑ s ∈ insert t S, (p s : PowerSeries F) * powOneSub (γ s - γ t) = 0 := by
      have := congrArg (powOneSub (-γ t) * ·) h
      simp only [mul_zero, mul_sum] at this
      refine Eq.trans (sum_congr rfl fun s _ => ?_) this
      rw [mul_left_comm, ← powOneSub_add, neg_add_eq_sub]
    have h'' := congrArg (d⁄dX F)^[d] h'
    rw [sum_insert ht, sub_self, powOneSub_zero, mul_one, iterate_map_add, iterate_map_zero,
      show ((d⁄dX F)^[d]) (p t : PowerSeries F) = 0 by
        have key : ∀ (m : ℕ) (q : Polynomial F),
            (d⁄dX F)^[m] (q : PowerSeries F) = ((Polynomial.derivative^[m] q : Polynomial F) :) := by
          intro m
          induction m with
          | zero => intro q; rfl
          | succ m ihm =>
            intro q
            rw [Function.iterate_succ_apply', ihm, derivative_coe,
              Function.iterate_succ_apply' (f := Polynomial.derivative)]
        rw [key, Polynomial.iterate_derivative_eq_zero (by omega), Polynomial.coe_zero],
      zero_add] at h''
    have hsum : ∀ (s : Finset ι) (f : ι → PowerSeries F),
        (d⁄dX F)^[d] (∑ x ∈ s, f x) = ∑ x ∈ s, (d⁄dX F)^[d] (f x) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [iterate_map_zero]
      | @insert a s ha ihs => rw [sum_insert ha, sum_insert ha, iterate_map_add, ihs]
    rw [hsum] at h''
    choose q hq hqd hqc using fun s => iterate_derivative_mul_powOneSub (γ s - γ t) (p s) d
    have hne : ∀ s ∈ S, ∀ u ∈ S, s ≠ u → ∀ z : ℤ,
        (γ s - γ t - (d : F)) - (γ u - γ t - (d : F)) ≠ z := fun s hs u hu hsu z => by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact hγ s (mem_insert_of_mem hs) u (mem_insert_of_mem hu) hsu z
    have hq0 := ih q (fun s => γ s - γ t - (d : F)) hne (by simpa only [hq] using h'')
    have hS : ∀ s ∈ S, p s = 0 := fun s hs => by
      by_contra hps
      have hc := hqc s
      rw [hq0 s hs, Polynomial.coeff_zero] at hc
      rcases mul_eq_zero.1 hc.symm with hprod | hlead
      · obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 hprod
        refine hγ s (mem_insert_of_mem hs) t (mem_insert_self _ _) (fun e => ht (e ▸ hs))
          ((i : ℤ) - (p s).natDegree) ?_
        push_cast
        linear_combination -hi
      · exact hps (Polynomial.leadingCoeff_eq_zero.1 hlead)
    intro s hs
    rcases mem_insert.1 hs with rfl | hs
    · rw [sum_insert ht, sub_self, powOneSub_zero, mul_one,
        sum_eq_zero fun u hu => by rw [hS u hu, Polynomial.coe_zero, zero_mul], add_zero] at h'
      exact Polynomial.coe_eq_zero_iff.1 h'
    · exact hS s hs

section Geometric

variable {R : Type*} [CommRing R]

/-- The series `y / (1 - y)`. -/
def geomTail : PowerSeries R :=
  mk fun n => if n = 0 then 0 else 1

/-- `(1 - y) (y / (1 - y)) = y`. -/
theorem one_sub_X_mul_geomTail : (1 - X : PowerSeries R) * geomTail = X := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  rcases n with _ | _ | n <;> simp [geomTail, coeff_X]

end Geometric

section Euler

variable {R : Type*} [CommRing R]

/-- The derivation `y d/dy` of Laurent series. -/
def theta : LaurentSeries R →ₗ[R] LaurentSeries R where
  toFun F := ⟨fun n => (n : R) * F.coeff n, F.isPWO_support.mono fun n hn h0 => hn (by simp [h0])⟩
  map_add' F G := by ext n; simp [mul_add]
  map_smul' c F := by ext n; simp [mul_left_comm]

/-- The coefficients of the derivative. -/
@[simp]
theorem coeff_theta (F : LaurentSeries R) (n : ℤ) : (theta F).coeff n = (n : R) * F.coeff n :=
  rfl

/-- **The rule of Leibniz.** -/
theorem theta_mul (F G : LaurentSeries R) : theta (F * G) = theta F * G + F * theta G := by
  ext n
  rw [coeff_theta, HahnSeries.coeff_add, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_left' (x := theta F) (y := G) F.isPWO_support
      (fun m hm h0 => hm (by simp [h0])),
    HahnSeries.coeff_mul_right' (x := F) (y := theta G) G.isPWO_support
      (fun m hm h0 => hm (by simp [h0])), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨-, -, hx⟩ := Finset.mem_antidiagonal.1 hx
  rw [coeff_theta, coeff_theta, ← hx]
  push_cast
  ring

/-- Constants have derivative `0`. -/
@[simp]
theorem theta_C (c : R) : theta (HahnSeries.C c) = 0 := by
  ext n
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h]

end Euler

end TopologicalVertex.Continuation
