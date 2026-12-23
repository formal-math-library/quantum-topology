import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The Anderson–Moore–Vafa equations in a module

Let `N : I → I → I → ℕ` be the structure constants of a fusion rule on a finite label set
(`N x y z` is the multiplicity of `z` in the product of `x` and `y`), and let `τ : I → M` be
elements of a module over a commutative ring `R` satisfying the Anderson–Moore–Vafa equations
(Etingof–Gelaki–Nikshych–Ostrik, Theorem 8.18.1, written additively).  If `d : I → R` is
multiplicative for `N` and invariant under the duality, then `(∑ x, d x ^ 2) ^ 2 * d m` annihilates
`τ m` for every label `m`.  This is the computation in the proof of Corollary 8.18.2 (i).
-/

namespace ModularData

open Finset

variable {I R M : Type*} [Fintype I] [CommRing R] [AddCommGroup M] [Module R M]
variable {N : I → I → I → ℕ} {dual : I → I} {d : I → R} {τ : I → M}

/-- A weighted sum of structure constants over the first label. -/
theorem sum_dim_mul_fusion
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hd : ∀ x y, d x * d y = ∑ z, (N x y z : R) * d z)
    (hddual : ∀ x, d (dual x) = d x) (j p : I) :
    ∑ i, d i * (N i j p : R) = d p * d j := by
  rw [← hddual j, hd p (dual j)]
  exact sum_congr rfl fun i _ => by rw [hfrob i j p, mul_comm]

/-- First step: the Anderson–Moore–Vafa equations summed over the last label with weights `d`. -/
theorem amv_sum_fourth
    (hd : ∀ x y, d x * d y = ∑ z, (N x y z : R) * d z)
    (hamv : ∀ i j m r, (∑ p, N i j p * N p m r) • (τ i + τ j + τ m + τ r)
      = ∑ p, (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r) • τ p)
    (i j m : I) :
    (d i * d j * d m) • (τ i + τ j + τ m) + ∑ r, (d r * ∑ p, (N i j p : R) * N p m r) • τ r
      = ∑ p, ((N i j p : R) * (d p * d m) + (N i m p : R) * (d j * d p)
          + (N j m p : R) * (d i * d p)) • τ p := by
  have h0 : ∀ r, (∑ p, (N i j p : R) * N p m r) • (τ i + τ j + τ m + τ r)
      = ∑ p, ((N i j p : R) * N p m r + (N i m p : R) * N j p r + (N j m p : R) * N i p r) •
          τ p := by
    intro r
    have h := hamv i j m r
    rw [← Nat.cast_smul_eq_nsmul R] at h
    simp_rw [← Nat.cast_smul_eq_nsmul R] at h
    push_cast at h
    exact h
  have hsum : ∑ r, d r * ∑ p, (N i j p : R) * N p m r = d i * d j * d m := by
    calc ∑ r, d r * ∑ p, (N i j p : R) * N p m r
        = ∑ p, (N i j p : R) * ∑ r, (N p m r : R) * d r := by
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by ring
      _ = d i * d j * d m := by
          simp_rw [← hd, ← mul_assoc]
          rw [← sum_mul, ← hd]
  calc (d i * d j * d m) • (τ i + τ j + τ m) + ∑ r, (d r * ∑ p, (N i j p : R) * N p m r) • τ r
      = ∑ r, d r • ((∑ p, (N i j p : R) * N p m r) • (τ i + τ j + τ m + τ r)) := by
        rw [← hsum, sum_smul, ← sum_add_distrib]
        exact sum_congr rfl fun r _ => by rw [smul_smul, ← smul_add, add_assoc]
    _ = ∑ r, ∑ p, (d r * ((N i j p : R) * N p m r + (N i m p : R) * N j p r
          + (N j m p : R) * N i p r)) • τ p := by
        refine sum_congr rfl fun r _ => ?_
        rw [h0 r, smul_sum]
        exact sum_congr rfl fun p _ => by rw [smul_smul]
    _ = ∑ p, ((N i j p : R) * (d p * d m) + (N i m p : R) * (d j * d p)
          + (N j m p : R) * (d i * d p)) • τ p := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_smul]
        congr 1
        rw [hd p m, hd j p, hd i p]
        simp_rw [mul_sum]
        rw [← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun r _ => by ring

/-- Second step: summing over the first label as well, with weights `d`. -/
theorem amv_sum_first_fourth
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hd : ∀ x y, d x * d y = ∑ z, (N x y z : R) * d z)
    (hddual : ∀ x, d (dual x) = d x)
    (hamv : ∀ i j m r, (∑ p, N i j p * N p m r) • (τ i + τ j + τ m + τ r)
      = ∑ p, (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r) • τ p)
    (j m : I) :
    ((∑ x, d x ^ 2) * (d j * d m)) • (τ j + τ m)
      = (∑ x, d x ^ 2) • ∑ p, ((N j m p : R) * d p) • τ p := by
  have key := sum_dim_mul_fusion hfrob hd hddual
  have h1 := fun i => amv_sum_fourth hd hamv i j m
  -- the sum of the equations `h1 i` with weights `d i`
  have h2 : ∑ i, d i • ((d i * d j * d m) • (τ i + τ j + τ m)
        + ∑ r, (d r * ∑ p, (N i j p : R) * N p m r) • τ r)
      = ∑ i, d i • ∑ p, ((N i j p : R) * (d p * d m) + (N i m p : R) * (d j * d p)
          + (N j m p : R) * (d i * d p)) • τ p :=
    sum_congr rfl fun i _ => by rw [h1 i]
  have hL : ∑ i, d i • ((d i * d j * d m) • (τ i + τ j + τ m)
        + ∑ r, (d r * ∑ p, (N i j p : R) * N p m r) • τ r)
      = ∑ p, (d p ^ 2 * (d j * d m)) • τ p + ((∑ x, d x ^ 2) * (d j * d m)) • (τ j + τ m)
        + ∑ p, (d p ^ 2 * (d j * d m)) • τ p := by
    have e1 : ∑ i, d i • ((d i * d j * d m) • (τ i + τ j + τ m))
        = ∑ p, (d p ^ 2 * (d j * d m)) • τ p
          + ((∑ x, d x ^ 2) * (d j * d m)) • (τ j + τ m) := by
      rw [sum_mul, sum_smul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_smul, add_assoc, smul_add]
      congr 2 <;> ring
    have e2 : ∑ i, d i • ∑ r, (d r * ∑ p, (N i j p : R) * N p m r) • τ r
        = ∑ r, (d r ^ 2 * (d j * d m)) • τ r := by
      simp_rw [smul_sum, smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_smul]
      congr 1
      calc ∑ i, d i * (d r * ∑ p, (N i j p : R) * N p m r)
          = ∑ i, ∑ p, d r * (d i * (N i j p : R) * N p m r) := by
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun p _ => by ring
        _ = ∑ p, ∑ i, d r * (d i * (N i j p : R) * N p m r) := sum_comm
        _ = d r * ∑ p, (∑ i, d i * (N i j p : R)) * N p m r := by
            rw [mul_sum]
            refine sum_congr rfl fun p _ => ?_
            rw [sum_mul, mul_sum]
        _ = d r * (d j * ∑ p, d p * (N p m r : R)) := by
            congr 1
            rw [mul_sum]
            exact sum_congr rfl fun p _ => by rw [key]; ring
        _ = d r ^ 2 * (d j * d m) := by
            rw [key]
            ring
    calc ∑ i, d i • ((d i * d j * d m) • (τ i + τ j + τ m)
          + ∑ r, (d r * ∑ p, (N i j p : R) * N p m r) • τ r)
        = ∑ i, d i • ((d i * d j * d m) • (τ i + τ j + τ m))
          + ∑ i, d i • ∑ r, (d r * ∑ p, (N i j p : R) * N p m r) • τ r := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => smul_add _ _ _
      _ = ∑ p, (d p ^ 2 * (d j * d m)) • τ p + ((∑ x, d x ^ 2) * (d j * d m)) • (τ j + τ m)
          + ∑ p, (d p ^ 2 * (d j * d m)) • τ p := by
          rw [e1, e2]
  have hR : ∑ i, d i • ∑ p, ((N i j p : R) * (d p * d m) + (N i m p : R) * (d j * d p)
          + (N j m p : R) * (d i * d p)) • τ p
      = ∑ p, (d p ^ 2 * (d j * d m)) • τ p + ∑ p, (d p ^ 2 * (d j * d m)) • τ p
        + (∑ x, d x ^ 2) • ∑ p, ((N j m p : R) * d p) • τ p := by
    simp_rw [smul_sum, smul_smul]
    rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_smul, ← add_smul, ← add_smul]
    congr 1
    calc ∑ i, d i * ((N i j p : R) * (d p * d m) + (N i m p : R) * (d j * d p)
          + (N j m p : R) * (d i * d p))
        = (∑ i, d i * (N i j p : R)) * (d p * d m) + (∑ i, d i * (N i m p : R)) * (d j * d p)
          + (∑ i, d i ^ 2) * ((N j m p : R) * d p) := by
          simp_rw [sum_mul]
          rw [← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ = d p ^ 2 * (d j * d m) + d p ^ 2 * (d j * d m)
          + (∑ x, d x ^ 2) * ((N j m p : R) * d p) := by
          rw [key, key]
          ring
  rw [hL, hR, add_right_comm] at h2
  exact add_left_cancel h2

/-- The computation in the proof of Corollary 8.18.2 (i) of Etingof–Gelaki–Nikshych–Ostrik:
elements `τ x` of a module that satisfy the Anderson–Moore–Vafa equations are annihilated by
`(∑ x, d x ^ 2) ^ 2 * d m`, for any function `d` that is multiplicative for the structure
constants and invariant under the duality. -/
theorem sq_dim_mul_smul_eq_zero_of_amv
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hd : ∀ x y, d x * d y = ∑ z, (N x y z : R) * d z)
    (hddual : ∀ x, d (dual x) = d x)
    (hamv : ∀ i j m r, (∑ p, N i j p * N p m r) • (τ i + τ j + τ m + τ r)
      = ∑ p, (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r) • τ p)
    (m : I) :
    ((∑ x, d x ^ 2) ^ 2 * d m) • τ m = 0 := by
  have key := sum_dim_mul_fusion hfrob hd hddual
  have h1 := fun j => amv_sum_first_fourth hfrob hd hddual hamv j m
  have h2 : ∑ j, d j • (((∑ x, d x ^ 2) * (d j * d m)) • (τ j + τ m))
      = ∑ j, d j • ((∑ x, d x ^ 2) • ∑ p, ((N j m p : R) * d p) • τ p) :=
    sum_congr rfl fun j _ => by rw [h1 j]
  have hL : ∑ j, d j • (((∑ x, d x ^ 2) * (d j * d m)) • (τ j + τ m))
      = ∑ p, ((∑ x, d x ^ 2) * (d p ^ 2 * d m)) • τ p + ((∑ x, d x ^ 2) ^ 2 * d m) • τ m := by
    have e : (∑ x, d x ^ 2) ^ 2 * d m = ∑ j, d j * ((∑ x, d x ^ 2) * (d j * d m)) := by
      have e' : ∀ j, d j * ((∑ x, d x ^ 2) * (d j * d m))
          = d j ^ 2 * ((∑ x, d x ^ 2) * d m) := fun j => by ring
      simp_rw [e']
      rw [← sum_mul]
      ring
    rw [e, sum_smul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_add]
    congr 2
    ring
  have hR : ∑ j, d j • ((∑ x, d x ^ 2) • ∑ p, ((N j m p : R) * d p) • τ p)
      = ∑ p, ((∑ x, d x ^ 2) * (d p ^ 2 * d m)) • τ p := by
    have e : ∀ p, ∑ j, d j * ((∑ x, d x ^ 2) * ((N j m p : R) * d p))
        = (∑ x, d x ^ 2) * (d p ^ 2 * d m) := by
      intro p
      have e' : ∀ j, d j * ((∑ x, d x ^ 2) * ((N j m p : R) * d p))
          = d j * (N j m p : R) * ((∑ x, d x ^ 2) * d p) := fun j => by ring
      simp_rw [e']
      rw [← sum_mul, key]
      ring
    calc ∑ j, d j • ((∑ x, d x ^ 2) • ∑ p, ((N j m p : R) * d p) • τ p)
        = ∑ j, ∑ p, (d j * ((∑ x, d x ^ 2) * ((N j m p : R) * d p))) • τ p := by
          refine sum_congr rfl fun j _ => ?_
          rw [smul_sum, smul_sum]
          exact sum_congr rfl fun p _ => by rw [smul_smul, smul_smul, mul_assoc]
      _ = ∑ p, (∑ j, d j * ((∑ x, d x ^ 2) * ((N j m p : R) * d p))) • τ p := by
          rw [sum_comm]
          exact sum_congr rfl fun p _ => by rw [sum_smul]
      _ = ∑ p, ((∑ x, d x ^ 2) * (d p ^ 2 * d m)) • τ p :=
          sum_congr rfl fun p _ => by rw [e p]
  rw [hL, hR] at h2
  exact add_left_cancel (a := ∑ p, ((∑ x, d x ^ 2) * (d p ^ 2 * d m)) • τ p) (by rw [h2, add_zero])

end ModularData
