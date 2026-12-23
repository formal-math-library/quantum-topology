import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The cancellation in the proof of Vafa's theorem

Given fusion rules `N` with an eigenvector `d`, its dual `e` and elements `t` of a module
satisfying the additive form of Vafa's equation, the element `D² d m • t m` vanishes, where
`D = ∑ e i * d i`.
-/

open Finset

namespace Canon

variable {I R M : Type*} [Fintype I] [CommRing R] [AddCommGroup M] [Module R M]

/-- The cancellation in Vafa's theorem. -/
theorem sq_sum_mul_mul_smul_eq_zero (N : I → I → I → ℕ) (d e : I → R) (t : I → M)
    (hd : ∀ a b, ∑ r, (N a b r : R) * d r = d a * d b)
    (hdual : ∀ j p, ∑ i, e i * (N i j p : R) = e p * d j)
    (heq : ∀ a b c r, (∑ p, (N a b p : R) * N p c r) • (t a + t b + t c + t r) =
      ∑ p, ((N a b p : R) * N p c r + N a c p * N p b r + N b c p * N p a r) • t p)
    (m : I) : ((∑ i, e i * d i) ^ 2 * d m) • t m = 0 := by
  set D := ∑ i, e i * d i with hD
  set S := ∑ i, (e i * d i) • t i with hS
  -- sum over the last index
  have h1 : ∀ a b c, (d a * d b * d c) • (t a + t b + t c) +
      ∑ r, (∑ p, (N a b p : R) * N p c r * d r) • t r =
      ∑ p, ((N a b p : R) * (d p * d c) + N a c p * (d p * d b) + N b c p * (d p * d a)) • t p := by
    intro a b c
    have hsum : ∑ r, (∑ p, (N a b p : R) * N p c r * d r) = d a * d b * d c := by
      rw [Finset.sum_comm]
      calc ∑ p, ∑ r, (N a b p : R) * N p c r * d r = ∑ p, (N a b p : R) * (d p * d c) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← hd p c, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = d a * d b * d c := by
            rw [← hd a b, Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => by ring
    have h := congrArg (fun f : I → M => ∑ r, d r • f r) (funext fun r => heq a b c r)
    simp only [Finset.smul_sum, smul_smul] at h
    rw [← hsum, Finset.sum_smul, ← Finset.sum_add_distrib]
    calc ∑ r, ((∑ p, (N a b p : R) * N p c r * d r) • (t a + t b + t c) +
          (∑ p, (N a b p : R) * N p c r * d r) • t r)
        = ∑ r, (d r * ∑ p, (N a b p : R) * N p c r) • (t a + t b + t c + t r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← smul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by
          rw [h, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← hd p c, ← hd p b, ← hd p a]
          simp only [Finset.mul_sum]
          congr 1
          · congr 1 <;> exact Finset.sum_congr rfl fun r _ => by ring
          · exact Finset.sum_congr rfl fun r _ => by ring
  -- weighted sum over the first index
  have h2 : ∀ b c, (D * (d b * d c)) • (t b + t c) = ∑ p, (D * ((N b c p : R) * d p)) • t p := by
    intro b c
    have h := congrArg (fun f : I → M => ∑ a, e a • f a) (funext fun a => h1 a b c)
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, Finset.smul_sum] at h
    have e1 : ∑ a, (e a * (d a * d b * d c)) • t a = (d b * d c) • S := by
      rw [hS, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]; ring_nf
    have e2 : ∀ x, ∑ a, (e a * (d a * d b * d c)) • x = ((D * (d b * d c)) • x : M) := fun x => by
      rw [← Finset.sum_smul, hD, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    have e3 : ∑ a, ∑ r, (e a * ∑ p, (N a b p : R) * N p c r * d r) • t r = (d b * d c) • S := by
      rw [Finset.sum_comm, hS, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_smul, ← Finset.sum_smul]
      congr 1
      calc ∑ a, e a * ∑ p, (N a b p : R) * N p c r * d r
          = ∑ p, (∑ a, e a * (N a b p : R)) * (N p c r * d r) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => by ring
        _ = (∑ p, e p * (N p c r : R)) * (d b * d r) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => by rw [hdual]; ring
        _ = d b * d c * (e r * d r) := by rw [hdual]; ring
    have e4 : ∑ a, ∑ p, (e a * ((N a b p : R) * (d p * d c) + N a c p * (d p * d b) +
          N b c p * (d p * d a))) • t p =
        (d b * d c) • S + (d b * d c) • S + ∑ p, (D * ((N b c p : R) * d p)) • t p := by
      rw [Finset.sum_comm, hS, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_smul, ← Finset.sum_smul, ← add_smul, ← add_smul]
      congr 1
      have q1 : ∑ a, e a * (N a b p : R) * (d p * d c) = d b * d c * (e p * d p) := by
        rw [← Finset.sum_mul, hdual]; ring
      have q2 : ∑ a, e a * (N a c p : R) * (d p * d b) = d b * d c * (e p * d p) := by
        rw [← Finset.sum_mul, hdual]; ring
      have q3 : ∑ a, e a * d a * ((N b c p : R) * d p) = D * ((N b c p : R) * d p) := by
        rw [← Finset.sum_mul]
      rw [← q3]
      nth_rewrite 1 [← q1]
      nth_rewrite 1 [← q2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e1, e2, e2, e3, e4] at h
    have h' := congrArg (fun x => x - (d b * d c) • S - (d b * d c) • S) h
    rw [smul_add]
    convert h' using 1 <;> abel
  -- weighted sum over the second index
  have h := congrArg (fun f : I → M => ∑ b, e b • f b) (funext fun b => h2 b m)
  simp only [smul_add, smul_smul, Finset.sum_add_distrib, Finset.smul_sum] at h
  have f1 : ∑ b, (e b * (D * (d b * d m))) • t b = (D * d m) • S := by
    rw [hS, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [smul_smul]; ring_nf
  have f2 : ∑ b, (e b * (D * (d b * d m))) • t m = (D ^ 2 * d m) • t m := by
    rw [← Finset.sum_smul]
    congr 1
    rw [show D ^ 2 * d m = (∑ b, e b * d b) * (D * d m) by rw [← hD]; ring, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have f3 : ∑ b, ∑ p, (e b * (D * ((N b m p : R) * d p))) • t p = (D * d m) • S := by
    rw [Finset.sum_comm, hS, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul, ← Finset.sum_smul]
    congr 1
    rw [show D * d m * (e p * d p) = (∑ b, e b * (N b m p : R)) * (D * d p) by rw [hdual]; ring,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [f1, f2, f3] at h
  exact add_eq_left.1 h

end Canon
