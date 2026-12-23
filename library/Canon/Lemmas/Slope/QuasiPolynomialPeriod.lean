/-
The period of a quasi-polynomial and its polynomials on the residue classes.
-/
import Canon.Slope.QuasiPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Periodic

/-!
# The period of a quasi-polynomial

A quadratic quasi-polynomial is given by one polynomial on each residue class modulo `π` if and only
if its period divides `π`.  So the period is the least modulus with this property, and a
quasi-polynomial has period one exactly when it is a polynomial.

## Main results

* `QuadraticQuasiPolynomial.period_dvd_iff_exists_polynomial`.
-/

open Polynomial

namespace QuadraticQuasiPolynomial

/-- **The period**: a quasi-polynomial is given by one polynomial on each residue class modulo `π`
exactly when its period divides `π`. -/
theorem period_dvd_iff_exists_polynomial (P : QuadraticQuasiPolynomial) {π : ℕ} (hπ : 0 < π) :
    P.period ∣ π ↔ ∃ p : ℕ → ℚ[X], ∀ n : ℕ, P.eval n = (p (n % π)).eval (n : ℚ) := by
  obtain ⟨h0, ha, hb, hc⟩ : 0 < P.period ∧ Function.Periodic P.a P.period ∧
    Function.Periodic P.b P.period ∧ Function.Periodic P.c P.period := Nat.sInf_mem P.exists_period
  let q : ℕ → ℚ[X] := fun i => C (P.a i) * X ^ 2 + C (P.b i) * X + C (P.c i)
  have hq : ∀ i (x : ℚ), (q i).eval x = P.a i * x ^ 2 + P.b i * x + P.c i := fun i x => by simp [q]
  constructor
  · rintro ⟨m, rfl⟩
    have hmod : ∀ {f : ℕ → ℚ}, Function.Periodic f P.period → ∀ n, f (n % (P.period * m)) = f n :=
      fun {f} hf n => Function.Periodic.map_mod_nat (by simpa [mul_comm] using hf.nat_mul m) n
    refine ⟨q, fun n => ?_⟩
    rw [hq, hmod ha, hmod hb, hmod hc]
    rfl
  · rintro ⟨p, hp⟩
    have key : ∀ i, q i = p (i % π) := by
      refine fun i => eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ => ((i + k * π * P.period : ℕ) : ℚ)) (fun k k' h => ?_) fun k => ?_)
      · simpa [hπ.ne', h0.ne'] using h
      · have h1 := hp (i + k * π * P.period)
        rw [show (i + k * π * P.period) % π = i % π by
          rw [mul_right_comm, Nat.add_mul_mod_self_right]] at h1
        rw [Set.mem_ofPred_eq, ← h1, hq, eval]
        have h2 := ha.nat_mul (k * π) i
        have h3 := hb.nat_mul (k * π) i
        have h4 := hc.nat_mul (k * π) i
        rw [Nat.cast_id] at h2 h3 h4
        rw [h2, h3, h4]
    have hper : ∀ i, P.a (i + π) = P.a i ∧ P.b (i + π) = P.b i ∧ P.c (i + π) = P.c i := by
      intro i
      have h1 : q (i + π) = q i := by rw [key, key, Nat.add_mod_right]
      refine ⟨?_, ?_, ?_⟩
      · simpa [q, coeff_X, coeff_C] using congrArg (fun r => r.coeff 2) h1
      · simpa [q, coeff_X, coeff_C] using congrArg (fun r => r.coeff 1) h1
      · simpa [q, coeff_X, coeff_C] using congrArg (fun r => r.coeff 0) h1
    have hmod : ∀ {f : ℕ → ℚ}, Function.Periodic f P.period → (∀ i, f (i + π) = f i) →
        Function.Periodic f (π % P.period) := fun {f} hf h i => by
      have h1 := hf.nat_mul (π / P.period) (i + π % P.period)
      rw [Nat.cast_id, add_assoc, Nat.mod_add_div'] at h1
      rw [← h1, h]
    by_contra hdvd
    exact absurd (Nat.sInf_le (s := {π : ℕ | 0 < π ∧ Function.Periodic P.a π ∧
      Function.Periodic P.b π ∧ Function.Periodic P.c π}) ⟨Nat.pos_of_ne_zero fun h =>
        hdvd (Nat.dvd_of_mod_eq_zero h), hmod ha fun i => (hper i).1, hmod hb fun i => (hper i).2.1,
        hmod hc fun i => (hper i).2.2⟩) (not_le.2 (Nat.mod_lt _ h0))

end QuadraticQuasiPolynomial
