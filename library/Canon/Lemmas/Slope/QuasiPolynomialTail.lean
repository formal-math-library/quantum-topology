/-
The linear coefficients of a sequence that is eventually a quadratic quasi-polynomial.
-/
import Canon.Slope.QuasiPolynomial
import Mathlib

/-!
# The linear coefficients of a quasi-polynomial tail

A sequence that for large indices is a quadratic quasi-polynomial determines its linear
coefficients, and the cluster points of their doubles are the doubles themselves.

## Main results

* `QuadraticQuasiPolynomial.linearCoeff_eq_of_eventually_eval_eq`
* `QuadraticQuasiPolynomial.setOf_linearClusterPt_eq_range`
* `QuadraticQuasiPolynomial.setOf_linearClusterPt_eq_singleton`
-/

open Filter Topology

namespace QuadraticQuasiPolynomial

/-- Quasi-polynomials with the same values for large indices have the same linear coefficients. -/
theorem linearCoeff_eq_of_eventually_eval_eq {P Q : QuadraticQuasiPolynomial}
    (h : ∀ᶠ n in atTop, P.eval n = Q.eval n) (n : ℕ) : P.b n = Q.b n := by
  obtain ⟨s, hs, hPa, hPb, hPc⟩ := P.exists_period
  obtain ⟨t, ht, hQa, hQb, hQc⟩ := Q.exists_period
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have key : ∀ k : ℕ, N ≤ k → (P.a n - Q.a n) * ((n + k * t * s : ℕ) : ℚ) ^ 2 +
      (P.b n - Q.b n) * (n + k * t * s : ℕ) + (P.c n - Q.c n) = 0 := by
    intro k hk
    have hle : N ≤ n + k * t * s := by
      have : k * 1 * 1 ≤ k * t * s := Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hs
      omega
    have := hN _ hle
    simp only [eval] at this
    have ea : P.a (n + k * t * s) = P.a n := by simpa using hPa.nat_mul (k * t) n
    have eb : P.b (n + k * t * s) = P.b n := by simpa using hPb.nat_mul (k * t) n
    have ec : P.c (n + k * t * s) = P.c n := by simpa using hPc.nat_mul (k * t) n
    have fa : Q.a (n + k * t * s) = Q.a n := by
      simpa [show n + k * s * t = n + k * t * s by ring] using hQa.nat_mul (k * s) n
    have fb : Q.b (n + k * t * s) = Q.b n := by
      simpa [show n + k * s * t = n + k * t * s by ring] using hQb.nat_mul (k * s) n
    have fc : Q.c (n + k * t * s) = Q.c n := by
      simpa [show n + k * s * t = n + k * t * s by ring] using hQc.nat_mul (k * s) n
    rw [ea, eb, ec, fa, fb, fc] at this
    linear_combination this
  have h0 := key N le_rfl
  have h1 := key (N + 1) (by omega)
  have h2 := key (N + 2) (by omega)
  push_cast at h0 h1 h2
  have hts : (t : ℚ) * s ≠ 0 := by positivity
  have ha : P.a n - Q.a n = 0 := by
    have : (P.a n - Q.a n) * (2 * ((t : ℚ) * s) ^ 2) = 0 := by
      linear_combination h0 - 2 * h1 + h2
    simpa [hts] using this
  rw [ha, zero_mul, zero_add] at h0 h1
  have hb : (P.b n - Q.b n) * ((t : ℚ) * s) = 0 := by linear_combination h1 - h0
  exact sub_eq_zero.1 ((mul_eq_zero.1 hb).resolve_right hts)

/-- If `δ` is eventually given by `P`, the cluster points of the doubled linear coefficients of
the quasi-polynomials that give `δ` eventually are the numbers `2 b(n)` of `P`. -/
theorem setOf_linearClusterPt_eq_range {δ : ℕ → ℚ} {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, δ n = P.eval n) :
    {x : ℝ | ∃ Q : QuadraticQuasiPolynomial, (∀ᶠ n : ℕ in atTop, δ n = Q.eval n) ∧
        MapClusterPt x atTop fun n : ℕ => ((2 * Q.b n : ℚ) : ℝ)} =
      Set.range fun n : ℕ => ((2 * P.b n : ℚ) : ℝ) := by
  obtain ⟨π, hπ, -, hb, -⟩ := id P.exists_period
  have hper : ∀ n k : ℕ, P.b (n + k * π) = P.b n := fun n k => by simpa using hb.nat_mul k n
  ext x
  constructor
  · rintro ⟨Q, hQ, hx⟩
    have e : ∀ n, Q.b n = P.b n :=
      linearCoeff_eq_of_eventually_eval_eq ((hQ.and hP).mono fun m hm => hm.1.symm.trans hm.2)
    have hfin : (Set.range fun n : ℕ => ((2 * P.b n : ℚ) : ℝ)).Finite := by
      refine ((Finset.range π).finite_toSet.image fun m : ℕ => ((2 * P.b m : ℚ) : ℝ)).subset ?_
      rintro _ ⟨m, rfl⟩
      exact ⟨m % π, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hπ)), by
        simp only [hb.map_mod_nat]⟩
    by_contra hne
    obtain ⟨m, hm⟩ := ((mapClusterPt_iff_frequently.1 hx) _
      (hfin.isClosed.isOpen_compl.mem_nhds hne)).exists
    exact hm ⟨m, by simp only [e m]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨P, hP, mapClusterPt_iff_frequently.2 fun s hs => frequently_atTop.2 fun N => ?_⟩
    refine ⟨n + N * π, by nlinarith, ?_⟩
    rw [hper]
    exact mem_of_mem_nhds hs

/-- If `δ` is eventually the polynomial `A n² + B n + C`, the only such number is `2 B`. -/
theorem setOf_linearClusterPt_eq_singleton {δ : ℕ → ℚ} {A B C : ℚ}
    (hP : ∀ᶠ n : ℕ in atTop, δ n = A * (n : ℚ) ^ 2 + B * n + C) :
    {x : ℝ | ∃ Q : QuadraticQuasiPolynomial, (∀ᶠ n : ℕ in atTop, δ n = Q.eval n) ∧
        MapClusterPt x atTop fun n : ℕ => ((2 * Q.b n : ℚ) : ℝ)} = {((2 * B : ℚ) : ℝ)} := by
  rw [setOf_linearClusterPt_eq_range
    (P := ⟨fun _ => A, fun _ => B, fun _ => C, 1, one_pos, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩) hP]
  exact Set.range_const (ι := ℕ) (c := ((2 * B : ℚ) : ℝ))

end QuadraticQuasiPolynomial
