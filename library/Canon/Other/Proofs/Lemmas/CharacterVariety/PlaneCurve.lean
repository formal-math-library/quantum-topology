import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Zeros of complex polynomials in two variables

An irreducible polynomial divides every polynomial that vanishes on its zeros, and, away from the
axes, on its zeros with non-zero coordinates.
-/

noncomputable section

open Polynomial

namespace Canon.PlaneCurve

theorem aeval_equivMvPolynomial (v : Fin 2 → ℂ) (p : ℂ[X][X]) :
    MvPolynomial.aeval v (Bivariate.equivMvPolynomial ℂ p) = p.evalEval (v 0) (v 1) := by
  have h : (MvPolynomial.aeval v).toRingHom.comp
      (Bivariate.equivMvPolynomial ℂ).toRingEquiv.toRingHom = evalEvalRingHom (v 0) (v 1) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
    · simp [Bivariate.equivMvPolynomial_C_C]
    · simp [Bivariate.equivMvPolynomial_C_X]
    · simp [Bivariate.equivMvPolynomial_X]
  exact RingHom.congr_fun h p

/-- An irreducible polynomial divides a polynomial that vanishes wherever it does. -/
theorem dvd_of_zeros_subset {p q : ℂ[X][X]} (hp : Irreducible p)
    (h : ∀ x y, p.evalEval x y = 0 → q.evalEval x y = 0) : p ∣ q := by
  have : Bivariate.equivMvPolynomial ℂ p ∣ Bivariate.equivMvPolynomial ℂ q := by
    have hpr : Prime (Bivariate.equivMvPolynomial ℂ p) :=
      (hp.map (Bivariate.equivMvPolynomial ℂ)).prime
    have : (Ideal.span {Bivariate.equivMvPolynomial ℂ p}).IsPrime :=
      (Ideal.span_singleton_prime hpr.ne_zero).2 hpr
    rw [← Ideal.mem_span_singleton,
      ← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus
        (K := ℂ) (Ideal.span {Bivariate.equivMvPolynomial ℂ p})]
    intro v hv
    rw [aeval_equivMvPolynomial]
    apply h
    rw [← aeval_equivMvPolynomial]
    exact hv _ (Ideal.mem_span_singleton_self _)
  simpa using map_dvd (Bivariate.equivMvPolynomial ℂ).symm this

/-- Two polynomials without a common zero generate the unit ideal. -/
theorem span_pair_eq_top {p q : ℂ[X][X]}
    (h : ∀ x y, p.evalEval x y = 0 → q.evalEval x y ≠ 0) : Ideal.span {p, q} = ⊤ := by
  set e := Bivariate.equivMvPolynomial ℂ
  have hempty : MvPolynomial.zeroLocus ℂ (Ideal.span {e p, e q}) = ∅ := by
    rw [MvPolynomial.zeroLocus_span, Set.eq_empty_iff_forall_notMem]
    intro v hv
    exact h (v 0) (v 1) (by rw [← aeval_equivMvPolynomial]; exact hv _ (Set.mem_insert _ _))
      (by rw [← aeval_equivMvPolynomial]; exact hv _ (Set.mem_insert_of_mem _ rfl))
  have htop : Ideal.span {e p, e q} = ⊤ := by
    rw [← Ideal.radical_eq_top, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      hempty, MvPolynomial.vanishingIdeal_empty]
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 htop)
  refine (Ideal.eq_top_iff_one _).2 (Ideal.mem_span_pair.2 ⟨e.symm a, e.symm b, ?_⟩)
  simpa using congrArg e.symm hab

/-- An irreducible polynomial other than a variable divides a polynomial that vanishes on its
zeros with non-zero coordinates. -/
theorem dvd_of_torus_zeros_subset {p q : ℂ[X][X]} (hp : Irreducible p) (hnm : ¬p ∣ X * C X)
    (h : ∀ x y, x ≠ 0 → y ≠ 0 → p.evalEval x y = 0 → q.evalEval x y = 0) : p ∣ q := by
  have hdvd : p ∣ q * (X * C X) := dvd_of_zeros_subset hp fun x y hxy => by
    rcases eq_or_ne x 0 with hx | hx
    · simp [hx, evalEval_C]
    rcases eq_or_ne y 0 with hy | hy
    · simp [hy, evalEval_C]
    simp [h x y hx hy hxy]
  exact (hp.prime.dvd_or_dvd hdvd).resolve_right hnm

/-- A squarefree element divides an element that all of its irreducible factors divide. -/
theorem dvd_of_irreducible_dvd {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    {a b : R} (ha : Squarefree a) (ha0 : a ≠ 0)
    (h : ∀ p, Irreducible p → p ∣ a → p ∣ b) : a ∣ b := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl ha0
  | h₂ a hu => exact hu.dvd
  | h₃ a p hne hp ih =>
    have hpa : ¬p ∣ a := fun hd => hp.not_isUnit (ha p (mul_dvd_mul_left p hd))
    have hrel : IsRelPrime p a := hp.irreducible.isRelPrime_iff_not_dvd.2 hpa
    exact hrel.mul_dvd (h p hp.irreducible (dvd_mul_right p a))
      (ih ha.of_mul_right hne fun r hr hra => h r hr (hra.mul_left p))

end Canon.PlaneCurve
