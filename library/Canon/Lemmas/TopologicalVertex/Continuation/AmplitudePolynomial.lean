/-
The orders of the framed amplitude as polynomials in the framings.
-/
import Canon.Lemmas.TopologicalVertex.Continuation.Amplitude
import Canon.Lemmas.TopologicalVertex.Continuation.SeriesPair
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The amplitude as a polynomial in the framings

The framings enter the amplitude of three multisets of parts through `q^(f κ / 2)` alone and the
characters and vertices are rational.  So each order in the coupling is one polynomial with
rational coefficients in the three framings, whatever the field, and an identity for generic
framings specialises.

## Main definitions

* `TopologicalVertex.Continuation.amplitudeSeries`: the amplitude with variables as framings.
* `TopologicalVertex.Continuation.amplitudePolynomial`: one order of it.

## Main results

* `TopologicalVertex.Continuation.coeff_amplitude_eq_aeval`: the orders of the amplitude.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction Homfly.TorusKnot

namespace TopologicalVertex.Continuation

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The half power is natural in the ring. -/
theorem laurentMap_halfPow {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) (a : R) : laurentMap φ (halfPow a) = halfPow (φ a) := by
  rw [halfPow, halfPow, expPow, expPow, laurentMap_ofPowerSeries]
  refine congrArg _ (PowerSeries.ext fun n => ?_)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, PowerSeries.coeff_exp, map_mul, map_pow, Algebra.smul_def,
    Algebra.smul_def, map_mul]
  have hq : ∀ x : ℚ, φ (algebraMap ℚ R x) = algebraMap ℚ S x := fun x =>
    RingHom.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S)) x
  simp only [hq]

/-- The expansion in the coupling is natural in the field. -/
theorem laurentMap_couplingExpansion (x : RatFunc ℚ) :
    laurentMap (algebraMap ℚ K) (couplingExpansion (K := ℚ) x) = couplingExpansion (K := K) x := by
  refine RingHom.congr_fun (f := (laurentMap (algebraMap ℚ K)).comp (couplingExpansion (K := ℚ)))
    (IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ)) (Polynomial.ringHom_ext
      (fun a => RingHom.congr_fun (RingHom.ext_rat
        ((((laurentMap (algebraMap ℚ K)).comp (couplingExpansion (K := ℚ))).comp
          (algebraMap (Polynomial ℚ) (RatFunc ℚ))).comp Polynomial.C)
        (((couplingExpansion (K := K)).comp
          (algebraMap (Polynomial ℚ) (RatFunc ℚ))).comp Polynomial.C)) a) ?_)) x
  simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
  rw [← zpow_one RatFunc.X, couplingExpansion_X_zpow, couplingExpansion_X_zpow, laurentMap_halfPow]
  simp

/-- A product of power sums is a monomial. -/
theorem powerProduct_eq_monomial (L : Type*) [CommRing L] (M : Multiset ℕ) :
    (powerProduct M : MvPolynomial ℕ L) =
      monomial (M.map fun m => Finsupp.single (m - 1) 1).sum 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [powerProduct]
  | cons m M ih =>
    rw [powerProduct_cons, ih, Multiset.map_cons, Multiset.sum_cons, X, monomial_mul, one_mul]

/-- The coordinates of a product of power sums do not depend on the ring. -/
theorem repr_powerProduct (M : Multiset ℕ) :
    schurPowerBasis.repr (powerProduct M : MvPolynomial ℕ (LaurentSeries K)) =
      (schurPowerBasis.repr (powerProduct M : MvPolynomial ℕ ℚ)).mapRange
        (algebraMap ℚ (LaurentSeries K)) (map_zero _) := by
  ext V : 1
  rw [powerProduct_eq_monomial, powerProduct_eq_monomial, Finsupp.mapRange_apply,
    repr_monomial_one, repr_monomial_one, Algebra.algebraMap_self, RingHom.id_apply]

/-- The amplitude with variables as framings. -/
def amplitudeSeries (A B C : Multiset ℕ) : LaurentSeries (MvPolynomial (Fin 3) ℚ) :=
  (schurPowerBasis.repr (powerProduct A : MvPolynomial ℕ ℚ)).sum fun lam a =>
    (schurPowerBasis.repr (powerProduct B : MvPolynomial ℕ ℚ)).sum fun μ b =>
      (schurPowerBasis.repr (powerProduct C : MvPolynomial ℕ ℚ)).sum fun ν c =>
        algebraMap ℚ _ (a * b * c) *
          (halfPow ((lam.kappa : MvPolynomial (Fin 3) ℚ) * X 0) *
            halfPow ((μ.kappa : MvPolynomial (Fin 3) ℚ) * X 1) *
            halfPow ((ν.kappa : MvPolynomial (Fin 3) ℚ) * X 2) *
            laurentMap MvPolynomial.C (couplingExpansion (K := ℚ) (vertex lam μ ν)))

/-- One order of the amplitude as a polynomial in the framings. -/
def amplitudePolynomial (A B C : Multiset ℕ) (n : ℤ) : MvPolynomial (Fin 3) ℚ :=
  (amplitudeSeries A B C).coeff n

/-- The amplitude is the value of the series at the framings. -/
theorem amplitude_eq_laurentMap (f : Fin 3 → K) (A B C : Multiset ℕ) :
    amplitude f A B C = laurentMap (aeval f).toRingHom (amplitudeSeries A B C) := by
  have hq : ∀ x : ℚ, laurentMap (aeval f).toRingHom
      (algebraMap ℚ (LaurentSeries (MvPolynomial (Fin 3) ℚ)) x) =
        algebraMap ℚ (LaurentSeries K) x := fun x =>
    RingHom.congr_fun (RingHom.ext_rat ((laurentMap (aeval f).toRingHom).comp
      (algebraMap ℚ (LaurentSeries (MvPolynomial (Fin 3) ℚ)))) (algebraMap ℚ _)) x
  have hC : (aeval f).toRingHom.comp MvPolynomial.C = algebraMap ℚ K := RingHom.ext_rat _ _
  rw [amplitude_eq_sum, repr_powerProduct, repr_powerProduct, repr_powerProduct, amplitudeSeries]
  simp only [map_finsuppSum]
  rw [Finsupp.sum_mapRange_index (fun _ => by simp [Finsupp.sum])]
  refine Finsupp.sum_congr fun lam _ => ?_
  rw [Finsupp.sum_mapRange_index (fun _ => by simp [Finsupp.sum])]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
  refine Finsupp.sum_congr fun ν _ => ?_
  simp only [map_mul, hq, laurentMap_halfPow, map_intCast]
  rw [show laurentMap (aeval f).toRingHom
      (laurentMap MvPolynomial.C (couplingExpansion (K := ℚ) (vertex lam μ ν))) =
        laurentMap ((aeval f).toRingHom.comp MvPolynomial.C) (couplingExpansion (vertex lam μ ν))
      from HahnSeries.ext rfl, hC, laurentMap_couplingExpansion]
  simp

/-- **The orders of the amplitude are values of rational polynomials.** -/
theorem coeff_amplitude_eq_aeval (f : Fin 3 → K) (A B C : Multiset ℕ) (n : ℤ) :
    (amplitude f A B C).coeff n = aeval f (amplitudePolynomial A B C n) := by
  rw [amplitude_eq_laurentMap]
  rfl

end TopologicalVertex.Continuation
