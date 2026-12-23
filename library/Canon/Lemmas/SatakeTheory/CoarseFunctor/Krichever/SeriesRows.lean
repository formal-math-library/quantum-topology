import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TupleRows
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Multiplication by a power series as a matrix

On the coefficients of power series, multiplication by a fixed series is a row-finite matrix, and
inverse series have inverse matrices.

## Main definitions

* `SatakeTheory.CoarseFunctor.seriesRow`: the matrix of multiplication by a power series.

## Main results

* `SatakeTheory.CoarseFunctor.linearCombination_seriesRow_seriesRow`: matrices of inverse series.
-/

noncomputable section

open PowerSeries

namespace SatakeTheory.CoarseFunctor

variable {R I : Type*} [CommRing R]

/-- Multiplication by a power series, on the coefficients of families of power series. -/
def seriesRow (u : R⟦X⟧) (p : I × ℕ) : I × ℕ →₀ R :=
  ∑ i ∈ Finset.antidiagonal p.2, Finsupp.single (p.1, i.2) (coeff i.1 u)

theorem linearCombination_seriesRow {M : Type*} [AddCommGroup M] [Module R M] (u : R⟦X⟧)
    (f : I × ℕ → M) (p : I × ℕ) : Finsupp.linearCombination R f (seriesRow u p) =
      ∑ i ∈ Finset.antidiagonal p.2, coeff i.1 u • f (p.1, i.2) := by
  simp [seriesRow]

theorem rowMap_seriesRow (u : R⟦X⟧) (f : I × ℕ → R) (p : I × ℕ) :
    rowMap R (seriesRow u) f p = coeff p.2 (u * mk fun i => f (p.1, i)) := by
  refine (linearCombination_seriesRow u f p).trans ?_
  simp [coeff_mul]

/-- **Inverse series have inverse matrices.** -/
theorem linearCombination_seriesRow_seriesRow {u u' : R⟦X⟧} (h : u' * u = 1) (q : I × ℕ) :
    Finsupp.linearCombination R (seriesRow u) (seriesRow u' q) = Finsupp.single q 1 := by
  classical
  have key (f : I × ℕ → R) : Finsupp.linearCombination R f
      (Finsupp.linearCombination R (seriesRow u) (seriesRow u' q)) = f q := by
    refine ((Finsupp.linearCombination R f).map_finsupp_linearCombination _).trans ?_
    have h' : (mk fun i => rowMap R (seriesRow u) f (q.1, i)) = u * mk fun i => f (q.1, i) :=
      PowerSeries.ext fun n => by rw [coeff_mk, rowMap_seriesRow]
    refine (rowMap_seriesRow u' (rowMap R (seriesRow u) f) q).trans ?_
    rw [h', ← mul_assoc, h, one_mul, coeff_mk]
  refine Finsupp.ext fun q' => ?_
  have h' (z : I × ℕ →₀ R) : Finsupp.linearCombination R (Pi.single q' 1) z = z q' := by
    simp +contextual [Finsupp.linearCombination_apply, Finsupp.sum, Pi.single_apply, eq_comm]
  rw [← h', key, Finsupp.single_apply, Pi.single_apply]

end SatakeTheory.CoarseFunctor
