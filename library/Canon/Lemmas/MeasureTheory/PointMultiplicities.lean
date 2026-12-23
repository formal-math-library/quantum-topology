/-
Finitely many points with multiplicities as a tuple of points with repetitions.
-/
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Points with multiplicities

Finitely many points with natural multiplicities are a tuple of points with repetitions, whose
length is the sum of the multiplicities; sums over the tuple are weighted sums over the points.
This turns the point masses of a limit of energy measures into the points of Uhlenbeck's theorem.

## Main results

* `Finset.exists_tuple_of_multiplicity`: the tuple.
* `Finset.exists_tuple_dirac`: the same for sums of Dirac measures.
-/

open MeasureTheory
open scoped ENNReal

namespace Finset

/-- A finite set with multiplicities gives a tuple whose length is the sum of the multiplicities
and along which every sum is the weighted sum over the set. -/
theorem exists_tuple_of_multiplicity {X : Type*} (S : Finset X) (m : X → ℕ) :
    ∃ x : Fin (∑ s ∈ S, m s) → X, (∀ i, x i ∈ S ∧ 0 < m (x i)) ∧
      ∀ {N : Type} [AddCommMonoid N] (F : X → N), ∑ i, F (x i) = ∑ s ∈ S, m s • F s := by
  have e : Fin (∑ s ∈ S, m s) ≃ Σ s : S, Fin (m s) :=
    (Fintype.equivFinOfCardEq (by simp [S.sum_attach m])).symm
  refine ⟨fun i => (e i).1, fun i => ⟨(e i).1.2, Nat.zero_lt_of_lt (e i).2.isLt⟩,
    fun {N} _ F => ?_⟩
  rw [e.sum_comp (fun p => F p.1.1), Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.sum_coe_sort S fun s => m s • F s

/-- A sum of point masses which are natural multiples of `c` is `c` times the sum of the Dirac
measures of a tuple of points, one for each unit of multiplicity. -/
theorem exists_tuple_dirac {X : Type*} [MeasurableSpace X] (S : Finset X) (m : X → ℕ) (c : ℝ≥0∞) :
    ∃ x : Fin (∑ s ∈ S, m s) → X, (∀ i, x i ∈ S ∧ 0 < m (x i)) ∧
      ∑ s ∈ S, ((m s : ℝ≥0∞) * c) • Measure.dirac s = c • ∑ i, Measure.dirac (x i) := by
  obtain ⟨x, hx, hsum⟩ := S.exists_tuple_of_multiplicity m
  refine ⟨x, hx, Measure.ext fun A hA => ?_⟩
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
    hsum fun s => Measure.dirac s A, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

end Finset
