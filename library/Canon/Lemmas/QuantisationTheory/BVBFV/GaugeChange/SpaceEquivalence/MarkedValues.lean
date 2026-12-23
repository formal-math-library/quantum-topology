/-
The values at natural times of a transport as polynomials with the marked collapses as coefficients.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedPathSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Graded

/-!
# The values of the transport of a polynomial path

An operator on families in the time whose values at the natural times are the lifted collapses
with a mark has, in each order, the coefficients of the marked collapses along the path as
coefficients of these values in the time, finitely many at each list and order.

## Main results

* `QuantisationTheory.BVBFV.collapseField_markedKernel_with_eta_eq_lift`
* `QuantisationTheory.BVBFV.exists_timeValue_eq_sum_markedPathSeries`: **the values.**
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N) {lam : P.PairForm q} {oN : Manifold.Orientation (𝓡 n) P.N}

/-- The collapse with a mark of another propagator is the extension of that without residual
fields. -/
theorem collapseField_markedKernel_with_eta_eq_lift (η : P.PairForm n) (K : ℕ)
    (f : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    collapseField (markedKernel V { G with eta := η } lam oN K) f l =
      collapseField (liftKernel G (markedKernel V (G.boundaryData η) lam oN K)) f l := by
  refine splitSum_congr fun U T _ => ?_
  by_cases h : ∃ x ∈ U, CompositeIndex.block? x.1 = none
  · refine (congrArg (fun c => listKernelValue c fun m => f (m ++ T))
      (markedKernel_eq_nil_of_mem V { G with eta := η } lam oN K h)).trans ?_
    exact (congrArg (fun c => listKernelValue c fun m => f (m ++ T))
      (liftKernel_eq_nil_of_mem (G := G) (markedKernel V (G.boundaryData η) lam oN K) h)).symm
  push Not at h
  obtain ⟨U', rfl⟩ := exists_map_boundaryInclusion G U h
  refine (listKernelValue_markedKernel_with_eta_inclusion G V lam oN K η U' _).trans ?_
  exact (listKernelValue_liftKernel (markedKernel V (G.boundaryData η) lam oN K) U'
    fun m => f (m ++ T)).symm

variable (τ : ℕ → ℕ → List ((G.boundaryData G.eta).variables ι).Point →
    List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
  {η : ℝ → P.PairForm n} {mτ : ℕ → List ((G.boundaryData G.eta).variables ι).Point → ℕ}
  (hτ : ∀ (K : ℕ) (S : List ((G.boundaryData G.eta).variables ι).Point),
    (∀ i, mτ K S ≤ i → τ K i S = []) ∧
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ t : ℝ,
        listKernelValue (markedKernel V (G.boundaryData (η t)) lam oN K S) g =
          ∑ i ∈ Finset.range (mτ K S), t ^ i • listKernelValue (τ K i S) g)
  (hn : n ≠ 0)

include hτ hn in
/-- **The values at natural times are polynomials in the time** with the marked collapses of the
powers as coefficients, of bounded degree at each list and order. -/
theorem exists_timeValue_eq_sum_markedPathSeries
    {Z : (List (G.variables ι).Point → PowerSeries (Polynomial (LaurentPolynomial ℂ))) →ₗ[
      PowerSeries (Polynomial (LaurentPolynomial ℂ))]
      (List (G.variables ι).Point → PowerSeries (Polynomial (LaurentPolynomial ℂ)))}
    (hZ : ∀ (r : ℕ) (x : List (G.variables ι).Point → StateRing), IsSymmetricFunctional x →
      ∀ (l : List (G.variables ι).Point) (j : ℕ),
        PowerSeries.coeff j (timeValue Z (r : LaurentPolynomial ℂ) x l) = PowerSeries.coeff j
          (collapseField (liftKernel G (markedKernel V (G.boundaryData (η r)) lam oN j)) x l))
    (l : List (G.variables ι).Point) (j : ℕ) :
    ∃ B : ℕ, (∀ i, B ≤ i → ∀ f, IsSymmetricFunctional f →
        PowerSeries.coeff j (markedPathSeries G τ i f l) = 0) ∧
      ∀ (r : ℕ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
        PowerSeries.coeff j (timeValue Z (r : LaurentPolynomial ℂ) f l) =
          ∑ i ∈ Finset.range B, (r : LaurentPolynomial ℂ) ^ i *
            PowerSeries.coeff j (markedPathSeries G τ i f l) := by
  set B := ((splits StateRing l).map fun s => mτ j (s.1.filterMap (boundaryPart? G G.eta))).sum
  have hzero : ∀ i, B ≤ i → ∀ f, PowerSeries.coeff j (markedPathSeries G τ i f l) = 0 := by
    intro i hi f
    rw [markedPathSeries, PowerSeries.coeff_mk, collapseField, splitSum, map_list_sum]
    refine List.sum_eq_zero fun y hy => ?_
    rw [List.map_map] at hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    have hle : mτ j (s.1.filterMap (boundaryPart? G G.eta)) ≤ i :=
      (List.le_sum_of_mem (List.mem_map.2 ⟨s, hs, rfl⟩)).trans hi
    have hnil : liftKernel G (τ j i) s.1 = [] := by
      rw [liftKernel]
      split_ifs
      · rw [(hτ j _).1 i hle, List.map_nil]
      · rfl
    simp [hnil, listKernelValue]
  refine ⟨B, fun i hi f _ => hzero i hi f, fun r f hf => ?_⟩
  refine LaurentPolynomial.ext fun e => ?_
  obtain ⟨B', hB', hsum⟩ := exists_coeff_markedSeries_eq_sum G τ V hτ hn (lam := lam) (oN := oN)
    hf.1 l j e
  rw [hZ r f hf l j, ← collapseField_markedKernel_with_eta_eq_lift,
    ← agreeUpTo_markedSeries (V := V) (G := { G with eta := η r }) (lam := lam) (oN := oN) hn j f l
      j le_rfl, hsum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_subset (Finset.range_mono (le_max_left B' B)) fun i _ hi => by
      rw [hB' i (by simpa using hi), mul_zero],
    Finset.sum_subset (Finset.range_mono (le_max_right B' B)) fun i _ hi => by
      rw [hzero i (by simpa using hi) f, mul_zero]
      rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_pow, ← nsmul_eq_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    nsmul_eq_mul, Nat.cast_pow, Complex.ofReal_natCast]

end QuantisationTheory.BVBFV
