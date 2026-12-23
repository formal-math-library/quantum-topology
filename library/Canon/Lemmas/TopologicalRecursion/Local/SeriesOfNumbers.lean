/-
The series with given correlators.
-/
import Canon.Lemmas.TopologicalRecursion.Local.Correlators
import Mathlib.Data.Finsupp.Multiset

/-!
# The series with given correlators

A series is determined by its correlators: the derivative at the times of a multiset is, at time
zero, the coefficient at its exponent times the factorials of the multiplicities.  So every family
of numbers is the family of correlators of one series.

## Main definitions

* `TopologicalRecursion.Local.seriesOfNumbers`: the series with given correlators.

## Main results

* `TopologicalRecursion.Local.correlator_seriesOfNumbers`.
* `TopologicalRecursion.Local.ext_coeffAt`: correlators determine a series.
* `TopologicalRecursion.Local.coeffAt_dTimes_dU`: the derivative in `u` raises the degree.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries Finsupp
open scoped Nat

/-- The exponent of genus `g`, degree `M` and times `m`. -/
def timesExponent (g M : ℕ) (m : Multiset ℕ) : Var →₀ ℕ :=
  single genusVar g + single flowVar M + (Multiset.toFinsupp m).mapDomain timeVar

/-- The factorials of the multiplicities. -/
def multiplicityFactor (m : Multiset ℕ) : ℂ :=
  (Multiset.toFinsupp m).prod fun _ c => ((c ! : ℕ) : ℂ)

theorem multiplicityFactor_ne_zero (m : Multiset ℕ) : multiplicityFactor m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

theorem multiplicityFactor_cons (k : ℕ) (m : Multiset ℕ) :
    multiplicityFactor (k ::ₘ m) =
      ((Multiset.count k m : ℂ) + 1) * multiplicityFactor m := by
  classical
  set d := Multiset.toFinsupp m with hd
  have hk : Multiset.toFinsupp (k ::ₘ m) = d + single k 1 := by
    ext i
    rcases eq_or_ne i k with rfl | h
    · simp [hd]
    · simp [hd, Multiset.count_cons_of_ne h, h]
  have he : Finsupp.erase k (d + single k 1) = Finsupp.erase k d := by
    ext i
    rcases eq_or_ne i k with rfl | h
    · simp
    · simp [h]
  rw [multiplicityFactor, multiplicityFactor, hk,
    ← Finsupp.mul_prod_erase' (d + single k 1) k _ (fun _ => by simp),
    ← Finsupp.mul_prod_erase' d k _ (fun _ => by simp), he, Finsupp.add_apply,
    Finsupp.single_eq_same, Nat.factorial_succ, hd, Multiset.toFinsupp_apply]
  push_cast
  ring

theorem timesExponent_cons (g M k : ℕ) (m : Multiset ℕ) :
    timesExponent g M (k ::ₘ m) = timesExponent g M m + single (timeVar k) 1 := by
  rw [timesExponent, timesExponent, ← Multiset.singleton_add, map_add, Finsupp.mapDomain_add,
    Multiset.toFinsupp_singleton, Finsupp.mapDomain_single, add_comm (single (timeVar k) 1),
    ← add_assoc]

theorem timesExponent_timeVar (g M : ℕ) (m : Multiset ℕ) (k : ℕ) :
    timesExponent g M m (timeVar k) = Multiset.count k m := by
  simp [timesExponent, Finsupp.mapDomain_apply Sum.inl_injective]

theorem timesExponent_genusVar (g M : ℕ) (m : Multiset ℕ) :
    timesExponent g M m genusVar = g := by
  simp [timesExponent, Finsupp.mapDomain_of_notMem_range]

theorem timesExponent_flowVar (g M : ℕ) (m : Multiset ℕ) :
    timesExponent g M m flowVar = M := by
  simp [timesExponent, Finsupp.mapDomain_of_notMem_range]

/-- The multiset of the times of an exponent. -/
def exponentTimes (n : Var →₀ ℕ) : Multiset ℕ :=
  Finsupp.toMultiset (n.comapDomain timeVar Sum.inl_injective.injOn)

theorem exponentTimes_timesExponent (g M : ℕ) (m : Multiset ℕ) :
    exponentTimes (timesExponent g M m) = m := by
  rw [exponentTimes, show (timesExponent g M m).comapDomain timeVar Sum.inl_injective.injOn =
    Multiset.toFinsupp m from Finsupp.ext fun k => by
      simp [Finsupp.comapDomain_apply, timesExponent_timeVar],
    Multiset.toFinsupp_toMultiset]

/-- Every exponent is that of a genus, a degree and times. -/
theorem timesExponent_exponentTimes (n : Var →₀ ℕ) :
    timesExponent (n genusVar) (n flowVar) (exponentTimes n) = n := by
  ext v
  rcases v with k | b
  · simp [timesExponent_timeVar, exponentTimes, Finsupp.count_toMultiset]
  · cases b
    · exact timesExponent_flowVar _ _ _
    · exact timesExponent_genusVar _ _ _

/-- The derivative at times, at time zero, is a coefficient. -/
theorem coeffAt_dTimes (g M : ℕ) (m : Multiset ℕ) (F : Series) :
    coeffAt g M (dTimes m F) = multiplicityFactor m * coeff (timesExponent g M m) F := by
  induction m using Multiset.induction generalizing F with
  | empty => simp [coeffAt, multiplicityFactor, timesExponent]
  | cons k m ih =>
    rw [← dTimes_dT, ih, coeff_pderiv, timesExponent_cons, multiplicityFactor_cons,
      timesExponent_timeVar]
    ring

/-- Correlators determine a series. -/
theorem ext_coeffAt {F G : Series}
    (h : ∀ g M m, coeffAt g M (dTimes m F) = coeffAt g M (dTimes m G)) : F = G := by
  ext n
  have h' := h (n genusVar) (n flowVar) (exponentTimes n)
  rw [coeffAt_dTimes, coeffAt_dTimes, timesExponent_exponentTimes] at h'
  exact mul_left_cancel₀ (multiplicityFactor_ne_zero _) h'

/-- The series whose correlator of genus `g`, degree `M` and times `m` is `Φ g M m`. -/
def seriesOfNumbers (Φ : ℕ → ℕ → Multiset ℕ → ℂ) : Series := fun n =>
  Φ (n genusVar) (n flowVar) (exponentTimes n) / multiplicityFactor (exponentTimes n)

/-- The correlators of the series of numbers are the numbers. -/
theorem correlator_seriesOfNumbers (Φ : ℕ → ℕ → Multiset ℕ → ℂ) (g M : ℕ) (m : Multiset ℕ) :
    correlator (seriesOfNumbers Φ) g M m = Φ g M m := by
  rw [correlator, coeffAt_dTimes, coeff_apply, seriesOfNumbers, exponentTimes_timesExponent,
    timesExponent_genusVar, timesExponent_flowVar,
    mul_div_cancel₀ _ (multiplicityFactor_ne_zero m)]

/-- The derivative in `u` raises the degree. -/
theorem coeffAt_dTimes_dU (g M : ℕ) (m : Multiset ℕ) (F : Series) :
    coeffAt g M (dTimes m (dU F)) = ((M : ℂ) + 1) * coeffAt g (M + 1) (dTimes m F) := by
  rw [coeffAt_dTimes, coeffAt_dTimes, coeff_pderiv, timesExponent_flowVar,
    show timesExponent g M m + single flowVar 1 = timesExponent g (M + 1) m by
      rw [timesExponent, timesExponent, Finsupp.single_add]
      abel]
  ring

end TopologicalRecursion.Local
