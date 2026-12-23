/-
Linear functionals that extend the limits along a filter, on series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Coefficientwise
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Order

/-!
# Limit functionals on series

Limits of functions along a filter extend to a linear functional on all functions.  Applied to each
coefficient it gives values to families of series that need not converge.  Finite linear expressions
in functionals commute with it.  So equations between families of functionals pass to these values,
with the limits on the side where there are limits, and with one value for each family of constants
in all the equations.

## Main definitions

* `QuantisationTheory.BVBFV.IsLimitFunctional`: extensions of the limits along a filter.
* `QuantisationTheory.BVBFV.IsFunctionalValue`: the value on a family of series.

## Main results

* `QuantisationTheory.BVBFV.exists_isLimitFunctional`
* `QuantisationTheory.BVBFV.exists_isFunctionalValue`

This file contains lemmas and auxiliary definitions only.
-/

open Filter
open scoped Topology
open BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {α : Type*} {f : Filter α} {Λ : (α → ℂ) →ₗ[ℂ] ℂ}

/-- A linear functional on functions that is the limit along a filter where there is one. -/
def IsLimitFunctional (f : Filter α) (Λ : (α → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ u a, Tendsto u f (𝓝 a) → Λ u = a

/-- **Limits extend to a linear functional on all functions.** -/
theorem exists_isLimitFunctional (f : Filter α) [f.NeBot] :
    ∃ Λ : (α → ℂ) →ₗ[ℂ] ℂ, IsLimitFunctional f Λ := by
  let S : Submodule ℂ (α → ℂ) :=
    { carrier := {u | ∃ a, Tendsto u f (𝓝 a)}
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, ha.add hb⟩
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      smul_mem' := fun c _ ⟨a, ha⟩ => ⟨c • a, ha.const_smul c⟩ }
  let lim : S →ₗ[ℂ] ℂ :=
    { toFun := fun u => u.2.choose
      map_add' := fun u v => tendsto_nhds_unique (u + v).2.choose_spec
        (u.2.choose_spec.add v.2.choose_spec)
      map_smul' := fun c u => tendsto_nhds_unique (c • u).2.choose_spec
        (u.2.choose_spec.const_smul c) }
  obtain ⟨Λ, hΛ⟩ := lim.exists_extend
  exact ⟨Λ, fun u a ha => (LinearMap.congr_fun hΛ ⟨u, a, ha⟩).trans
    (tendsto_nhds_unique (Exists.choose_spec (⟨a, ha⟩ : ∃ a, Tendsto u f (𝓝 a))) ha)⟩

/-- **Restriction to a set of the filter.** -/
theorem IsLimitFunctional.exists_restrict (h : IsLimitFunctional f Λ) {s : Set α} (hs : s ∈ f) :
    ∃ Λ' : (s → ℂ) →ₗ[ℂ] ℂ, IsLimitFunctional (comap ((↑) : s → α) f) Λ' ∧
      ∀ u : α → ℂ, Λ' (fun a => u a) = Λ u := by
  have hf : map ((↑) : s → α) (comap (↑) f) = f := map_comap_of_mem (by simpa using hs)
  have hext : ∀ u : s → ℂ, (Function.extend ((↑) : s → α) u 0) ∘ (↑) = u := fun u =>
    funext fun a => Subtype.val_injective.extend_apply u 0 a
  refine ⟨Λ ∘ₗ Function.ExtendByZero.linearMap ℂ ((↑) : s → α), fun u a ha => h _ _ ?_, fun u => ?_⟩
  · rw [← hf]
    exact tendsto_map'_iff.2 ((hext u).symm ▸ ha)
  · rw [← sub_eq_zero, LinearMap.comp_apply, ← map_sub]
    refine h _ _ (tendsto_const_nhds.congr' ?_)
    filter_upwards [hs] with a ha
    exact (sub_eq_zero.2 (Subtype.val_injective.extend_apply (fun a : s => u a) 0 ⟨a, ha⟩)).symm

/-- **The value of a functional on a family of series**, coefficient by coefficient. -/
def IsFunctionalValue (Λ : (α → ℂ) →ₗ[ℂ] ℂ) (d : α → StateRing) (z : StateRing) : Prop :=
  ∀ K e, seriesCoefficient K e z = Λ fun a => seriesCoefficient K e (d a)

/-- **Functionals have values on families of functionals in a window**, and finite linear
expressions commute with them. -/
theorem exists_isFunctionalValue {P Ω : Type*} (w : List P → ℕ → Finset ℤ)
    {L : Ω → (List P → StateRing) → StateRing} (hL : ∀ o, IsFiniteLinear (L o))
    (Λ : (α → ℂ) →ₗ[ℂ] ℂ) {F : α → List P → StateRing} (hF : ∀ a, HasWindow w (F a)) :
    ∃ G : List P → StateRing, HasWindow w G ∧
      ∀ o, IsFunctionalValue Λ (fun a => L o (F a)) (L o G) := by
  obtain ⟨T, hT, hTx⟩ := exists_windowMap w hL
  obtain ⟨r, hr⟩ := exists_rows hT
  let x : α → List P × ℕ × ℤ → ℂ := fun a p => seriesCoefficient p.2.1 p.2.2 (F a p.1)
  let y : List P × ℕ × ℤ → ℂ := fun p => Λ fun a => x a p
  refine ⟨ofWindow w y, fun l K e he => by rw [seriesCoefficient_ofWindow, if_neg he],
    fun o K e => ?_⟩
  have h₁ := fun x => (hTx x (o, K, e)).symm.trans (hr x (o, K, e))
  have h₂ : (fun a => seriesCoefficient K e (L o (F a))) =
      ∑ j ∈ (r (o, K, e)).support, r (o, K, e) j • fun a => x a j := funext fun a => by
    have := h₁ (x a)
    rw [ofWindow_seriesCoefficient (hF a)] at this
    rw [this, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    rfl
  rw [h₁ y, h₂, map_sum, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun j _ => (Λ.map_smul _ _).symm

/-- A coefficient of a product whose first factor has its powers of `ħ` in a window. -/
theorem seriesCoefficient_mul {w : ℕ → Finset ℤ} {a : StateRing}
    (ha : ∀ K e, e ∉ w K → seriesCoefficient K e a = 0) (b : StateRing) (K : ℕ) (e : ℤ) :
    seriesCoefficient K e (a * b) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, ∑ d ∈ w p.1,
      seriesCoefficient p.1 d a * seriesCoefficient p.2 (-d + e) b := by
  simp only [seriesCoefficient, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  refine Finset.sum_subset (fun d hd => by_contra fun h => Finsupp.mem_support_iff.1 hd
    (ha p.1 d h)) fun d _ hd => ?_
  exact (congrArg (· * _) (Finsupp.notMem_support_iff.1 hd)).trans (zero_mul _)

namespace IsFunctionalValue

variable {d : α → StateRing} {z : StateRing}

/-- Values vanish where the family does. -/
theorem eq_zero (h : IsFunctionalValue Λ d z) {K : ℕ} {e : ℤ}
    (hd : ∀ a, seriesCoefficient K e (d a) = 0) : seriesCoefficient K e z = 0 := by
  rw [h K e, funext hd]
  exact Λ.map_zero

/-- Limit functionals give the limits. -/
theorem eq_of_tendsto (h : IsFunctionalValue Λ d z) (hΛ : IsLimitFunctional f Λ) {z' : StateRing}
    (hd : ∀ K e, Tendsto (fun a => seriesCoefficient K e (d a)) f (𝓝 (seriesCoefficient K e z'))) :
    z = z' :=
  ext_seriesCoefficient fun K e => (h K e).trans (hΛ _ _ (hd K e))

/-- Values keep bounds on the order. -/
theorem hasOrderBound (h : IsFunctionalValue Λ d z) {c : ℤ} (hd : ∀ a, HasOrderBound c (d a)) :
    HasOrderBound c z := fun K e hne => by
  by_contra hlt
  exact hne (h.eq_zero fun a => by_contra fun hne' => hlt (hd a K e hne'))

/-- Limit functionals give series that start with one if all the series do. -/
theorem constantCoeff [f.NeBot] (h : IsFunctionalValue Λ d z) (hΛ : IsLimitFunctional f Λ)
    (hd : ∀ a, PowerSeries.constantCoeff (d a) = 1) : PowerSeries.constantCoeff z = 1 :=
  LaurentPolynomial.ext fun e => by
    refine (congrArg (fun c : LaurentPolynomial ℂ => c.coeff e)
      (PowerSeries.coeff_zero_eq_constantCoeff_apply z).symm).trans ((h 0 e).trans (hΛ _ _ ?_))
    simp only [seriesCoefficient, PowerSeries.coeff_zero_eq_constantCoeff_apply, hd]
    exact tendsto_const_nhds

/-- Values of products with a constant series. -/
theorem mul_const (h : IsFunctionalValue Λ d z) {w : ℕ → Finset ℤ}
    (hd : ∀ a K e, e ∉ w K → seriesCoefficient K e (d a) = 0) (b : StateRing) :
    IsFunctionalValue Λ (fun a => d a * b) (z * b) := fun K e => by
  rw [seriesCoefficient_mul (fun K e he => h.eq_zero fun a => hd a K e he)]
  have : (fun a => seriesCoefficient K e (d a * b)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, ∑ m ∈ w p.1,
        seriesCoefficient p.2 (-m + e) b • fun a => seriesCoefficient p.1 m (d a) :=
    funext fun a => by
      simp only [seriesCoefficient_mul (hd a), Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, h, smul_eq_mul, mul_comm]

end IsFunctionalValue

end QuantisationTheory.BVBFV
