/-
Sums of states of growing perturbative order are states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates
import Canon.FieldTheoryResults.BVBFV.Conjugation
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PolynomialFlow

/-!
# Sums of states of growing order

At a given power of `ħ`, on lists of a given weight, a family of states of growing order is a
finite family.  Linearity, the symmetries and regularity are read there, so the sum is a state of
bounded order, and the flow of an order-raising polynomial family of operators keeps these states.

## Main results

* `QuantisationTheory.BVBFV.mem_boundedOrderStates_of_locally`: membership is local in the orders.
* `QuantisationTheory.BVBFV.mem_boundedOrderStates_of_isOrderSum`: the sum is a state.
* `QuantisationTheory.BVBFV.exists_polynomialFlow_boundedOrderStates`: the flow on the states.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

omit [IsManifold (𝓡 n) ∞ N] in
/-- The Koszul sign acts on each coefficient. -/
theorem coeff_koszulSign_mul (a b : ℤ) (x : LaurentSeries ℂ) (e : ℤ) :
    (koszulSign (LaurentSeries ℂ) a b * x).coeff e = koszulSign ℂ a b * x.coeff e := by
  simp only [koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul]

/-- The weight of the list does not depend on the forms. -/
theorem listWeight_variableList {k : ℕ} (r : List ((Bool × ι × ρ) × ℝ)) (c : Fin k → WordKind ι)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    listWeight (ρ := ρ) (deg := deg) (variableList r (fun a => (c a).inDegree (q a)) β) =
      (r.length : ℤ) + ∑ a, ((c a).2.1.length : ℤ) := by
  simp [listWeight, variableList, residualVariable, Function.comp_def, List.sum_ofFn]

/-- The derivation of the fields reads lists of the same weight at the same power of `ħ`. -/
theorem coeff_fieldDerivation_congr
    {F G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} {e : ℤ}
    (l : List (compositeSpace n N ι ρ aPart deg).Point)
    (h : ∀ m, listWeight m = listWeight l → (F m).coeff e = (G m).coeff e) :
    (fieldDerivation F l).coeff e = (fieldDerivation G l).coeff e := by
  suffices key : ∀ pre l : List (compositeSpace n N ι ρ aPart deg).Point,
      (∀ m, listWeight m = listWeight (pre ++ l) → (F m).coeff e = (G m).coeff e) →
      (fieldDerivationAux F pre l).coeff e = (fieldDerivationAux G pre l).coeff e from
    key [] l h
  intro pre l
  induction l generalizing pre with
  | nil => simp [fieldDerivationAux]
  | cons x l ih =>
    intro h
    simp only [fieldDerivationAux, HahnSeries.coeff_add, coeff_koszulSign_mul]
    rw [ih (pre ++ [x]) (by simpa using h)]
    refine congrArg (fun z => koszulSign ℂ _ _ * z + _) ?_
    obtain ⟨_ | ⟨inA, I, q⟩, α⟩ := x
    · simp [fieldDifferential]
    · simp only [fieldDifferential, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      exact h _ (by simp [listWeight])

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **A functional of bounded order that agrees with states at each weight and power of `ħ` is a
state of bounded order.** -/
theorem mem_boundedOrderStates_of_locally
    {S : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} {c : ℤ}
    (hlow : HasOrderAtLeast listWeight c S)
    (hfin : ∀ w e : ℤ, ∃ P ∈ stateSpace ι aPart ρ deg oN,
      ∀ l, listWeight l ≤ w → (S l).coeff e = (P l).coeff e) :
    S ∈ boundedOrderStates ι ρ aPart deg oN := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, c, hlow⟩
  · intro pre post i v v'
    ext e
    obtain ⟨P, hP, hPS⟩ := hfin (max (listWeight (pre ++ ⟨i, v + v'⟩ :: post))
      (max (listWeight (pre ++ ⟨i, v⟩ :: post)) (listWeight (pre ++ ⟨i, v'⟩ :: post)))) e
    rw [HahnSeries.coeff_add, hPS _ (le_max_left _ _),
      hPS _ ((le_max_left _ _).trans (le_max_right _ _)),
      hPS _ ((le_max_right _ _).trans (le_max_right _ _)), ← HahnSeries.coeff_add]
    exact congrArg (fun x : LaurentSeries ℂ => x.coeff e) (hP.1.1 pre post i v v')
  · intro pre post i a v
    ext e
    obtain ⟨P, hP, hPS⟩ := hfin (max (listWeight (pre ++ ⟨i, a • v⟩ :: post))
      (listWeight (pre ++ ⟨i, v⟩ :: post))) e
    have h := congrArg (fun x : LaurentSeries ℂ => x.coeff e) (hP.1.2.1 pre post i a v)
    simp only [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at h ⊢
    rwa [hPS _ (le_max_left _ _), hPS _ (le_max_right _ _)]
  · intro pre post x y
    ext e
    obtain ⟨P, hP, hPS⟩ := hfin (max (listWeight (pre ++ x :: y :: post))
      (listWeight (pre ++ y :: x :: post))) e
    rw [coeff_koszulSign_mul, hPS _ (le_max_left _ _), hPS _ (le_max_right _ _),
      ← coeff_koszulSign_mul]
    exact congrArg (fun x : LaurentSeries ℂ => x.coeff e) (hP.1.2.2 pre post x y)
  · intro pre post inA u v a b q α
    ext e
    obtain ⟨P, hP, hPS⟩ := hfin (max
      (listWeight (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post))
      (listWeight (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post))) e
    rw [coeff_koszulSign_mul, hPS _ (le_max_left _ _), hPS _ (le_max_right _ _),
      ← coeff_koszulSign_mul]
    exact congrArg (fun x : LaurentSeries ℂ => x.coeff e) (hP.2.1 pre post inA u v a b q α)
  · intro r k cs
    set w := (r.length : ℤ) + ∑ a, ((cs a).2.1.length : ℤ) with hw
    refine ⟨⟨(c - w) / 2, fun e he q β =>
      hlow _ e (by rw [listWeight_variableList r cs q β, ← hw]; omega)⟩, fun e => ?_⟩
    obtain ⟨P, hP, hPS⟩ := hfin w e
    have hval : ∀ q β, orderCoefficient S r cs e q β = orderCoefficient P r cs e q β :=
      fun q β => hPS _ (listWeight_variableList r cs q β).le
    rw [funext₂ hval]
    exact (hP.2.2 r k cs).2 e

/-- **A sum of states of growing order is a state of bounded order.** -/
theorem mem_boundedOrderStates_of_isOrderSum
    {K : ℕ → List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} {c : ℤ}
    (hK : ∀ k, K k ∈ boundedOrderStates ι ρ aPart deg oN)
    (hc : ∀ k, HasOrderAtLeast listWeight c (K k))
    (hd : ∀ d : ℕ, ∃ m, ∀ k ≥ m, HasOrderAtLeast listWeight (c + d) (K k))
    {S : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} (hS : IsOrderSum K S) :
    S ∈ boundedOrderStates ι ρ aPart deg oN := by
  refine mem_boundedOrderStates_of_locally (hS.hasOrderAtLeast hc) fun w e => ?_
  obtain ⟨m, hm⟩ := hd (2 * e + w - c + 1).toNat
  refine ⟨∑ k ∈ Finset.range m, K k, Submodule.sum_mem _ fun k _ => (hK k).1, fun l hl => ?_⟩
  have h := (hS.hasOrderAtLeast_sub_sum hm) l e (by omega)
  rwa [Pi.sub_apply, HahnSeries.coeff_sub, sub_eq_zero] at h

/-- **The flow of an order-raising polynomial family on the states of bounded order.** -/
theorem exists_polynomialFlow_boundedOrderStates
    {τ : ℕ → (List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) →
      List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hτ : IsOrderFamily listWeight (boundedOrderStates ι ρ aPart deg oN) 1 τ) :
    ∃ U : ℝ → (List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) →
        List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ,
      ∀ F ∈ boundedOrderStates ι ρ aPart deg oN,
        U 0 F = F ∧ ∀ t : ℝ, U t F ∈ boundedOrderStates ι ρ aPart deg oN ∧
          IsOrderSum (fun k => (HahnSeries.C ((t : ℂ) ^ k) : LaurentSeries ℂ) • flowTerm τ F k)
            (U t F) ∧
          ∀ l e, (Function.support fun i => (t : ℂ) ^ i * (τ i (U t F) l).coeff e).Finite ∧
            HasDerivAt (fun s => (U s F l).coeff e)
              (∑ᶠ i, (t : ℂ) ^ i * (τ i (U t F) l).coeff e) t :=
  exists_polynomialFlow hτ (fun _ hF => hF.2) fun _ _ hK hc hd _ hS =>
    mem_boundedOrderStates_of_isOrderSum hK hc hd hS

end QuantisationTheory.BVBFV
