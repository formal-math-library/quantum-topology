/-
The image of a state of bounded order under a simple operator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SimpleDerivation
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateSums
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Linearity
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence

/-!
# Simple operators act on states of bounded order

A simple operator that raises the order takes states of bounded order into states of bounded
order, with the bound raised by one, when the image is formal and symmetric in the letters.

## Main results

* `QuantisationTheory.BVBFV.seriesOperator_mem_boundedOrderStates`: the image is such a state.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- A functional whose coefficients are formal is formal. -/
theorem mem_formalFunctionals_of_coeff {W : GradedSpace.{0}}
    {f : List W.Point → LaurentSeries ℂ}
    (hf : ∀ m : ℤ, (fun l => (f l).coeff m) ∈ formalFunctionals W ℂ) :
    f ∈ formalFunctionals W (LaurentSeries ℂ) := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · ext m
    rw [HahnSeries.coeff_add]
    exact (hf m).1 pre post i v v'
  · ext m
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
      ← Algebra.smul_def]
    exact (hf m).2.1 pre post i c v
  · ext m
    simp only [koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul]
    simpa only [koszulSign, ← zsmul_eq_mul] using (hf m).2.2 pre post x y

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
  {L : OperatorCoefficients n N ι}

/-- The coefficients of the image are the values of the operator. -/
theorem coeff_functionalOfValues_seriesOperator (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c) (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    (functionalOfValues (seriesOperator oN L F) l).coeff e = seriesOperator oN L F l e := by
  have h : BddBelow (Function.support (seriesOperator oN L F l)) :=
    ⟨(c - listWeight l) / 2, fun e' he' => not_lt.1 fun hlt =>
      he' (seriesOperator_eq_zero_of_le oN hL hF hc l e' (by omega))⟩
  rw [functionalOfValues, dif_pos h]
  rfl

/-- The image of a functional of order at least `c` has order at least `c + 1`. -/
theorem hasOrderAtLeast_seriesOperator (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c) :
    HasOrderAtLeast listWeight (c + 1) (functionalOfValues (seriesOperator oN L F)) :=
  fun l e he => by
    rw [coeff_functionalOfValues_seriesOperator hL hF hc]
    exact seriesOperator_eq_zero_of_le oN hL hF hc l e (by omega)

/-- **A simple operator that raises the order takes states of bounded order to states of bounded
order**, when the image is formal and symmetric in the letters. -/
theorem seriesOperator_mem_boundedOrderStates (hn : 1 ≤ n) (hA : IsClopen aPart)
    (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ boundedOrderStates ι ρ aPart deg oN)
    (hGform : functionalOfValues (seriesOperator oN L F) ∈
      formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hGlet : IsLetterSymmetric (functionalOfValues (seriesOperator oN L F))) :
    functionalOfValues (seriesOperator oN L F) ∈ boundedOrderStates ι ρ aPart deg oN := by
  obtain ⟨⟨hform, hlet, hreg⟩, c₀, hc⟩ := hF
  set G := functionalOfValues (seriesOperator oN L F) with hG
  have hval : ∀ l e, (G l).coeff e = seriesOperator oN L F l e :=
    coeff_functionalOfValues_seriesOperator hL hform hc
  have hfun : ∀ e, (fun l => (G l).coeff e) = fun l => seriesOperator oN L F l e := fun e =>
    funext fun l => hval l e
  have hlow : HasOrderAtLeast listWeight (c₀ + 1) G := hasOrderAtLeast_seriesOperator hL hform hc
  refine ⟨⟨hGform, hGlet, (isRegularState_iff hA).2 fun r k cs => ?_⟩, c₀ + 1, hlow⟩
  have hreg' : ∀ (k : ℕ) (d : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN d (orderCoefficient F r d e) ∧
        IsLogSum oN d (orderCoefficient (fieldDerivation F) r d e) := fun k d e =>
    (((isRegularState_iff hA).1 hreg r k d).choose_spec e).2
  refine ⟨(c₀ + 1 - ((r.length : ℤ) + ∑ a, ((cs a).2.1.length : ℤ))) / 2, fun e => ⟨fun he q β =>
    ⟨hlow _ e (by rw [listWeight_variableList r cs q β]; omega), ?_⟩, ?_, ?_⟩⟩
  · refine (coeff_fieldDerivation_congr (G := 0) _ fun m hm =>
      hlow m e (by rw [hm, listWeight_variableList r cs q β]; omega)).trans ?_
    rw [fieldDerivation_eq_derivation_fieldMap hA, derivation_zero_functional]
    rfl
  · rw [show orderCoefficient G r cs e = fun q β =>
        seriesOperator oN L F (variableList r (fun a => (cs a).inDegree (q a)) β) e from
      funext₂ fun q β => hval _ e]
    exact isLogSum_seriesOperator oN r hn hL hform hc
      (fun k d e => (hreg' k d e).1) e cs
  · rw [show orderCoefficient (fieldDerivation G) r cs e = fun q β =>
        derivation (fieldMap ι ρ deg hA) (fun l => seriesOperator oN L F l e)
          (variableList r (fun a => (cs a).inDegree (q a)) β) from
      funext₂ fun q β => by
        rw [fieldDerivation_eq_derivation_fieldMap hA, ← hfun]
        exact coeff_derivation _ G e _]
    exact isLogSum_derivation_seriesOperator oN r hn hA hL hform hc hreg' e cs

end QuantisationTheory.BVBFV
