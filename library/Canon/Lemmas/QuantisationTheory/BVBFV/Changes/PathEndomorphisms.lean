/-
Simple operators as endomorphisms of the states, and the paths they generate.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.CoefficientSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PolynomialCommutator
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateSums

/-!
# Paths of endomorphisms of the states

A generator that keeps the states of bounded order is an endomorphism of them over the Laurent
series in `ħ`.  A path of endomorphisms that is a series in the time, with the commutators with a
series of such generators as derivative, solves the equation of a change of data.

## Main results

* `QuantisationTheory.BVBFV.exists_simpleEndomorphism`: the endomorphism of a generator.
* `QuantisationTheory.BVBFV.exists_generatingPath`: **the generators of a polynomial path.**
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- **A generator that keeps the states is an endomorphism of them.** -/
theorem exists_simpleEndomorphism {L : OperatorCoefficients n N ι} (hL : IsSimpleGenerator aPart L)
    (hkeep : ∀ F ∈ boundedOrderStates ι ρ aPart deg oN,
      functionalOfValues (seriesOperator oN L F) ∈ boundedOrderStates ι ρ aPart deg oN) :
    ∃ T : Module.End (LaurentSeries ℂ) (boundedOrderStates ι ρ aPart deg oN),
      ∀ F l e, ((T F).1 l).coeff e = seriesOperator oN L F.1 l e := by
  have hcoeff : ∀ F ∈ boundedOrderStates ι ρ aPart deg oN, ∀ l e,
      (functionalOfValues (seriesOperator oN L F) l).coeff e = seriesOperator oN L F l e :=
    fun F hF => by
      obtain ⟨⟨hform, -, -⟩, c, hc⟩ := hF
      exact coeff_functionalOfValues_seriesOperator hL hform hc
  refine ⟨{ toFun := fun F => ⟨_, hkeep F.1 F.2⟩, map_add' := fun F G => ?_,
            map_smul' := fun z F => ?_ }, fun F => hcoeff F.1 F.2⟩
  · refine Subtype.ext (funext fun l => HahnSeries.ext (funext fun e => ?_))
    obtain ⟨⟨hF, -, -⟩, c, hc⟩ := F.2
    obtain ⟨⟨hG, -, -⟩, c', hc'⟩ := G.2
    exact (hcoeff _ (F + G).2 l e).trans ((seriesOperator_add oN hL hF hG hc hc' l e).trans
      (congrArg₂ (· + ·) (hcoeff _ F.2 l e) (hcoeff _ G.2 l e)).symm)
  · refine Subtype.ext (funext fun l => HahnSeries.ext (funext fun e => ?_))
    obtain ⟨⟨hF, -, -⟩, c, hc⟩ := F.2
    refine (hcoeff _ (z • F).2 l e).trans ((seriesOperator_series_smul oN hL hF hc z l e).trans ?_)
    refine Eq.trans ?_ (coeff_mul_eq_sum_Icc z _ e z.order ((2 * e + listWeight l - c) / 2)
      (fun a ha => HahnSeries.coeff_eq_zero_of_lt_order ha) fun a ha => ?_).symm
    · exact Finset.sum_congr rfl fun a _ => by rw [hcoeff _ F.2]
    · rw [hcoeff _ F.2]
      exact seriesOperator_eq_zero_of_le oN hL hF hc l _ (by omega)

/-- The operator at time `t` as the sum of the family. -/
theorem isOrderSum_timeCoefficient {L : ℕ → OperatorCoefficients n N ι}
    (hL : IsPolynomialGenerator aPart L)
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg) (t : ℝ) :
    IsOrderSum (fun i => (HahnSeries.C ((t : ℂ) ^ i) : LaurentSeries ℂ) •
      functionalOfValues (seriesOperator oN (L i) F))
      (functionalOfValues (seriesOperator oN (timeCoefficient L t) F)) := fun l e => by
  obtain ⟨⟨hform, c, hc⟩, -⟩ := hF
  simp only [coeff_const_smul, coeff_functionalOfValues_seriesOperator (hL.simple _) hform hc,
    coeff_functionalOfValues_seriesOperator (isSimpleGenerator_timeCoefficient hL t) hform hc]
  exact seriesOperator_timeCoefficient hL hform hc t l e

/-- **The generators of a polynomial path**: a path of endomorphisms that is the sum of a family
with the commutators as derivative solves the equation of a change of data. -/
theorem exists_generatingPath (hn : 1 ≤ n) (hA : IsClopen aPart)
    {L : ℕ → OperatorCoefficients n N ι} (hL : IsPolynomialGenerator aPart L)
    (hkeep : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg,
      functionalOfValues (seriesOperator oN (L i) F) ∈
        boundedSymmetricFunctionals n N ι ρ aPart deg)
    {Ω : ℕ → (List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) →
      List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} {r : ℤ}
    (hΩ : IsOrderFamily listWeight (boundedSymmetricFunctionals n N ι ρ aPart deg) r Ω)
    (hcomm : ∀ j : ℕ, ∀ F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg,
      (HahnSeries.C (j + 1 : ℂ) : LaurentSeries ℂ) • Ω (j + 1) F =
        ∑ i ∈ Finset.range (j + 1),
          (functionalOfValues (seriesOperator oN (L i) (Ω (j - i) F)) -
            Ω (j - i) (functionalOfValues (seriesOperator oN (L i) F))))
    {B : ℝ → Module.End (LaurentSeries ℂ) (boundedOrderStates ι ρ aPart deg oN)}
    (hB : ∀ (t : ℝ) F, IsOrderSum (fun i => (HahnSeries.C ((t : ℂ) ^ i) : LaurentSeries ℂ) •
      Ω i F.1) (B t F).1) :
    ∃ τ : ℝ → Module.End (LaurentSeries ℂ) (boundedOrderStates ι ρ aPart deg oN),
      (∀ t F l e, ((τ t F).1 l).coeff e = seriesOperator oN (timeCoefficient L t) F.1 l e) ∧
      ∀ F t l e, HasDerivAt (fun s => ((B s F).1 l).coeff e)
        (((τ t (B t F)).1 l).coeff e - ((B t (τ t F)).1 l).coeff e) t := by
  have hτ := isOrderFamily_seriesOperator (oN := oN) hL hkeep
  have hmem : ∀ t : ℝ, ∀ F ∈ boundedOrderStates ι ρ aPart deg oN,
      functionalOfValues (seriesOperator oN (timeCoefficient L t) F) ∈
        boundedOrderStates ι ρ aPart deg oN := fun t F hF => by
    have hF' := mem_boundedSymmetric_of_mem_boundedOrderStates hF
    obtain ⟨c, hc⟩ := hF.2
    have h := mem_boundedSymmetric_of_isOrderSum (c := c + 1)
      (fun i => Submodule.smul_mem _ _ (hkeep i F hF'))
      (fun i => (hτ.shift i F hF' c hc).const_smul _)
      (fun d => (hτ.eventually d).imp fun _ hm i hi => (hm i hi F hF' c hc).const_smul _)
      (isOrderSum_timeCoefficient (oN := oN) hL hF' t)
    exact seriesOperator_mem_boundedOrderStates hn hA (isSimpleGenerator_timeCoefficient hL t) hF
      h.1.1 h.2
  choose τ hτc using fun t => exists_simpleEndomorphism (isSimpleGenerator_timeCoefficient hL t)
    (hmem t)
  have hval : ∀ t F, (τ t F).1 =
      functionalOfValues (seriesOperator oN (timeCoefficient L t) F.1) := fun t F =>
    funext fun l => HahnSeries.ext (funext fun e => by
      obtain ⟨⟨hform, -, -⟩, c, hc⟩ := F.2
      rw [hτc, coeff_functionalOfValues_seriesOperator (isSimpleGenerator_timeCoefficient hL t)
        hform hc])
  refine ⟨τ, hτc, fun F t l e => ?_⟩
  have hsub : ∀ F : boundedOrderStates ι ρ aPart deg oN,
      F.1 ∈ boundedSymmetricFunctionals n N ι ρ aPart deg := fun F =>
    mem_boundedSymmetric_of_mem_boundedOrderStates F.2
  obtain ⟨c, hc⟩ := F.2.2
  refine hasDerivAt_orderSum_commutator hτ hΩ hcomm (hsub F) hc (fun s => hB s F) (hsub _) ?_
    (hsub (τ t F)) ?_ (hB t _) l e
  · rw [hval]
    exact isOrderSum_timeCoefficient hL (hsub F) t
  · rw [hval]
    exact isOrderSum_timeCoefficient hL (hsub _) t

end QuantisationTheory.BVBFV
