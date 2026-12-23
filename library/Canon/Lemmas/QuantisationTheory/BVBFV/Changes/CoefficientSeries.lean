/-
Simple operators whose coefficients depend polynomially on a parameter at each order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundedSymmetric
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Linearity
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Scaling

/-!
# Series of simple operators

A family of coefficients `L i`, of which only finitely many have entries of order at most a given
one, gives at each time `t` the coefficients `∑ t ^ i L i`.  These are those of a generator, and
their operator is the series of the operators of the family, finite at each order.

## Main definitions

* `QuantisationTheory.BVBFV.IsPolynomialGenerator`: such families.
* `QuantisationTheory.BVBFV.timeCoefficient`: the coefficients at time `t`.

## Main results

* `QuantisationTheory.BVBFV.isOrderFamily_seriesOperator`: the operators raise the order, finitely
  many by less than any given step.
* `QuantisationTheory.BVBFV.seriesOperator_timeCoefficient`: the operator at time `t`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The order of an entry: twice the power of `ħ`, and the letters multiplied less the derived
ones. -/
def entryOrder (J : List ι) (Is : List (List ι)) (e : ℤ) : ℤ :=
  2 * e + ((Is.map List.length).sum : ℕ) - (J.length : ℕ)

/-- A family of coefficients of generators with finitely many words for given multiplied fields
and finitely many members with entries of order at most a given one. -/
structure IsPolynomialGenerator (aPart : Set N) (L : ℕ → OperatorCoefficients n N ι) : Prop where
  simple : ∀ i, IsSimpleGenerator aPart (L i)
  words : ∀ (inA : Bool) (Is : List (List ι)),
    (⋃ i, {J : List ι | ∃ e b, L i inA J Is e b ≠ 0}).Finite
  eventually : ∀ D : ℤ, ∃ m, ∀ i ≥ m, ∀ inA J Is e b,
    entryOrder J Is e ≤ D → L i inA J Is e b = 0

/-- The coefficients at time `t` of the family `L`. -/
def timeCoefficient (L : ℕ → OperatorCoefficients n N ι) (t : ℝ) : OperatorCoefficients n N ι :=
  fun inA J Is e b => ∑ᶠ i : ℕ, (t ^ i) • L i inA J Is e b

section Coefficients

variable {L L' : OperatorCoefficients n N ι} {Lf : ℕ → OperatorCoefficients n N ι}

/-- A sum of generators is a generator. -/
theorem isSimpleGenerator_add (hL : IsSimpleGenerator aPart L) (hL' : IsSimpleGenerator aPart L') :
    IsSimpleGenerator aPart (L + L') := by
  intro inA Is
  have hor : ∀ J e b, (L + L') inA J Is e b ≠ 0 →
      L inA J Is e b ≠ 0 ∨ L' inA J Is e b ≠ 0 := fun J e b h => by
    by_contra h0
    rw [not_or, not_not, not_not] at h0
    exact h (show L inA J Is e b + L' inA J Is e b = 0 by rw [h0.1, h0.2, add_zero])
  refine ⟨((hL inA Is).1.union (hL' inA Is).1).subset fun J ⟨e, b, h⟩ =>
    (hor J e b h).imp (fun h => ⟨e, b, h⟩) fun h => ⟨e, b, h⟩, fun J e b =>
    ⟨Submodule.add_mem _ ((hL inA Is).2 J e b).1 ((hL' inA Is).2 J e b).1, fun h =>
      (hor J e b h).elim ((hL inA Is).2 J e b).2 ((hL' inA Is).2 J e b).2⟩⟩

/-- The zero coefficients are those of a generator. -/
theorem isSimpleGenerator_zero :
    IsSimpleGenerator aPart (0 : OperatorCoefficients n N ι) := fun _ _ =>
  ⟨Set.finite_empty.subset fun _ ⟨_, _, h⟩ => h rfl,
    fun _ _ _ => ⟨Submodule.zero_mem _, fun h => absurd rfl h⟩⟩

/-- A combination of generators is a generator. -/
theorem isSimpleGenerator_sum {β : Type*} (s : Finset β) (c : β → ℝ)
    {K : β → OperatorCoefficients n N ι} (hK : ∀ i, IsSimpleGenerator aPart (K i)) :
    IsSimpleGenerator aPart (∑ i ∈ s, c i • K i) := by
  induction s using Finset.cons_induction with
  | empty => exact isSimpleGenerator_zero
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact isSimpleGenerator_add (isSimpleGenerator_smul (hK i) _) ih

/-- Up to a given order the series is a finite sum. -/
theorem exists_timeCoefficient_eq_sum (hL : IsPolynomialGenerator aPart Lf) (D : ℤ) :
    ∃ m, (∀ i ≥ m, ∀ inA J Is e b, entryOrder J Is e ≤ D → Lf i inA J Is e b = 0) ∧
      ∀ (t : ℝ) inA J Is e b, entryOrder J Is e ≤ D →
        timeCoefficient Lf t inA J Is e b =
          (∑ i ∈ Finset.range m, t ^ i • Lf i) inA J Is e b := by
  obtain ⟨m, hm⟩ := hL.eventually D
  refine ⟨m, hm, fun t inA J Is e b he => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine finsum_eq_finsetSum_of_support_subset _ fun i hi => ?_
  exact Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hi (by
    show t ^ i • Lf i inA J Is e b = 0
    rw [hm i h inA J Is e b he, smul_zero])))

/-- **The coefficients at each time are those of a generator.** -/
theorem isSimpleGenerator_timeCoefficient (hL : IsPolynomialGenerator aPart Lf) (t : ℝ) :
    IsSimpleGenerator aPart (timeCoefficient Lf t) := by
  intro inA Is
  refine ⟨(hL.words inA Is).subset fun J ⟨e, b, h⟩ => ?_, fun J e b => ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, Lf i inA J Is e b ≠ 0 := by
      by_contra h0
      rw [not_exists] at h0
      exact h (finsum_eq_zero_of_forall_eq_zero fun i => by rw [not_not.1 (h0 i), smul_zero])
    exact Set.mem_iUnion.2 ⟨i, e, b, hi⟩
  · obtain ⟨m, -, hm⟩ := exists_timeCoefficient_eq_sum hL (entryOrder J Is e)
    rw [hm t inA J Is e b le_rfl]
    exact (isSimpleGenerator_sum _ _ hL.simple inA Is).2 J e b

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- Coefficients that agree up to the order `D` give operators that agree `D` above the bound of
the functional. -/
theorem seriesOperator_congr_coefficient
    {c : ℤ} (hc : VanishesBelow F c) {D : ℤ}
    (h : ∀ inA J Is e b, entryOrder J Is e ≤ D → L inA J Is e b = L' inA J Is e b)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ)
    (he : 2 * e + listWeight l ≤ c + D) :
    seriesOperator oN L F l e = seriesOperator oN L' F l e := by
  simp only [seriesOperator_eq_sum_terms]
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A hA =>
    finsum_congr fun Je => ?_
  have hb : ∀ b, operatorTerm oN L F l e inA A Je b = operatorTerm oN L' F l e inA A Je b := by
    intro b
    by_cases ho : entryOrder Je.1 (wordsAt inA l A) Je.2 ≤ D
    · rw [operatorTerm, operatorTerm, h inA _ _ _ b ho]
    · have h0 : ∀ M : OperatorCoefficients n N ι, operatorTerm oN M F l e inA A Je b = 0 :=
        fun M => (operatorTerm_congr oN (G := 0) l e inA A (Finset.mem_filter.1 hA).2 Je b
          fun l' e' he' => by
            rw [hc l' e' (by unfold entryOrder at ho; omega)]
            rfl).trans (by simp [operatorTerm, substitutedValue])
      rw [h0, h0]
  rw [hb, hb]

/-- The zero coefficients give zero. -/
theorem seriesOperator_zero_coefficient
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    seriesOperator oN (0 : OperatorCoefficients n N ι) F l e = 0 := by
  rw [seriesOperator_eq_sum_terms]
  refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A _ =>
    finsum_eq_zero_of_forall_eq_zero fun Je => ?_
  rw [operatorTerm_eq_zero_of_coefficient oN hF _ _ _ _ _ _ rfl,
    operatorTerm_eq_zero_of_coefficient oN hF _ _ _ _ _ _ rfl, mul_zero, add_zero, mul_zero]

/-- A substituted value is additive in the coefficient. -/
theorem substitutedValue_add_coefficient
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (inA : Bool) (J : List ι) {k : ℕ}
    (a a' : (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (ha : (show (y : N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ from a) ∈
      sideForms n N (bif inA then aPart else aPartᶜ) k)
    (ha' : (show (y : N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ from a') ∈
      sideForms n N (bif inA then aPart else aPartᶜ) k)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    substitutedValue oN inA J (a + a') S q F rest =
      substitutedValue oN inA J a S q F rest + substitutedValue oN inA J a' S q F rest := by
  rw [substitutedValue_eq_collapsedValue inA J (a + a') S q rest,
    substitutedValue_eq_collapsedValue inA J a S q rest,
    substitutedValue_eq_collapsedValue inA J a' S q rest]
  have hadd : fieldProduct (⟨k, a + a'⟩ : GradedForm n N) S q =
      fieldProduct (⟨k, a⟩ : GradedForm n N) S q + fieldProduct (⟨k, a'⟩ : GradedForm n N) S q := by
    refine form_ext fun y v => ?_
    refine (fieldProduct_apply _ S q y v).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      (fieldProduct_apply _ S q y v) (fieldProduct_apply _ S q y v)).symm)
    exact wedgeValue_add [] _ (a y) (a' y) v
  refine (congrArg (fun σ => collapsedValue oN inA J σ F rest) hadd).trans ?_
  exact collapsedValue_add hF inA J (fieldProduct_mem_sideForms (γ := ⟨k, a⟩) ha S q)
    (fieldProduct_mem_sideForms (γ := ⟨k, a'⟩) ha' S q) rest

/-- The operator is additive in the coefficients. -/
theorem seriesOperator_add_coefficient (hL : IsSimpleGenerator aPart L)
    (hL' : IsSimpleGenerator aPart L')
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    seriesOperator oN (L + L') F l e =
      seriesOperator oN L F l e + seriesOperator oN L' F l e := by
  simp only [seriesOperator_eq_sum_terms, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A hA => ?_
  have hf := finite_operatorTerm oN hL hF hc l e inA A (Finset.mem_filter.1 hA).2
  have hg := finite_operatorTerm oN hL' hF hc l e inA A (Finset.mem_filter.1 hA).2
  have h0 : ∀ Je ∉ hf.toFinset ∪ hg.toFinset, ∀ b, operatorTerm oN L F l e inA A Je b = 0 ∧
      operatorTerm oN L' F l e inA A Je b = 0 := fun Je hJe b => by
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_exists,
      not_and, ne_eq, not_not] at hJe
    exact ⟨hJe.1 e le_rfl b, hJe.2 e le_rfl b⟩
  have hadd : ∀ Je b, operatorTerm oN (L + L') F l e inA A Je b =
      operatorTerm oN L F l e inA A Je b + operatorTerm oN L' F l e inA A Je b := fun Je b => by
    rw [operatorTerm, operatorTerm, operatorTerm, ← HahnSeries.coeff_add,
      ← substitutedValue_add_coefficient hF inA Je.1 _ _ ((hL inA _).2 Je.1 Je.2 b).1
        ((hL' inA _).2 Je.1 Je.2 b).1]
    rfl
  rw [finsum_operatorTerm_eq_sum oN l e inA A _ fun Je hJe b => (h0 Je hJe b).1,
    finsum_operatorTerm_eq_sum oN l e inA A _ fun Je hJe b => (h0 Je hJe b).2,
    finsum_operatorTerm_eq_sum oN l e inA A (hf.toFinset ∪ hg.toFinset) fun Je hJe b => by
      rw [hadd, (h0 Je hJe b).1, (h0 Je hJe b).2, add_zero],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Je _ => by rw [hadd, hadd]; ring

/-- The operator of a combination is that combination of operators. -/
theorem seriesOperator_sum_coefficient {β : Type*} (s : Finset β) (w : β → ℝ)
    {K : β → OperatorCoefficients n N ι} (hK : ∀ i, IsSimpleGenerator aPart (K i))
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    seriesOperator oN (∑ i ∈ s, w i • K i) F l e =
      ∑ i ∈ s, (w i : ℂ) * seriesOperator oN (K i) F l e := by
  induction s using Finset.cons_induction with
  | empty => exact seriesOperator_zero_coefficient hF l e
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      seriesOperator_add_coefficient (isSimpleGenerator_smul (hK i) _)
        (isSimpleGenerator_sum s w hK) hF hc,
      seriesOperator_smul oN _ _ hF, ih, Complex.real_smul]

/-- **The operator at time `t`** is the series of the operators of the family, finite at each
order. -/
theorem seriesOperator_timeCoefficient (hL : IsPolynomialGenerator aPart Lf)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c) (t : ℝ)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    (Function.support fun i => (t : ℂ) ^ i * seriesOperator oN (Lf i) F l e).Finite ∧
      seriesOperator oN (timeCoefficient Lf t) F l e =
        ∑ᶠ i, (t : ℂ) ^ i * seriesOperator oN (Lf i) F l e := by
  obtain ⟨m, hm, hsum⟩ := exists_timeCoefficient_eq_sum hL (2 * e + listWeight l - c)
  have hz : (Function.support fun i => (t : ℂ) ^ i * seriesOperator oN (Lf i) F l e) ⊆
      ↑(Finset.range m) := fun i hi =>
    Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hi (by
      show (t : ℂ) ^ i * seriesOperator oN (Lf i) F l e = 0
      rw [seriesOperator_congr_coefficient hc (L' := 0)
        (fun inA J Is e' b ho => hm i h inA J Is e' b ho) l e (by omega),
        seriesOperator_zero_coefficient hF, mul_zero])))
  refine ⟨(Finset.range m).finite_toSet.subset hz, ?_⟩
  rw [finsum_eq_finsetSum_of_support_subset _ hz,
    seriesOperator_congr_coefficient hc (fun inA J Is e' b ho => hsum t inA J Is e' b ho) l e
      (by omega),
    seriesOperator_sum_coefficient _ _ hL.simple hF hc]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_pow]

/-- **The operators of the family raise the order**, only finitely many by less than any given
step. -/
theorem isOrderFamily_seriesOperator (hL : IsPolynomialGenerator aPart Lf)
    (hkeep : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg,
      functionalOfValues (seriesOperator oN (Lf i) F) ∈
        boundedSymmetricFunctionals n N ι ρ aPart deg) :
    IsOrderFamily listWeight (boundedSymmetricFunctionals n N ι ρ aPart deg) 1
      fun i F => functionalOfValues (seriesOperator oN (Lf i) F) := by
  have hcoeff : ∀ i {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ},
      F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg → ∀ l e,
        (functionalOfValues (seriesOperator oN (Lf i) F) l).coeff e =
          seriesOperator oN (Lf i) F l e := fun i {F} hF => by
    obtain ⟨⟨hform, c, hc⟩, -⟩ := hF
    exact coeff_functionalOfValues_seriesOperator (hL.simple i) hform hc
  refine ⟨hkeep,
    fun i F hF G hG => funext fun l => ?_, fun i z F hF => funext fun l => ?_,
    fun i F hF c hc => hasOrderAtLeast_seriesOperator (hL.simple i) hF.1.1 hc, fun d => ?_⟩
  · ext e
    simp only [Pi.add_apply, HahnSeries.coeff_add]
    rw [hcoeff i (Submodule.add_mem _ hF hG), hcoeff i hF, hcoeff i hG]
    obtain ⟨c, hc⟩ := hF.1.2
    obtain ⟨c', hc'⟩ := hG.1.2
    exact seriesOperator_add oN (hL.simple i) hF.1.1 hG.1.1 hc hc' l e
  · ext e
    obtain ⟨c, hc⟩ := hF.1.2
    rw [hcoeff i (Submodule.smul_mem _ z hF), Pi.smul_apply, smul_eq_mul,
      seriesOperator_series_smul oN (hL.simple i) hF.1.1 hc,
      coeff_mul_eq_sum_Icc z _ e z.order ((2 * e + listWeight l - c) / 2)
        (fun a ha => HahnSeries.coeff_eq_zero_of_lt_order ha) fun a ha => ?_]
    · exact Finset.sum_congr rfl fun a _ => by rw [hcoeff i hF]
    · rw [hcoeff i hF]
      exact seriesOperator_eq_zero_of_le oN (hL.simple i) hF.1.1 hc l _ (by omega)
  · obtain ⟨m, hm⟩ := hL.eventually (1 + d)
    refine ⟨m, fun i hi F hF c hc l e he => ?_⟩
    rw [hcoeff i hF, seriesOperator_congr_coefficient hc (L' := 0)
      (fun inA J Is e' b ho => hm i hi inA J Is e' b ho) l e (by omega),
      seriesOperator_zero_coefficient hF.1.1]

end Coefficients

end QuantisationTheory.BVBFV
