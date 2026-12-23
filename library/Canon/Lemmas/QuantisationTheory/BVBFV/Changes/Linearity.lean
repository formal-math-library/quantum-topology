/-
The operators of changes of data are linear over Laurent series in `ħ`.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Lowering

/-!
# The operators of changes of data are linear over Laurent series

On functionals of bounded order a generator's operator is a sum with finitely many terms, so it
is additive and commutes with multiplication by a Laurent series in `ħ`.

## Main results

* `QuantisationTheory.BVBFV.seriesOperator_add`: sums.
* `QuantisationTheory.BVBFV.seriesOperator_series_smul`: multiplication by a Laurent series.
-/

open scoped Manifold ContDiff Classical

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

omit [IsManifold (𝓡 n) ∞ N] in
/-- The coefficient of a product of Laurent series as a sum over a range that holds the factors. -/
theorem coeff_mul_eq_sum_Icc (z x : LaurentSeries ℂ) (m p q : ℤ)
    (hp : ∀ a < p, z.coeff a = 0) (hq : ∀ a, q < a → x.coeff (m - a) = 0) :
    (z * x).coeff m = ∑ a ∈ Finset.Icc p q, z.coeff a * x.coeff (m - a) := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun a _ _ => a.1) ?_ ?_ ?_ ?_
  · intro a ha hne
    obtain ⟨-, -, hm⟩ := Finset.mem_antidiagonal.1 ha
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · by_contra h
      exact hne (by rw [hp _ (not_le.1 h), zero_mul])
    · by_contra h
      refine hne ?_
      rw [show a.2 = m - a.1 by omega, hq _ (not_le.1 h), mul_zero]
  · intro a ha hane b hb hbne hab
    obtain ⟨-, -, hma⟩ := Finset.mem_antidiagonal.1 ha
    obtain ⟨-, -, hmb⟩ := Finset.mem_antidiagonal.1 hb
    exact Prod.ext hab (by omega)
  · intro a ha hne
    exact ⟨(a, m - a), Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul hne,
      right_ne_zero_of_mul hne, by omega⟩, hne, rfl⟩
  · intro a ha hne
    obtain ⟨-, -, hm⟩ := Finset.mem_antidiagonal.1 ha
    rw [show a.2 = m - a.1 by omega]

variable {F G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- Bounds of the order give one for the sum. -/
theorem VanishesBelow.add {c c' : ℤ} (hF : VanishesBelow F c) (hG : VanishesBelow G c') :
    VanishesBelow (F + G) (min c c') := fun l e he => by
  rw [Pi.add_apply, HahnSeries.coeff_add, hF l e (he.trans_le (min_le_left _ _)),
    hG l e (he.trans_le (min_le_right _ _)), add_zero]

/-- A multiple by a Laurent series has the bound shifted by twice the order of the series. -/
theorem VanishesBelow.series_smul {c : ℤ} (hc : VanishesBelow F c)
    (z : LaurentSeries ℂ) : VanishesBelow (z • F) (2 * z.order + c) := fun l e he => by
  rw [Pi.smul_apply, smul_eq_mul, coeff_mul_eq_sum_Icc z (F l) e z.order
    ((2 * e + listWeight l - c) / 2) (fun a ha => HahnSeries.coeff_eq_zero_of_lt_order ha)
    (fun a ha => hc _ _ (by omega)), Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem IsBoundedFormal.zero :
    IsBoundedFormal (0 : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) :=
  ⟨Submodule.zero_mem _, 0, fun _ _ _ => rfl⟩

theorem IsBoundedFormal.add (hF : IsBoundedFormal F) (hG : IsBoundedFormal G) :
    IsBoundedFormal (F + G) := by
  obtain ⟨hF, c, hc⟩ := hF
  obtain ⟨hG, c', hc'⟩ := hG
  exact ⟨Submodule.add_mem _ hF hG, _, VanishesBelow.add hc hc'⟩

theorem IsBoundedFormal.series_smul (hF : IsBoundedFormal F) (z : LaurentSeries ℂ) :
    IsBoundedFormal (z • F) := by
  obtain ⟨hF, c, hc⟩ := hF
  exact ⟨Submodule.smul_mem _ z hF, _, VanishesBelow.series_smul hc z⟩

variable [T2Space N] [CompactSpace N] {L : OperatorCoefficients n N ι}
  (oN : Manifold.Orientation (𝓡 n) N)

/-- A substituted value is additive in the functional. -/
theorem substitutedValue_add (inA : Bool) (J : List ι) {k : ℕ}
    (L : (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    substitutedValue oN inA J L S q (F + G) rest =
      substitutedValue oN inA J L S q F rest + substitutedValue oN inA J L S q G rest := by
  simp only [substitutedValue]
  split_ifs
  · rfl
  · simp
  · exact smul_add _ _ _

/-- A substituted value commutes with multiplication by a Laurent series. -/
theorem substitutedValue_series_smul (inA : Bool) (J : List ι) {k : ℕ} (z : LaurentSeries ℂ)
    (L : (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    substitutedValue oN inA J L S q (z • F) rest =
      z * substitutedValue oN inA J L S q F rest := by
  simp only [substitutedValue]
  split_ifs
  · rfl
  · simp
  · rw [Pi.smul_apply, smul_eq_mul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul,
      mul_left_comm]

/-- The sum of the terms at a set of positions may be taken over the finite set that holds
them. -/
theorem finsum_operatorTerm_eq_sum (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ)
    (inA : Bool) (A : Finset (Fin l.length)) (R : Finset (List ι × ℤ))
    (h : ∀ Je ∉ R, ∀ b, operatorTerm oN L F l e inA A Je b = 0) :
    ∑ᶠ Je : List ι × ℤ, ((operatorSign l inA A Je.1 : ℤ) : ℂ) *
        (operatorTerm oN L F l e inA A Je true +
          Complex.I * operatorTerm oN L F l e inA A Je false) =
      ∑ Je ∈ R, ((operatorSign l inA A Je.1 : ℤ) : ℂ) *
        (operatorTerm oN L F l e inA A Je true +
          Complex.I * operatorTerm oN L F l e inA A Je false) :=
  finsum_eq_finsetSum_of_support_subset _ fun Je hJe => by
    by_contra hR
    exact hJe (by simp [h Je hR])

/-- The operator of a generator is additive on functionals of bounded order. -/
theorem seriesOperator_add (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hG : G ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c c' : ℤ} (hc : VanishesBelow F c) (hc' : VanishesBelow G c')
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    seriesOperator oN L (F + G) l e = seriesOperator oN L F l e + seriesOperator oN L G l e := by
  simp only [seriesOperator_eq_sum_terms, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A hA => ?_
  have hf := finite_operatorTerm oN hL hF hc l e inA A (Finset.mem_filter.1 hA).2
  have hg := finite_operatorTerm oN hL hG hc' l e inA A (Finset.mem_filter.1 hA).2
  have h0 : ∀ Je ∉ hf.toFinset ∪ hg.toFinset, ∀ b, operatorTerm oN L F l e inA A Je b = 0 ∧
      operatorTerm oN L G l e inA A Je b = 0 := fun Je hJe b => by
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_exists,
      not_and, ne_eq, not_not] at hJe
    exact ⟨hJe.1 e le_rfl b, hJe.2 e le_rfl b⟩
  have hadd : ∀ Je b, operatorTerm oN L (F + G) l e inA A Je b =
      operatorTerm oN L F l e inA A Je b + operatorTerm oN L G l e inA A Je b := fun Je b => by
    rw [operatorTerm, substitutedValue_add, HahnSeries.coeff_add]
    rfl
  rw [finsum_operatorTerm_eq_sum oN l e inA A _ fun Je hJe b => (h0 Je hJe b).1,
    finsum_operatorTerm_eq_sum oN l e inA A _ fun Je hJe b => (h0 Je hJe b).2,
    finsum_operatorTerm_eq_sum oN l e inA A (hf.toFinset ∪ hg.toFinset) fun Je hJe b => by
      rw [hadd, (h0 Je hJe b).1, (h0 Je hJe b).2, add_zero],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Je _ => by rw [hadd, hadd]; ring

/-- The operator of a generator on a multiple by a Laurent series, as the product of the series. -/
theorem seriesOperator_series_smul (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c) (z : LaurentSeries ℂ)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    seriesOperator oN L (z • F) l e =
      ∑ a ∈ Finset.Icc z.order ((2 * e + listWeight l - c) / 2),
        z.coeff a * seriesOperator oN L F l (e - a) := by
  have hp : ∀ a < z.order, z.coeff a = 0 := fun a ha => HahnSeries.coeff_eq_zero_of_lt_order ha
  simp only [seriesOperator_eq_sum_terms, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun inA _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hA' := (Finset.mem_filter.1 hA).2
  have hf := finite_operatorTerm oN hL hF hc l (e - z.order) inA A hA'
  have h0 : ∀ a, z.order ≤ a → ∀ Je ∉ hf.toFinset, ∀ b,
      operatorTerm oN L F l (e - a) inA A Je b = 0 := fun a ha Je hJe b => by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_exists, not_and, ne_eq,
      not_not] at hJe
    exact hJe (e - a) (by omega) b
  have hz : ∀ Je b, operatorTerm oN L (z • F) l e inA A Je b =
      ∑ a ∈ Finset.Icc z.order ((2 * e + listWeight l - c) / 2),
        z.coeff a * operatorTerm oN L F l (e - a) inA A Je b := fun Je b => by
    have hlow : ∀ a, (2 * e + listWeight l - c) / 2 < a →
        operatorTerm oN L F l (e - a) inA A Je b = 0 := fun a ha => by
      by_cases hne : L inA Je.1 (wordsAt inA l A) Je.2 b = 0
      · exact operatorTerm_eq_zero_of_coefficient oN hF _ _ _ _ _ _ hne
      · have hpos := (((hL inA _).2 Je.1 Je.2 b).2 hne).2.1
        refine (operatorTerm_congr oN (G := 0) l (e - a) inA A hA' Je b fun l' e' h' => ?_).trans
          (by simp [operatorTerm, substitutedValue])
        rw [hc l' e' (by omega)]
        rfl
    rw [operatorTerm, substitutedValue_series_smul, coeff_mul_eq_sum_Icc z _ _ z.order
      ((2 * e + listWeight l - c) / 2) hp fun a ha => by
        rw [show e - Je.2 - a = e - a - Je.2 by ring]
        exact hlow a ha]
    exact Finset.sum_congr rfl fun a _ => by
      rw [show e - Je.2 - a = e - a - Je.2 by ring]
      rfl
  rw [finsum_operatorTerm_eq_sum oN l e inA A hf.toFinset fun Je hJe b => by
    rw [hz]
    exact Finset.sum_eq_zero fun a ha => by
      rw [h0 a (Finset.mem_Icc.1 ha).1 Je hJe b, mul_zero]]
  calc _ = ∑ Je ∈ hf.toFinset, ∑ a ∈ Finset.Icc z.order ((2 * e + listWeight l - c) / 2),
        z.coeff a * (((operatorSign l inA A Je.1 : ℤ) : ℂ) *
          (operatorTerm oN L F l (e - a) inA A Je true +
            Complex.I * operatorTerm oN L F l (e - a) inA A Je false)) :=
        Finset.sum_congr rfl fun Je _ => by
          rw [hz, hz, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a ha => by
        rw [finsum_operatorTerm_eq_sum oN l (e - a) inA A hf.toFinset
          (h0 a (Finset.mem_Icc.1 ha).1), Finset.mul_sum]

end QuantisationTheory.BVBFV
