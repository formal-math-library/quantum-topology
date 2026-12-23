/-
Simple operators keep the degree.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Lowering

/-!
# Simple operators keep the degree

The coefficients of the simple operators that generate changes of data have the degree that makes
the operator of degree zero, so the image of a homogeneous functional is homogeneous.

## Main results

* `QuantisationTheory.BVBFV.seriesOperator_eq_zero_of_hasDegree`: simple operators keep the degree.
-/

open scoped Manifold ContDiff Classical

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  (oN : Manifold.Orientation (𝓡 n) N)
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- **Simple operators keep the degree.** -/
theorem seriesOperator_eq_zero_of_hasDegree {L : OperatorCoefficients n N ι}
    (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) {m : ℤ}
    (hm : HasDegree m F) {l : List (compositeSpace n N ι ρ aPart deg).Point}
    (hl : (compositeSpace n N ι ρ aPart deg).listDegree l ≠ m) (e : ℤ) :
    seriesOperator oN L F l e = 0 := by
  rw [seriesOperator_eq_sum_terms]
  refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A hA =>
    finsum_eq_zero_of_forall_eq_zero fun Je => ?_
  have hA := (Finset.mem_filter.1 hA).2
  have hterm : ∀ b, operatorTerm oN L F l e inA A Je b = 0 := fun b => by
    by_cases hz : L inA Je.1 (wordsAt inA l A) Je.2 b = 0
    · exact operatorTerm_eq_zero_of_coefficient oN hF _ _ _ _ _ _ hz
    have hD := degree_newField inA l A hA Je.1 (((hL inA _).2 Je.1 Je.2 b).2 hz).1
    rw [listDegree_eq_inside_add_others l A, ← hD] at hl
    simp only [operatorTerm, substitutedValue]
    split_ifs with hJ hσ
    · refine (congrArg (fun z : LaurentSeries ℂ => z.coeff (e - Je.2)) (hm _ fun h => hl ?_)).trans
        HahnSeries.coeff_zero
      exact h
    · exact HahnSeries.coeff_zero
    · by_cases hq : coefficientDegree n ι inA Je.1 (wordsAt inA l A) +
          (((List.finRange l.length).filter fun a => a ∈ A).map fun a =>
            (l.get a).1.elim (fun _ => 0) fun c => c.2.2).sum = n
      · rw [hq, not_not.1 hJ] at hl
        rw [hm _ fun h => hl (by simp [compositeDegree, h])]
        simp
      · simp only [Manifold.integral]
        rw [dif_neg (by rwa [finrank_euclideanSpace_fin])]
        simp
  rw [hterm, hterm, mul_zero, add_zero, mul_zero]

end QuantisationTheory.BVBFV
