import Canon.Other.Proofs.FiniteType.Associator.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Counting
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.LowDegree
import Mathlib.Tactic.Module

/-!
# The lowest degrees of associators given as series

An associator has no linear term and its quadratic term is `[A, B] / 24`.

## Main results

* `Canon.FiniteType.IsDrinfeldSeries.quadratic`
-/

namespace Canon.FiniteType

open GradedCompletion HorizontalChordAlgebra

noncomputable section

variable {K : Type*} [CommRing K] [Algebra ℚ K]

omit [Algebra ℚ K] in
theorem component_one_fin_two (Φ : FreeSeries K (Fin 2)) : component 1 Φ =
    FreeSeries.coeff [0] Φ • FreeAlgebra.ι K 0 + FreeSeries.coeff [1] Φ • FreeAlgebra.ι K 1 := by
  rw [FreeSeries.component_eq_sum, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
    Fin.sum_univ_two]
  simp [FreeSeries.wordProd, Equiv.funUnique, uniqueElim]

omit [Algebra ℚ K] in
theorem component_two_fin_two (Φ : FreeSeries K (Fin 2)) : component 2 Φ =
    FreeSeries.coeff [0, 0] Φ • (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0) +
      FreeSeries.coeff [0, 1] Φ • (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1) +
    (FreeSeries.coeff [1, 0] Φ • (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) +
      FreeSeries.coeff [1, 1] Φ • (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 1)) := by
  rw [FreeSeries.component_eq_sum, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, FreeSeries.wordProd, finTwoArrowEquiv, piFinTwoEquiv]

omit [Algebra ℚ K] in
theorem component_zero_onThreeStrands {Φ : FreeSeries K (Fin 2)} (h : FreeSeries.IsGroupLike Φ) :
    component 0 (onThreeStrands Φ) = 1 := by
  rw [component_onThreeStrands, h.1, map_one]

theorem component_expHalf {n : ℕ} (t : gradedCompletion (degree K n))
    (ht : component 0 t = 0) (c : HorizontalChordAlgebra K n)
    (hc : ∀ k, component k t = if k = 1 then c else 0) :
    component 0 (expHalf t ht) = 1 ∧ component 1 (expHalf t ht) = algebraMap ℚ K (1 / 2) • c ∧
      component 2 (expHalf t ht) = algebraMap ℚ K (1 / 8) • (c * c) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [expHalf, GradedCompletion.exp, component_evalSeries, component_one]
  · simp [expHalf, GradedCompletion.exp, component_evalSeries, Finset.sum_range_succ,
      component_one, hc]
  · simp [expHalf, GradedCompletion.exp, component_evalSeries, Finset.sum_range_succ,
      component_one, pow_two, component_mul, Finset.Nat.sum_antidiagonal_succ, hc, smul_smul]
    norm_num

/-- The quadratic part of a series at two elements of an algebra. -/
def quadraticAt {A : Type*} [Ring A] [Algebra K A] (Φ : FreeSeries K (Fin 2)) (x y : A) : A :=
  FreeSeries.coeff [0, 0] Φ • (x * x) + FreeSeries.coeff [0, 1] Φ • (x * y) +
    (FreeSeries.coeff [1, 0] Φ • (y * x) + FreeSeries.coeff [1, 1] Φ • (y * y))

omit [Algebra ℚ K] in
theorem toFree_component_two (Φ : FreeSeries K (Fin 2)) :
    toFree (component 2 (onThreeStrands Φ)) = quadraticAt Φ
      (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) := by
  simp [component_onThreeStrands, component_two_fin_two, quadraticAt, freeFamily]

omit [Algebra ℚ K] in
theorem toFree_component_two_strandMap (Φ : FreeSeries K (Fin 2)) (f : Fin 3 → Option (Fin 3))
    (x y : FreeAlgebra K (Fin 2)) (hx : toFree (blockChord f 0 1) = x)
    (hy : toFree (blockChord f 1 2) = y) :
    toFree (component 2 (strandMapSeries f (onThreeStrands Φ))) = quadraticAt Φ x y := by
  simp [strandMapSeries, component_onThreeStrands, component_two_fin_two, quadraticAt, hx, hy]

/-- Every associator has quadratic term `[A, B] / 24`. -/
theorem IsDrinfeldSeries.quadratic {Φ : FreeSeries K (Fin 2)} (h : IsDrinfeldSeries Φ) :
    FreeSeries.coeff [0, 1] Φ = algebraMap ℚ K (1 / 24) ∧
      FreeSeries.coeff [1, 0] Φ = -algebraMap ℚ K (1 / 24) := by
  obtain ⟨hA, hB⟩ := IsDrinfeldSeries.linear_eq_zero h
  have h0 := component_zero_onThreeStrands h.isGroupLike
  have h1 : component 1 (onThreeStrands Φ) = 0 := by
    rw [component_onThreeStrands, component_one_fin_two, hA, hB, zero_smul, zero_smul, add_zero,
      map_zero]
  have hm : ∀ f : Fin 3 → Option (Fin 3),
      component 0 (strandMapSeries f (onThreeStrands Φ)) = 1 ∧
        component 1 (strandMapSeries f (onThreeStrands Φ)) = 0 := fun f => by
    simp [strandMapSeries, component_map, h0, h1]
  let a : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
  let b : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
  have m321 := toFree_component_two_strandMap Φ ![some 2, some 1, some 0] b a
    (by simp [blockChord, Finset.sum_filter, Fin.sum_univ_three, freeFamily, b])
    (by simp [blockChord, Finset.sum_filter, Fin.sum_univ_three, freeFamily, a])
  have m231 := toFree_component_two_strandMap Φ ![some 2, some 0, some 1] b (-a - b)
    (by simp [blockChord, Finset.sum_filter, Fin.sum_univ_three, freeFamily, b])
    (by simp [blockChord, Finset.sum_filter, Fin.sum_univ_three, freeFamily, a, b])
  have m213 := toFree_component_two_strandMap Φ ![some 1, some 0, some 2] a (-a - b)
    (by simp [blockChord, Finset.sum_filter, Fin.sum_univ_three, freeFamily, a])
    (by simp [blockChord, Finset.sum_filter, Fin.sum_univ_three, freeFamily, a, b])
  have hs := congrArg (fun x => toFree (component 2 x)) h.skew
  simp only [component_two_mul_eq_add h0 (hm _).1, h1, zero_mul, add_zero, component_one] at hs
  rw [map_add, toFree_component_two, m321] at hs
  have e02 := component_expHalf (K := K) (chordSeries (0 : Fin 3) 2) (by simp [chordSeries])
    (chord 0 2) (fun k => by simp [chordSeries])
  have e01 := component_expHalf (K := K) (chordSeries (0 : Fin 3) 1) (by simp [chordSeries])
    (chord 0 1) (fun k => by simp [chordSeries])
  have esum := component_expHalf (K := K) (chordSeries (0 : Fin 3) 1 + chordSeries 0 2)
    (by simp [chordSeries]) (chord 0 1 + chord 0 2) (fun k => by
      simp [chordSeries]; split_ifs <;> simp)
  have hh := congrArg (fun x => toFree (component 2 x)) h.hexagon
  dsimp only [hexagonLeft, hexagonRight] at hh
  simp only [component_two_mul_eq_add (component_zero_mul_eq_one (hm _).1 esum.1) h0,
    component_two_mul_eq_add (hm _).1 esum.1, component_two_mul_eq_add
        (component_zero_mul_eq_one e02.1 (hm _).1) e01.1,
    component_two_mul_eq_add e02.1 (hm _).1, component_one_mul_eq_add (hm _).1 esum.1,
    component_one_mul_eq_add e02.1 (hm _).1, h1, (hm _).2, esum.2.1, esum.2.2, e01.2.1, e01.2.2,
    e02.2.1, e02.2.2, mul_zero, zero_mul, add_zero, zero_add, map_add, map_mul, map_smul,
    toFree_component_two, m231, m213, toFree_chord] at hh
  have h8 : algebraMap ℚ K (1 / 8) = algebraMap ℚ K (1 / 24) * 3 := by
    rw [← map_ofNat (algebraMap ℚ K) 3, ← map_mul]; norm_num
  have h4 : algebraMap ℚ K (1 / 2) * algebraMap ℚ K (1 / 2) = algebraMap ℚ K (1 / 24) * 6 := by
    rw [← map_ofNat (algebraMap ℚ K) 6, ← map_mul, ← map_mul]; norm_num
  have h3 : algebraMap ℚ K (1 / 3) * 3 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 3, ← map_mul]; norm_num
  rw [h8] at hh
  simp only [smul_mul_smul_comm, h4] at hh
  simp [freeFamily, quadraticAt, a, b, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    smul_sub,
    smul_add] at hs hh
  have sAB := congrArg (wordCoeff [0, 1]) hs
  have hAB := congrArg (wordCoeff [0, 1]) hh
  simp [wordCoeff_mul] at sAB hAB
  have r : FreeSeries.coeff [0, 1] Φ = algebraMap ℚ K (1 / 24) := by
    simp only [one_div] at *
    linear_combination algebraMap ℚ K 3⁻¹ * hAB + algebraMap ℚ K 3⁻¹ * sAB -
      (FreeSeries.coeff [0, 1] Φ - algebraMap ℚ K 24⁻¹) * h3
  exact ⟨r, by linear_combination sAB - r⟩

end

end Canon.FiniteType
