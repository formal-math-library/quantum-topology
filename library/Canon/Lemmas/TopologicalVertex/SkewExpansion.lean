/-
Skew Schur functions as combinations of Schur functions with Littlewood–Richardson coefficients.
-/
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson
import Canon.Lemmas.Young.Covers
import Canon.SymmetricFunction.LittlewoodRichardson
import Canon.SymmetricFunction.Skew

/-!
# Skew Schur functions and Littlewood–Richardson coefficients

* `TopologicalVertex.skewSchur_eq_finsum_lrCoeff`: `s_(μ/η) = ∑ c^μ_(ηα) s_α`.
* `TopologicalVertex.finite_setOf_card_le`: finitely many diagrams have at most `m` boxes.
-/

noncomputable section

open Finset SymmetricFunction

namespace TopologicalVertex

/-- A product of two Schur functions is the combination of the Schur functions with its
coordinates in their basis. -/
theorem schur_mul_schur_eq_repr (R : Type*) [CommRing R] (b α : YoungDiagram) :
    schur R b * schur R α =
      ((schurBasis R).repr (schur R b * schur R α)).sum fun μ r => r • schur R μ := by
  simpa [Finsupp.linearCombination_apply] using
    ((schurBasis R).linearCombination_repr (schur R b * schur R α)).symm

/-- A non-zero Littlewood–Richardson coefficient has matching sizes. -/
theorem card_add_card_of_lrCoeff_ne_zero {b α a : YoungDiagram} (h : lrCoeff b α a ≠ 0) :
    b.card + α.card = a.card := by
  rw [lrCoeff] at h
  exact card_add_card_eq_of_coeff_ne_zero a b α _ (schur_mul_schur_eq_repr ℤ b α) h

/-- Finitely many diagrams have at most `m` boxes. -/
theorem finite_setOf_card_le (m : ℕ) : {μ : YoungDiagram | μ.card ≤ m}.Finite :=
  ((Finset.range (m + 1)).finite_toSet.biUnion fun k _ => YoungDiagram.finite_setOf_card k).subset
    fun μ hμ => Set.mem_biUnion (x := μ.card) (Finset.mem_range.2 (Nat.lt_succ_of_le hμ)) rfl

/-- The coefficients `c^μ_(ηα)` of given `μ` and `η` have finite support. -/
theorem finite_support_lrCoeff (μ η : YoungDiagram) :
    (Function.support fun α => lrCoeff η α μ).Finite :=
  (finite_setOf_card_le μ.card).subset fun α hα => by
    have hne : lrCoeff η α μ ≠ 0 := fun h0 => hα h0
    have := card_add_card_of_lrCoeff_ne_zero (b := η) (α := α) (a := μ) hne
    simp only [Set.mem_ofPred_eq]
    omega

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A skew determinant with a row of `η` longer than that of `μ` vanishes. -/
theorem det_complete_skew_eq_zero (μ η : YoungDiagram) {k : Fin n}
    (hk : μ.rowLen k < η.rowLen k) :
    Matrix.det (Matrix.of fun i j : Fin n => complete R
      ((μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ))) = 0 := by
  classical
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨j, hj, hσj⟩ : ∃ j : Fin n, j ≤ k ∧ k ≤ σ j := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.Iic k).map σ.toEmbedding ⊆ Finset.Iio k := fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_Iio.2 (hall j (Finset.mem_Iic.1 hj))
    have := Finset.card_le_card hsub
    simp [Fin.card_Iic, Fin.card_Iio] at this
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) ?_)
  have h1 := μ.rowLen_anti (k : ℕ) (σ j : ℕ) hσj
  have h2 := η.rowLen_anti (j : ℕ) (k : ℕ) hj
  have hj' : (j : ℕ) ≤ k := hj
  have hσ' : (k : ℕ) ≤ (σ j : ℕ) := hσj
  rw [Matrix.of_apply, complete, if_pos (by omega)]

/-- **A skew Schur function over the integers is the combination of the Schur functions with the
Littlewood–Richardson coefficients.** -/
theorem skewSchur_int_eq_finsum_lrCoeff (μ η : YoungDiagram) :
    skewSchur ℤ μ η = ∑ᶠ α, lrCoeff η α μ • schur ℤ α := by
  rw [skewSchur]
  by_cases h : η ≤ μ
  · have hη : η.colLen 0 ≤ μ.colLen 0 := by
      by_contra hlt
      exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.1
        (h (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hlt))))
    rw [if_pos h]
    refine (det_complete_skew_eq_finsum μ η le_rfl hη _ (schur_mul_schur_eq_repr ℤ η)).trans
      (finsum_congr fun α => ?_)
    rw [lrCoeff, zsmul_eq_mul]
  · rw [if_neg h]
    obtain ⟨c, hcη, hcμ⟩ : ∃ c : ℕ × ℕ, c ∈ η ∧ c ∉ μ := by
      by_contra hall
      push Not at hall
      exact h hall
    have hc : c.1 < max (μ.colLen 0) (η.colLen 0) := lt_of_lt_of_le
      (YoungDiagram.mem_iff_lt_colLen.1 (η.up_left_mem le_rfl (Nat.zero_le _) hcη))
      (le_max_right _ _)
    have hrow : μ.rowLen c.1 < η.rowLen c.1 := lt_of_le_of_lt
      (not_lt.1 fun h' => hcμ (YoungDiagram.mem_iff_lt_rowLen.2 h'))
      (YoungDiagram.mem_iff_lt_rowLen.1 hcη)
    refine ((det_complete_skew_eq_zero μ η (k := ⟨c.1, hc⟩) hrow).symm.trans
      (det_complete_skew_eq_finsum μ η (le_max_left _ _) (le_max_right _ _) _
        (schur_mul_schur_eq_repr ℤ η))).trans (finsum_congr fun α => ?_)
    rw [lrCoeff, zsmul_eq_mul]

/-- The change of coefficients carries complete functions to complete functions. -/
theorem map_intCast_complete (k : ℤ) :
    MvPolynomial.map (Int.castRingHom R) (complete ℤ k) = complete R k := by
  simp only [complete, apply_ite (MvPolynomial.map (Int.castRingHom R)), map_zero, map_one,
    MvPolynomial.map_X]

/-- The change of coefficients carries Schur functions to Schur functions. -/
theorem map_intCast_schur (μ : YoungDiagram) :
    MvPolynomial.map (Int.castRingHom R) (schur ℤ μ) = schur R μ := by
  rw [schur, schur, RingHom.map_det]
  congr 1
  ext1 i j
  exact map_intCast_complete _

/-- The change of coefficients carries skew Schur functions to skew Schur functions. -/
theorem map_intCast_skewSchur (μ η : YoungDiagram) :
    MvPolynomial.map (Int.castRingHom R) (skewSchur ℤ μ η) = skewSchur R μ η := by
  rw [skewSchur, skewSchur]
  split_ifs
  · rw [RingHom.map_det]
    congr 1
    ext1 i j
    exact map_intCast_complete _
  · rw [map_zero]

/-- **`s_(μ/η) = ∑ c^μ_(ηα) s_α`**, over any commutative ring. -/
theorem skewSchur_eq_finsum_lrCoeff (μ η : YoungDiagram) :
    skewSchur R μ η = ∑ᶠ α, lrCoeff η α μ • schur R α := by
  have hfin : (Function.support fun α => lrCoeff η α μ • schur ℤ α).Finite :=
    (finite_support_lrCoeff μ η).subset fun α hα h0 => hα (by
      simp only at h0 ⊢
      rw [h0, zero_smul])
  rw [← map_intCast_skewSchur, skewSchur_int_eq_finsum_lrCoeff, map_finsum _ hfin]
  exact finsum_congr fun α => by rw [map_zsmul, map_intCast_schur]

end TopologicalVertex
