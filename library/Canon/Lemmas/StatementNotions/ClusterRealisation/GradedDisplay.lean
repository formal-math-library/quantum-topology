import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRDisplay
import Canon.Lemmas.StatementNotions.ClusterRealisation.GradedFactorisation

/-!
# The quasi R-matrix in the order of the rows, along any grading

In the completion of `D_n ⊗ D_n` along any grading in which the terms of the `E i` in the first
factor and those of the `F i` in the second have positive degree, the product of the quantum
dilogarithms of the `-E_α ⊗ F_α` is the product over the pairs of terms in the order of the rows,
and the product with one factor for each generator and term.

## Main results

* `StatementNotions.ClusterRealisation.rootVectorProduct_eq_rows`: the product over pairs of terms.
* `StatementNotions.ClusterRealisation.rootVectorProduct_eq_rows_sum`: one factor for each generator
  and term.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation Cluster Skein QuantumGroup.TypeAStraightening
  QuasiRFactorisation TensorProduct

variable {n : ℕ} {φ : (DiscVertex n ⊕ DiscVertex n → ℤ) →+ ℤ}

/-- The pairs of a row have positive degree. -/
theorem IsPositiveGrading.rowExponents_pos (hφ : IsPositiveGrading φ) {p : Fin n × ℕ}
    (hp : 1 ≤ p.2 ∧ p.2 ≤ 2 * (p.1.rev : ℕ) + 2) {c : DiscVertex n ⊕ DiscVertex n → ℤ}
    (hc : c ∈ rowExponents p) : 0 < φ c := by
  simp only [rowExponents, List.mem_map, List.mem_range'_1] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  exact hφ.pair_pos _ _ (by omega) hp

variable {k : Type*} [Field k] {v : kˣ}

/-- The quantum dilogarithms along the pairs of terms, in the order of the rows. -/
theorem pairExponents_eq_rows (hφ : IsPositiveGrading φ) :
    ((pairExponents n).map (hahnDilog (k := k) v (quiverForm (doubleMatrix n)) φ)).prod =
      ((rowPairs n).map fun p =>
        ((rowExponents p).map (hahnDilog v (quiverForm (doubleMatrix n)) φ)).prod).prod := by
  have hpair : pairExponents n = ((pathWord n).map nodePair).flatMap rowExponents := by
    rw [pairExponents, List.flatMap_map]
    exact List.flatMap_congr fun p _ => by simp [rowExponents, nodePair]
  rw [hpair, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  have hmem : ∀ {p : Fin n × ℕ}, p ∈ (pathWord n).map nodePair ↔
      1 ≤ p.2 ∧ p.2 ≤ 2 * (p.1.rev : ℕ) + 2 := by
    intro p
    constructor
    · intro hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      rw [mem_pathWord] at hx
      simpa [nodePair] using hx
    · intro hp
      exact List.mem_map.2 ⟨nodePair p, mem_pathWord.2 hp, by simp [nodePair]⟩
  refine list_prod_map_eq_of_reorder _ ?_
    (R := fun a b => Precedes (nodePair a) (nodePair b)) ?_
    (pairwise_rowPairs.imp fun h => h.1) fun a ha b hb h₁ h₂ => ?_
  · refine (List.perm_ext_iff_of_nodup ?_ (pairwise_rowPairs.imp fun h => h.2)).2 fun p => by
      rw [hmem, mem_rowPairs]
    refine List.pairwise_map.2 (pairwise_pathWord.imp fun {p p'} h e => ?_)
    simp only [nodePair, Prod.mk.injEq, Fin.rev_inj] at e
    exact absurd (h.1 e.1) (by omega)
  · exact List.pairwise_map.2 (pairwise_pathWord.imp fun h => by simpa [nodePair] using h)
  · have far := far_of_opposite h₁ h₂
    rw [hmem] at ha hb
    refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    refine commute_hahnDilog form_doubleMatrix_swap (hφ.rowExponents_pos ha hc)
      (hφ.rowExponents_pos hb hd) ?_
    simp only [rowExponents, List.mem_map, List.mem_range'_1] at hc hd
    obtain ⟨j, hj, rfl⟩ := hc
    obtain ⟨j', hj', rfl⟩ := hd
    obtain ⟨A, rfl⟩ : ∃ A, j = A + 1 := ⟨j - 1, by omega⟩
    obtain ⟨A', rfl⟩ : ∃ A', j' = A' + 1 := ⟨j' - 1, by omega⟩
    obtain ⟨B, hB⟩ : ∃ B, a.2 = B + 1 := ⟨a.2 - 1, by omega⟩
    obtain ⟨B', hB'⟩ : ∃ B', b.2 = B' + 1 := ⟨b.2 - 1, by omega⟩
    rw [form_doubleMatrix, hB, hB', form_pathExponent_far false a.1 b.1 far (by omega) (by omega),
      form_pathExponent_far true a.1.rev b.1.rev (by simp only [Fin.val_rev]; omega)
        (by omega) (by omega), add_zero]

/-- The product of monomials of the two factors. -/
theorem firstFactor_mul_secondFactor_e (a b : DiscVertex n → ℤ) :
    firstFactor v (QuantumTorus.e v _ a) * secondFactor v (QuantumTorus.e v _ b) =
      QuantumTorus.e v _ (Sum.elim a b) := by
  rw [firstFactor, secondFactor, QuantumTorus.map_e, QuantumTorus.map_e, QuantumTorus.e_mul_e,
    show quiverForm (doubleMatrix n) (firstExponent n a) (secondExponent n b) = 0 from by
      show quiverForm (doubleMatrix n) (Sum.elim _ 0) (Sum.elim 0 _) = 0
      rw [form_doubleMatrix]; simp,
    zpow_zero, Units.val_one, one_smul]
  congr 1
  ext (x | x) <;> simp [firstExponent, secondExponent]

/-- The factor of a generator and a partial product is the product of those of the pairs. -/
theorem dilogSeries_pathImage_mul_term (hφ : IsPositiveGrading φ) (hq : IsGeneric ((v : k) ^ 2))
    {p : Fin n × ℕ} (hp : 1 ≤ p.2 ∧ p.2 ≤ 2 * (p.1.rev : ℕ) + 2) :
    dilogSeries v (v ^ 2) (torusToHahn v (quiverForm (doubleMatrix n)) φ
        (firstFactor v (pathImage v false p.1) *
          secondFactor v (QuantumTorus.e v _ (pathExponent true p.1.rev p.2)))) =
      ((rowExponents p).map (hahnDilog v (quiverForm (doubleMatrix n)) φ)).prod := by
  set g := gradedMonomial (k := k) v (quiverForm (doubleMatrix n)) φ with hg
  have hpos := fun c (hc : c ∈ rowExponents p) => hφ.rowExponents_pos hp hc
  have hmem : ∀ {i}, 1 ≤ i → i ≤ 2 * (p.1 : ℕ) + 2 →
      Sum.elim (pathExponent false p.1 i) (pathExponent true p.1.rev p.2) ∈ rowExponents p :=
    fun {i} h1 h2 => by
      simp only [rowExponents, List.mem_map, List.mem_range'_1]
      exact ⟨i, by omega, rfl⟩
  have hsum : torusToHahn v (quiverForm (doubleMatrix n)) φ (firstFactor v (pathImage v false p.1) *
      secondFactor v (QuantumTorus.e v _ (pathExponent true p.1.rev p.2))) =
      HahnSeries.ofPowerSeries ℤ _ ((rowExponents p).map g).sum := by
    rw [map_list_sum, List.map_map, pathImage, map_sum, Finset.sum_mul, map_sum,
      rowExponents, List.map_map, ← List.sum_toFinset _ List.nodup_range']
    refine Finset.sum_congr (Finset.ext fun j => by simp; omega) fun j hj => ?_
    have hj' : Sum.elim (pathExponent false p.1 j) (pathExponent true p.1.rev p.2) ∈
        rowExponents p := by
      simp at hj
      exact hmem (by omega) (by omega)
    simp only [Function.comp_apply, hg]
    rw [firstFactor_mul_secondFactor_e, ofPowerSeries_gradedMonomial (hpos _ hj').le, torusToHahn_e]
  have h0 : ∀ u ∈ (rowExponents p).map g, PowerSeries.constantCoeff u = 0 := by
    intro u hu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hu
    exact constantCoeff_gradedMonomial (hpos c hc)
  have hcomm : ((rowExponents p).map g).Pairwise fun u u' =>
      u' * u = ((v : k) ^ 2) ^ 2 • (u * u') := by
    rw [List.pairwise_map, rowExponents, List.pairwise_map]
    refine (List.pairwise_lt_range' (s := 1)).imp_of_mem fun {j j'} hj hj' h => ?_
    rw [List.mem_range'_1] at hj hj'
    obtain ⟨A, rfl⟩ : ∃ A, j = A + 1 := ⟨j - 1, by omega⟩
    obtain ⟨A', rfl⟩ : ∃ A', j' = A' + 1 := ⟨j' - 1, by omega⟩
    have hform : quiverForm (doubleMatrix n)
        (Sum.elim (pathExponent false p.1 (A' + 1)) (pathExponent true p.1.rev p.2))
        (Sum.elim (pathExponent false p.1 (A + 1)) (pathExponent true p.1.rev p.2)) = 2 := by
      rw [form_doubleMatrix, form_discMatrix_swap (pathExponent false p.1 (A + 1)),
        form_pathExponent_self false p.1 (by omega) (by omega)]
      have := form_discMatrix_swap (pathExponent true p.1.rev p.2) (pathExponent true p.1.rev p.2)
      omega
    rw [hg, gradedMonomial_comm form_doubleMatrix_swap (hpos _ (hmem (by omega) (by omega)))
      (hpos _ (hmem (by omega) (by omega))), hform]
    simp [zpow_ofNat, ← pow_mul]
  rw [hsum, dilogSeries_ofPowerSeries hq
      (by rw [map_list_sum]; exact List.sum_eq_zero (by simpa using h0)),
    dilog_list_sum hq.pow_ne_one h0 hcomm, map_list_prod, List.map_map, List.map_map]
  rfl

variable {c d : k} {ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n}

/-- **The quasi R-matrix as a product over pairs of terms, in the order of the rows.** -/
theorem rootVectorProduct_eq_rows (hφ : IsPositiveGrading φ) (hq : IsGeneric ((v : k) ^ 2))
    (hcd : c * d = -1) (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = d • pathImage v true i.rev) :
    ((normalOrdering n).map fun r => dilogSeries v (v ^ 2)
      (torusToHahn v (quiverForm (doubleMatrix n)) φ (tensorEmbedding v ι
        (-(intervalRootVectorE (v ^ 2) (BorelDouble.E k (v ^ 2) n) r.1 r.2 ⊗ₜ[k]
          intervalRootVectorF (v ^ 2) (BorelDouble.F k (v ^ 2) n) r.1 r.2))))).prod =
      ((rowPairs n).map fun p => ((rowExponents p).map fun c => dilogSeries v (v ^ 2)
        (torusToHahn v (quiverForm (doubleMatrix n)) φ (QuantumTorus.e v _ c))).prod).prod := by
  rw [rootVectorProduct_eq_prod hφ hq hcd hι, pairExponents_eq_rows hφ]
  exact congrArg List.prod (List.map_congr_left fun p hp => congrArg List.prod
    (List.map_congr_left fun c hc => (dilogSeries_torusToHahn_e hq
      (hφ.rowExponents_pos (mem_rowPairs.1 hp) hc)).symm))

/-- **The quasi R-matrix with one factor for each generator and term, in the order of the rows.** -/
theorem rootVectorProduct_eq_rows_sum (hφ : IsPositiveGrading φ) (hq : IsGeneric ((v : k) ^ 2))
    (hcd : c * d = -1) (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = d • pathImage v true i.rev) :
    ((normalOrdering n).map fun r => dilogSeries v (v ^ 2)
      (torusToHahn v (quiverForm (doubleMatrix n)) φ (tensorEmbedding v ι
        (-(intervalRootVectorE (v ^ 2) (BorelDouble.E k (v ^ 2) n) r.1 r.2 ⊗ₜ[k]
          intervalRootVectorF (v ^ 2) (BorelDouble.F k (v ^ 2) n) r.1 r.2))))).prod =
      ((rowPairs n).map fun p => dilogSeries v (v ^ 2)
        (torusToHahn v (quiverForm (doubleMatrix n)) φ (firstFactor v (pathImage v false p.1) *
          secondFactor v (QuantumTorus.e v _ (pathExponent true p.1.rev p.2))))).prod := by
  rw [rootVectorProduct_eq_prod hφ hq hcd hι, pairExponents_eq_rows hφ]
  exact congrArg List.prod (List.map_congr_left fun p hp =>
    (dilogSeries_pathImage_mul_term hφ hq (mem_rowPairs.1 hp)).symm)

end StatementNotions.ClusterRealisation
