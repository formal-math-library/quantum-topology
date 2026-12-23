import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnMap
import Canon.Lemmas.QuantumGroup.ClusterRealisation.MutationStep
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRTwistOrder

/-!
# The factorisation of the quasi R-matrix along any grading

The product of the quantum dilogarithms of the `-E_α ⊗ F_α` over the positive roots may be formed in
the completion of `D_n ⊗ D_n` along any grading of exponents in which the terms of the `E i` in the
first factor and those of the `F i` in the second have positive degree.  In each of them it is the
product of the quantum dilogarithms of the pairs of terms, and after the flip of the tensor factors
it is the product along the half twist.

## Main definitions

* `StatementNotions.ClusterRealisation.IsPositiveGrading`: such a grading.

## Main results

* `StatementNotions.ClusterRealisation.rootVectorProduct_eq_prod`: the product over pairs of terms.
* `StatementNotions.ClusterRealisation.hahnMap_flip_rootVectorProduct`: the flipped product, in the
  order of the half twist.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation Cluster Skein QuantumGroup.TypeAStraightening
  QuasiRFactorisation TensorProduct

variable {n : ℕ}

/-- A grading of the exponents of `D_n ⊗ D_n` in which the proper partial products of the
`V`-paths of the first factor and those of the `Λ`-paths of the second have positive degree. -/
structure IsPositiveGrading (φ : (DiscVertex n ⊕ DiscVertex n → ℤ) →+ ℤ) : Prop where
  /-- The partial products of the `V`-paths in the first factor. -/
  left_pos : ∀ (i : Fin n) (j : ℕ), 1 ≤ j → j ≤ 2 * (i : ℕ) + 2 →
    0 < φ (Sum.elim (pathExponent false i j) 0)
  /-- The partial products of the `Λ`-paths in the second factor. -/
  right_pos : ∀ (i : Fin n) (j : ℕ), 1 ≤ j → j ≤ 2 * (i : ℕ) + 2 →
    0 < φ (Sum.elim 0 (pathExponent true i j))

variable {φ ψ : (DiscVertex n ⊕ DiscVertex n → ℤ) →+ ℤ}

/-- The pairs of partial products have positive degree. -/
theorem IsPositiveGrading.pair_pos (hφ : IsPositiveGrading φ) (i i' : Fin n) {j j' : ℕ}
    (hj : 1 ≤ j ∧ j ≤ 2 * (i : ℕ) + 2) (hj' : 1 ≤ j' ∧ j' ≤ 2 * (i' : ℕ) + 2) :
    0 < φ (Sum.elim (pathExponent false i j) (pathExponent true i' j')) := by
  have h : Sum.elim (pathExponent false i j) (pathExponent true i' j') =
      Sum.elim (pathExponent false i j) (0 : DiscVertex n → ℤ) +
        Sum.elim (0 : DiscVertex n → ℤ) (pathExponent true i' j') := by
    ext (x | x) <;> simp
  rw [h, map_add]
  exact add_pos (hφ.left_pos i j hj.1 hj.2) (hφ.right_pos i' j' hj'.1 hj'.2)

/-- The exchanged pairs have positive degree. -/
theorem IsPositiveGrading.tripleExponent_pos (hφ : IsPositiveGrading φ)
    (hψ : ∀ a, ψ (swapExponent n a) = φ a) {t : PairIndex n} (ht : IsPairIndex t) :
    0 < ψ (tripleExponent t) := by
  have h : tripleExponent t = swapExponent n
      (Sum.elim (pathExponent false t.1.1.rev t.2) (pathExponent true t.1.1 t.1.2)) := by
    ext (x | x) <;> rfl
  rw [h, hψ]
  exact hφ.pair_pos _ _ ht.2 ht.1

/-- The word of the `V`-partial products is a word of exponents for the grading. -/
theorem IsPositiveGrading.isExponentWord_eWord (hφ : IsPositiveGrading φ) :
    IsExponentWord (quiverForm (doubleMatrix n)) φ n (eWord n) where
  lt := QuantumGroup.ClusterRealisation.isExponentWord_eWord.lt
  pairwise := QuantumGroup.ClusterRealisation.isExponentWord_eWord.pairwise
  pos p hp := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    rw [mem_pathWord] at hx
    exact hφ.left_pos x.1 x.2 hx.1 hx.2

/-- The word of the `Λ`-partial products is a word of exponents for the grading. -/
theorem IsPositiveGrading.isExponentWord_fWord (hφ : IsPositiveGrading φ) :
    IsExponentWord (quiverForm (doubleMatrix n)) φ n (fWord n) where
  lt := QuantumGroup.ClusterRealisation.isExponentWord_fWord.lt
  pairwise := QuantumGroup.ClusterRealisation.isExponentWord_fWord.pairwise
  pos p hp := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    rw [mem_pathWord] at hx
    exact hφ.right_pos x.1 x.2 hx.1 hx.2

variable {k : Type*} [Field k] {v : kˣ}

/-- The quantum dilogarithm of a monomial of positive degree. -/
theorem dilogSeries_torusToHahn_e (hq : IsGeneric ((v : k) ^ 2))
    {c : DiscVertex n ⊕ DiscVertex n → ℤ} (hc : 0 < φ c) :
    dilogSeries v (v ^ 2) (torusToHahn v (quiverForm (doubleMatrix n)) φ (QuantumTorus.e v _ c)) =
      hahnDilog v (quiverForm (doubleMatrix n)) φ c := by
  rw [torusToHahn_e, ← ofPowerSeries_gradedMonomial hc.le,
    dilogSeries_ofPowerSeries hq (constantCoeff_gradedMonomial hc)]
  rfl

/-- The argument of a factor of the quasi R-matrix is that of the factor of the two words. -/
theorem IsPositiveGrading.rootArgument_eq (hφ : IsPositiveGrading φ) (hq : IsGeneric ((v : k) ^ 2))
    (i j : Fin n) {d : ℕ} (hd : (i : ℕ) + d = j) :
    torusToHahn v (quiverForm (doubleMatrix n)) φ
        (-(firstFactor v (intervalRootVectorE (v ^ 2) (pathImage v false) i j) *
          secondFactor v (intervalRootVectorF (v ^ 2) (fun l => -pathImage v true l.rev) i j))) =
      HahnSeries.ofPowerSeries ℤ _
        (-(rootVec ((v : k) ^ 2)
            (exponentFamily v (quiverForm (doubleMatrix n)) φ (eWord n)) i d *
          lowerRootVector ((v : k) ^ 2)
            (fun l => -exponentFamily v (quiverForm (doubleMatrix n)) φ (fWord n) l) i d)) := by
  have h := (torusToHahn_injective (k := k)) <| (toCompletion_eq_torusToHahn (v := v) (n := n)) ▸
    (QuantumGroup.ClusterRealisation.rootArgument_eq hq i j hd).trans
      (ofPowerSeries_rootArg QuantumGroup.ClusterRealisation.isExponentWord_eWord.pos
        QuantumGroup.ClusterRealisation.isExponentWord_fWord.pos _ _ _)
  rw [h, ofPowerSeries_rootArg hφ.isExponentWord_eWord.pos hφ.isExponentWord_fWord.pos]

/-- The argument of a factor of the two words has no constant term. -/
theorem IsPositiveGrading.constantCoeff_rootArgument (hφ : IsPositiveGrading φ) (a d : ℕ) :
    PowerSeries.constantCoeff
      (-(rootVec ((v : k) ^ 2)
          (exponentFamily v (quiverForm (doubleMatrix n)) φ (eWord n)) a d *
        lowerRootVector ((v : k) ^ 2)
          (fun l => -exponentFamily v (quiverForm (doubleMatrix n)) φ (fWord n) l) a d)) = 0 := by
  rw [map_neg, map_mul, constantCoeff_rootVector (fun i => ?_) a d, zero_mul, neg_zero]
  rw [exponentFamily, wordFamily_apply, map_list_sum, List.sum_eq_zero]
  intro x hx
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨-, ⟨-, ⟨⟨p, hp, rfl⟩, -⟩, rfl⟩, rfl⟩ := hx
  exact constantCoeff_gradedMonomial (hφ.isExponentWord_eWord.pos p hp)

/-- **The product over the root vectors as a product over pairs of terms.** For an algebra map with
the path sums, times scalars of product `-1`, as values on the `E i`, `F i`, the product of the
quantum dilogarithms of the `-E_α ⊗ F_α` in the completion along a positive grading is that of the
quantum dilogarithms of the monomials of the pairs of partial products of a common node. -/
theorem rootVectorProduct_eq_prod (hφ : IsPositiveGrading φ) (hq : IsGeneric ((v : k) ^ 2))
    {c d : k} {ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n} (hcd : c * d = -1)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = d • pathImage v true i.rev) :
    ((normalOrdering n).map fun r => dilogSeries v (v ^ 2)
      (torusToHahn v (quiverForm (doubleMatrix n)) φ (tensorEmbedding v ι
        (-(intervalRootVectorE (v ^ 2) (BorelDouble.E k (v ^ 2) n) r.1 r.2 ⊗ₜ[k]
          intervalRootVectorF (v ^ 2) (BorelDouble.F k (v ^ 2) n) r.1 r.2))))).prod =
      ((pairExponents n).map (hahnDilog v (quiverForm (doubleMatrix n)) φ)).prod := by
  have htensor : ∀ x y, tensorEmbedding v ι (-(x ⊗ₜ[k] y)) =
      -(firstFactor v (ι x) * secondFactor v (ι y)) := fun x y => by
    rw [map_neg]
    rfl
  simp only [htensor, map_intervalRootVector (v ^ 2) ι, (hι _).1, (hι _).2,
    firstFactor_mul_secondFactor_rootVector hcd]
  rw [map_normalOrdering _ (fun a d => HahnSeries.ofPowerSeries ℤ _
    (rootFactor ((v : k) ^ 2) (exponentFamily v (quiverForm (doubleMatrix n)) φ (eWord n))
      (fun l => -exponentFamily v (quiverForm (doubleMatrix n)) φ (fWord n) l) a d))
    fun i j d hd => by
      rw [hφ.rootArgument_eq hq i j hd, dilogSeries_ofPowerSeries hq]
      · rfl
      · exact hφ.constantCoeff_rootArgument i.val d,
    prod_rootFactor_eq hq form_doubleMatrix_swap hφ.isExponentWord_eWord hφ.isExponentWord_fWord
      form_eWord_fWord, fWord, List.flatMap_map, pairExponents, List.map_flatMap]
  refine congrArg List.prod (List.flatMap_congr fun p _ => ?_)
  rw [filter_eWord p.1.rev, List.map_map, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  congr 1
  ext (x | x) <;> simp

/-- **The flipped product in the order of the half twist.** The flip of the tensor factors, from the
completion along a positive grading `φ` to that along the grading `ψ` of the exchanged exponents. -/
theorem hahnMap_flip_rootVectorProduct (hφ : IsPositiveGrading φ)
    (hψ : ∀ a, ψ (swapExponent n a) = φ a) (hq : IsGeneric ((v : k) ^ 2))
    {c d : k} {ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n} (hcd : c * d = -1)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = d • pathImage v true i.rev) :
    hahnMapRingHom (flip v).toRingHom
      ((normalOrdering n).map fun r => dilogSeries v (v ^ 2)
        (torusToHahn v (quiverForm (doubleMatrix n)) φ (tensorEmbedding v ι
          (-(intervalRootVectorE (v ^ 2) (BorelDouble.E k (v ^ 2) n) r.1 r.2 ⊗ₜ[k]
            intervalRootVectorF (v ^ 2) (BorelDouble.F k (v ^ 2) n) r.1 r.2))))).prod =
      ((halfTwistPairs n).map (hahnDilog v (quiverForm (doubleMatrix n)) ψ)).prod := by
  have hpos : ∀ c ∈ pairExponents n, 0 < φ c := fun c hc => by
    simp only [pairExponents, List.mem_flatMap, List.mem_map, List.mem_range'_1] at hc
    obtain ⟨p, hp, j, hj, rfl⟩ := hc
    exact hφ.pair_pos _ _ (by omega) (mem_pathWord.1 hp)
  rw [rootVectorProduct_eq_prod hφ hq hcd hι, QuantumGroup.ClusterRealisation.flip,
    hahnMapRingHom_prod_hahnDilog (swapExponent n) _ hψ hpos, map_swapExponent_pairExponents,
    flippedPairExponents_eq_map, halfTwistPairs_eq_map, List.map_map, List.map_map]
  refine list_prod_map_eq_of_reorder _ perm_wordPairs_twistPairs pairwise_wordPairs
    (pairwise_twistPairs.imp fun h => h.1) fun t ht t' ht' h₁ h₂ => ?_
  rw [mem_wordPairs] at ht ht'
  exact commute_hahnDilog form_doubleMatrix_swap (hφ.tripleExponent_pos hψ ht)
    (hφ.tripleExponent_pos hψ ht')
    (form_tripleExponent_eq_zero ht ht' h₁ h₂)

end StatementNotions.ClusterRealisation
