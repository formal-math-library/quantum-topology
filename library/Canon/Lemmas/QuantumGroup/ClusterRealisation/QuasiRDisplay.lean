import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRTwistOrder

/-!
# The quasi R-matrix in the order of the rows

The factors of the image of the quasi R-matrix, one for each raising generator and partial
product of a `Λ`-path of the same node, may be taken in rows: in the row `t` of the first half
the node increases and the partial product has `t + 1` vertices, in that of the second half the
node decreases from `t`.  Two factors whose order differs from that of the word belong to distant
nodes, so they commute, and the factor of a generator is the product of those of its terms.

## Main results

* `quasiRMatrix_image_eq_rows`: the product over the pairs of terms, in this order.
* `quasiRMatrix_image_eq_rows_sum`: the product with one factor for each generator and term.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein QuantumGroup.TypeAStraightening QuasiRFactorisation

variable {n : ℕ}

/-- A node of `E` and the number of vertices of a partial product of the `Λ`-path of the same
node, in the order of the rows. -/
def rowPairs (n : ℕ) : List (Fin n × ℕ) :=
  ((List.range n).flatMap fun t => ((List.finRange n).filter fun i => i.val + t < n).map
      fun i => (i, t + 1)) ++
    (List.range n).flatMap fun t => ((List.finRange n).reverse.filter fun i => i.val ≤ t).map
      fun i => (i, t - i.val + i.rev.val + 2)

/-- The order of the rows. -/
def RowBefore (a b : Fin n × ℕ) : Prop :=
  (a.2 ≤ (a.1.rev : ℕ) + 1 ∧
      ((b.1.rev : ℕ) + 1 < b.2 ∨ a.2 < b.2 ∨ (a.2 = b.2 ∧ (a.1 : ℕ) < b.1))) ∨
    ((a.1.rev : ℕ) + 1 < a.2 ∧ (b.1.rev : ℕ) + 1 < b.2 ∧
      (a.2 + a.1 + b.1.rev < b.2 + b.1 + a.1.rev ∨
        (a.2 + a.1 + b.1.rev = b.2 + b.1 + a.1.rev ∧ (b.1 : ℕ) < a.1)))

/-- The members of `rowPairs`. -/
theorem mem_rowPairs {p : Fin n × ℕ} :
    p ∈ rowPairs n ↔ 1 ≤ p.2 ∧ p.2 ≤ 2 * (p.1.rev : ℕ) + 2 := by
  obtain ⟨i, j⟩ := p
  have hi := i.isLt
  simp only [rowPairs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, List.mem_finRange, List.mem_reverse, true_and, decide_eq_true_eq,
    Prod.ext_iff]
  constructor
  · rintro (⟨t, ht, i', h, rfl, rfl⟩ | ⟨t, ht, i', h, rfl, rfl⟩) <;> simp only [Fin.val_rev] <;>
      omega
  · intro h
    rw [Fin.val_rev] at h
    by_cases c : j + i ≤ n
    · exact Or.inl ⟨j - 1, by omega, i, by omega, rfl, by omega⟩
    · exact Or.inr ⟨j + 2 * i - n - 1, by omega, i, by omega, rfl, by rw [Fin.val_rev]; omega⟩

/-- `rowPairs` is ordered by `RowBefore`, without repetitions. -/
theorem pairwise_rowPairs : (rowPairs n).Pairwise fun a b => RowBefore a b ∧ a ≠ b := by
  rw [rowPairs, List.pairwise_append, List.pairwise_flatMap, List.pairwise_flatMap]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [List.pairwise_map]
    refine ((List.pairwise_lt_finRange n).filter _).imp_of_mem fun {a b} ha hb h => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
    rw [Fin.lt_def] at h
    simp only [RowBefore, ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_rev, true_and, and_true]
    omega
  · refine List.pairwise_lt_range.imp_of_mem fun {t t'} ht ht' h p hp p' hp' => ?_
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp hp'
    obtain ⟨a, ⟨-, ha⟩, rfl⟩ := hp
    obtain ⟨b, ⟨-, hb⟩, rfl⟩ := hp'
    have := a.isLt
    simp only [RowBefore, ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_rev]
    omega
  · intro t ht
    rw [List.mem_range] at ht
    rw [List.pairwise_map]
    refine ((List.pairwise_reverse.2 (List.pairwise_lt_finRange n)).filter _).imp_of_mem
      fun {a b} ha hb h => ?_
    simp only [List.mem_filter, List.mem_finRange, List.mem_reverse, true_and,
      decide_eq_true_eq] at ha hb
    rw [Fin.lt_def] at h
    have := a.isLt
    simp only [RowBefore, ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_rev]
    omega
  · refine List.pairwise_lt_range.imp_of_mem fun {t t'} ht ht' h p hp p' hp' => ?_
    rw [List.mem_range] at ht ht'
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp hp'
    obtain ⟨a, ⟨-, ha⟩, rfl⟩ := hp
    obtain ⟨b, ⟨-, hb⟩, rfl⟩ := hp'
    simp only [RowBefore, ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_rev]
    omega
  · intro p hp p' hp'
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hp hp'
    obtain ⟨t, ht, a, ⟨-, ha⟩, rfl⟩ := hp
    obtain ⟨r, hr, b, ⟨-, hb⟩, rfl⟩ := hp'
    simp only [RowBefore, ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_rev]
    omega

/-- The pair of the node of `E` for a member of `pathWord`. -/
def nodePair (p : Fin n × ℕ) : Fin n × ℕ := (p.1.rev, p.2)

/-- Two pairs in the opposite orders are equal or of distant nodes. -/
theorem far_of_opposite {a b : Fin n × ℕ} (h₁ : Precedes (nodePair a) (nodePair b))
    (h₂ : RowBefore b a) :
    (a.1 : ℕ) + 1 < b.1 ∨ (b.1 : ℕ) + 1 < a.1 := by
  have := a.1.isLt
  have := b.1.isLt
  simp only [Precedes, RowBefore, nodePair, Fin.ext_iff, Fin.val_rev] at h₁ h₂
  omega

/-- The exponents of the pairs of a term of a generator and a partial product. -/
def rowExponents (p : Fin n × ℕ) : List (DiscVertex n ⊕ DiscVertex n → ℤ) :=
  (List.range' 1 (2 * (p.1 : ℕ) + 2)).map fun j =>
    Sum.elim (pathExponent false p.1 j) (pathExponent true p.1.rev p.2)

/-- They have positive degree. -/
theorem totalDegree_rowExponents_pos {p : Fin n × ℕ}
    (hp : 1 ≤ p.2 ∧ p.2 ≤ 2 * (p.1.rev : ℕ) + 2) {c : DiscVertex n ⊕ DiscVertex n → ℤ}
    (hc : c ∈ rowExponents p) : 0 < totalDegree n c := by
  simp only [rowExponents, List.mem_map, List.mem_range'_1] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  show 0 < ∑ x, Sum.elim (pathExponent false p.1 j) (pathExponent true p.1.rev p.2) x
  simp [Fintype.sum_sum_type, sum_pathExponent false p.1 (j := j) (by omega),
    sum_pathExponent true p.1.rev (j := p.2) (by omega)]
  omega

variable {k : Type*} [Field k] {v : kˣ}

/-- **The image of the quasi R-matrix as a product over pairs of terms, in the order of the
rows.** -/
theorem quasiRMatrix_image_eq_rows (hq : IsGeneric ((v : k) ^ 2)) :
    quasiRMatrix (n := n) v =
      ((rowPairs n).map fun p => ((rowExponents p).map fun c =>
        dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _ c))).prod).prod := by
  have hpair : pairExponents n = ((pathWord n).map nodePair).flatMap rowExponents := by
    rw [pairExponents, List.flatMap_map]
    exact List.flatMap_congr fun p _ => by simp [rowExponents, nodePair]
  rw [quasiRMatrix_image_eq_prod hq, hpair, List.map_flatMap, List.flatMap_def,
    List.prod_flatten, List.map_map]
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
    have hc0 := totalDegree_rowExponents_pos ha hc
    have hd0 := totalDegree_rowExponents_pos hb hd
    rw [dilogSeries_toCompletion_e hq hc0, dilogSeries_toCompletion_e hq hd0]
    refine commute_hahnDilog form_doubleMatrix_swap hc0 hd0 ?_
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

/-- The factor of a generator and a partial product is the product of those of the pairs. -/
theorem dilogSeries_pathImage_term (hq : IsGeneric ((v : k) ^ 2)) {p : Fin n × ℕ}
    (hp : 1 ≤ p.2 ∧ p.2 ≤ 2 * (p.1.rev : ℕ) + 2) :
    dilogSeries v (v ^ 2) (toCompletion v (firstFactor v (pathImage v false p.1) *
        secondFactor v (QuantumTorus.e v _ (pathExponent true p.1.rev p.2)))) =
      ((rowExponents p).map fun c =>
        dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _ c))).prod := by
  set g := gradedMonomial (k := k) v (quiverForm (doubleMatrix n)) (totalDegree n) with hg
  have hpos := fun c (hc : c ∈ rowExponents p) => totalDegree_rowExponents_pos hp hc
  have hsum : toCompletion v (firstFactor v (pathImage v false p.1) *
      secondFactor v (QuantumTorus.e v _ (pathExponent true p.1.rev p.2))) =
      HahnSeries.ofPowerSeries ℤ _ ((rowExponents p).map g).sum := by
    rw [map_list_sum, List.map_map, pathImage, map_sum, Finset.sum_mul, map_sum,
      rowExponents, List.map_map, ← List.sum_toFinset _ List.nodup_range']
    refine Finset.sum_congr (Finset.ext fun j => by simp; omega) fun j hj => ?_
    have hj' : Sum.elim (pathExponent false p.1 j) (pathExponent true p.1.rev p.2) ∈
        rowExponents p := by
      simp only [rowExponents, List.mem_map, List.mem_range'_1]
      simp at hj
      exact ⟨j, by omega, rfl⟩
    simp only [Function.comp_apply, hg]
    rw [firstFactor, secondFactor, QuantumTorus.map_e, QuantumTorus.map_e,
      QuantumTorus.e_mul_e, ofPowerSeries_gradedMonomial (hpos _ hj').le,
      show quiverForm (doubleMatrix n) (firstExponent n (pathExponent false p.1 j))
        (secondExponent n (pathExponent true p.1.rev p.2)) = 0 from by
        show quiverForm (doubleMatrix n) (Sum.elim _ 0) (Sum.elim 0 _) = 0
        rw [form_doubleMatrix]; simp,
      zpow_zero, Units.val_one, one_smul, toCompletion_eq_torusToHahn, torusToHahn_e]
    congr 1
    ext (x | x) <;> simp [firstExponent, secondExponent]
  have h0 : ∀ u ∈ (rowExponents p).map g, PowerSeries.constantCoeff u = 0 := by
    intro u hu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hu
    exact constantCoeff_gradedMonomial (hpos c hc)
  have hcomm : ((rowExponents p).map g).Pairwise fun u u' =>
      u' * u = ((v : k) ^ 2) ^ 2 • (u * u') := by
    rw [List.pairwise_map, rowExponents, List.pairwise_map]
    refine (List.pairwise_lt_range' (s := 1)).imp_of_mem fun {j j'} hj hj' h => ?_
    rw [List.mem_range'_1] at hj hj'
    have hmem : ∀ {i}, 1 ≤ i → i ≤ 2 * (p.1 : ℕ) + 2 →
        Sum.elim (pathExponent false p.1 i) (pathExponent true p.1.rev p.2) ∈ rowExponents p :=
      fun {i} h1 h2 => by
        simp only [rowExponents, List.mem_map, List.mem_range'_1]
        exact ⟨i, by omega, rfl⟩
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
  refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
  rw [dilogSeries_toCompletion_e hq (hpos c hc)]
  rfl

/-- **The image of the quasi R-matrix with one factor for each generator and term, in the order
of the rows.** -/
theorem quasiRMatrix_image_eq_rows_sum (hq : IsGeneric ((v : k) ^ 2)) :
    quasiRMatrix (n := n) v =
      ((rowPairs n).map fun p => dilogSeries v (v ^ 2) (toCompletion v
        (firstFactor v (pathImage v false p.1) *
          secondFactor v (QuantumTorus.e v _ (pathExponent true p.1.rev p.2))))).prod := by
  rw [quasiRMatrix_image_eq_rows hq]
  exact congrArg List.prod (List.map_congr_left fun p hp =>
    (dilogSeries_pathImage_term hq (mem_rowPairs.1 hp)).symm)

end QuantumGroup.ClusterRealisation
