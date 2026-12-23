import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsOne
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsThree
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsTwo
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.Basic

/-!
# The graphs of the composites from the numbers of closed walks

A standard lattice of squared modulus `3 + √5` with scalar `A 0 1`, both of whose graphs have the
numbers of closed walks of the composite with `k = 1`, `2` or `3`, and for the last two with a
single vertex of weight `1` at depth two, is recorded from the base by one of a short list of
closed states.

## Main results

* `FarTopology.Subfactor.exists_truncation_compositeFinalOne`,
  `FarTopology.Subfactor.exists_truncation_compositeFinalTwo`,
  `FarTopology.Subfactor.exists_truncation_compositeFinalThree`.
-/

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- A search from one edge whose leaves are listed states and states with a thin eigenvector
leaves a listed state. -/
theorem exists_truncation_of_closes (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (hd : L.modulus ^ 2 = 3 + √5) {F : StateFilters} (hF : F.SoundFrom (depthMatching L hst) 0)
    {final : List (List LevelUnits)} {thin : List (List LevelUnits × Bool × List (ℤ × ℤ))}
    {T : List (List LevelUnits)} (hmem : chainState 1 ∈ T)
    (hthin : (thin.all fun t =>
      thinCert (t.1.map (if t.2.1 then LevelUnits.leftRows else LevelUnits.rightRows)) t.2.2) =
        true)
    (hT : closesWith 5 ((Subf.closedFilters 5237 1000).inter F)
      (fun s => (final ++ thin.map Prod.fst).any fun t => sameSizes s t && sameUpTo s t) T =
        true) :
    ∃ lv lv' t, IsTruncationFrom (depthMatching L hst) 0 lv lv' t ∧ t ∈ final := by
  have hst' := L.dual_isStandard hst
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlt : L.modulus ^ 2 * ((1000 : ℕ) : ℝ) < ((5237 : ℕ) : ℝ) := by
    rw [hd]
    push_cast
    nlinarith [Real.sqrt_nonneg 5]
  have hk : L.modulus ^ 2 < ((5 : ℕ) : ℝ) + 1 := by
    rw [hd]
    push_cast
    nlinarith [Real.sqrt_nonneg 5]
  have hd' : L.dual.modulus ^ 2 = 3 + √5 := by rwa [L.dual_modulus]
  obtain ⟨c, hc⟩ := isChain_two_wgraph_of_alg_eq_bot hst h01
  obtain ⟨c', hc'⟩ := isChain_two_wgraph_of_alg_eq_bot hst' (alg_zero_one_dual_eq_bot h01)
  obtain ⟨lv, lv', h0, -⟩ :=
    exists_isTruncationFrom_chainState (depthMatching L hst) Even.zero (r := 1) hc hc'
  obtain ⟨lv, lv', s, hs, hleaf⟩ := exists_leaf_of_closesWith (L.isGraded_wgraph hst)
    (L.dual.isGraded_wgraph hst') hk (L.dual_modulus.symm ▸ hk)
    ((Subf.soundFrom_closedFilters hst hlt 0).inter hF) hT hmem h0
  simp only [List.any_eq_true, Bool.and_eq_true] at hleaf
  obtain ⟨t, ht, -, hst2⟩ := hleaf
  obtain ⟨jv, jv', hj⟩ := hs.exists_of_sameUpTo hst2
  rcases List.mem_append.1 ht with ht | ht
  · exact ⟨jv, jv', t, hj, ht⟩
  obtain ⟨⟨u, side, y⟩, hu, rfl⟩ := List.mem_map.1 ht
  have hy := List.all_eq_true.1 hthin _ hu
  cases side
  · have h := thinCert_eq_false hst' hd' jv' hj.length_right (T := u.map LevelUnits.rightRows)
      (fun i hi => by simpa using hj.isLevelList_right i (by simpa using hi))
      (fun i hi => by
        rw [List.length_map] at hi
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
        simpa using (hj.describes i hi).rows_eq.2) y
    simp_all
  · have h := thinCert_eq_false hst hd jv hj.length_left (T := u.map LevelUnits.leftRows)
      (fun i hi => by simpa using hj.isLevelList_left i (by simpa using hi))
      (fun i hi => by
        rw [List.length_map] at hi
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
        simpa using (hj.describes i hi).rows_eq.1) y
    simp_all

/-- **The graphs for `k = 1`.** -/
theorem exists_truncation_compositeFinalOne (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (hd : L.modulus ^ 2 = 3 + √5)
    (hC : ∀ n, n < (compositeDims.getD 0 []).length →
      L.principalGraph.walkCount (2 * n) L.principalGraph.base =
        (compositeDims.getD 0 []).getD n 0)
    (hC' : ∀ n, n < (compositeDims.getD 0 []).length →
      L.dual.principalGraph.walkCount (2 * n) L.dual.principalGraph.base =
        (compositeDims.getD 0 []).getD n 0) :
    ∃ lv lv' t, IsTruncationFrom (depthMatching L hst) 0 lv lv' t ∧ t ∈ compositeFinalOne :=
  exists_truncation_of_closes hst h01 hd (soundFrom_walkFilters hst hC hC') List.mem_cons_self
    all_thinCert_compositeThinOne closesWith_compositeTableOne

/-- **The graphs for `k = 2`**, above a single vertex of weight `1`. -/
theorem exists_truncation_compositeFinalTwo (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (hd : L.modulus ^ 2 = 3 + √5) (hsi : HasSingleInvertible L)
    (hC : ∀ n, n < (compositeDims.getD 1 []).length →
      L.principalGraph.walkCount (2 * n) L.principalGraph.base =
        (compositeDims.getD 1 []).getD n 0)
    (hC' : ∀ n, n < (compositeDims.getD 1 []).length →
      L.dual.principalGraph.walkCount (2 * n) L.dual.principalGraph.base =
        (compositeDims.getD 1 []).getD n 0) :
    ∃ lv lv' t, IsTruncationFrom (depthMatching L hst) 0 lv lv' t ∧ t ∈ compositeFinalTwo :=
  exists_truncation_of_closes hst h01 hd
    ((soundFrom_walkFilters hst hC hC').inter (soundFrom_seedFilter hst h01 hd hsi))
    List.mem_cons_self all_thinCert_compositeThinTwo closesWith_compositeTableTwo

/-- **The graphs for `k = 3`**, above a single vertex of weight `1`. -/
theorem exists_truncation_compositeFinalThree (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (hd : L.modulus ^ 2 = 3 + √5) (hsi : HasSingleInvertible L)
    (hC : ∀ n, n < (compositeDims.getD 2 []).length →
      L.principalGraph.walkCount (2 * n) L.principalGraph.base =
        (compositeDims.getD 2 []).getD n 0)
    (hC' : ∀ n, n < (compositeDims.getD 2 []).length →
      L.dual.principalGraph.walkCount (2 * n) L.dual.principalGraph.base =
        (compositeDims.getD 2 []).getD n 0) :
    ∃ lv lv' t, IsTruncationFrom (depthMatching L hst) 0 lv lv' t ∧ t ∈ compositeFinalThree :=
  exists_truncation_of_closes hst h01 hd
    ((soundFrom_walkFilters hst hC hC').inter (soundFrom_seedFilter hst h01 hd hsi))
    List.mem_cons_self all_thinCert_compositeThinThree closesWith_compositeTableThree

end FarTopology.Subfactor
