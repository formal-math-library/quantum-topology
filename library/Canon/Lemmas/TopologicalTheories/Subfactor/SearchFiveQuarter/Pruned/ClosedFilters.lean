/-
The filters of the search, asked of every part of a new depth.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.GrownRows
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.Stages
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters

/-!
# The filters of the search on all parts of a new depth

A selection of the vertices of the next depth has its selections among those of the whole depth,
so a sound test stays sound when it is asked of every sublist, and the norm test when it is asked
of every row below a new row. Tests so closed allow the pruning of the children: a candidate may be
dropped as soon as a first part of one of its rows fails.

## Main definitions

* `FarTopology.Subf.closedFilters`: the filters of the search in this form.

## Main results

* `FarTopology.Subf.soundFrom_closedFilters`: their soundness.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration LambdaLattice

namespace FarTopology.Subf

/-- The rows below a row pass the norm test by themselves, as far as the growing of rows asks. -/
noncomputable def growsWithin (p q : ℕ) (T : List (List (List ℕ))) (r : List ℕ) : Bool :=
  growsUnder (fun r' => withinNorm p q T [r']) [] r

/-- The filters of the search, asked of every sublist of a new depth, with the norm test on each
new row and on its first parts by themselves. Their children are computed by `fastChildren`. -/
noncomputable def closedFilters (p q : ℕ) : StateFilters where
  paired s u := (u.sublists.all fun v => (searchFilters p q).paired s v) &&
    u.all fun x => growsWithin p q (s.map LevelUnits.leftRows) x.1 &&
      growsWithin p q (s.map LevelUnits.rightRows) x.2
  orbitLeft s u := (u.sublists.all fun v => (searchFilters p q).orbitLeft s v) &&
    (u.flatMap unitRows).all (growsWithin p q (s.map LevelUnits.leftRows))
  orbitRight s u := (u.sublists.all fun v => (searchFilters p q).orbitRight s v) &&
    (u.flatMap unitRows).all (growsWithin p q (s.map LevelUnits.rightRows))
  whole s := (searchFilters p q).whole s

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d d' : ℝ}

/-- An entry between two depths grows with the last depth. -/
theorem pieceEntry_concat_mono (T : List (List (List ℕ))) {r r' : List ℕ}
    (h : ∀ i, r'.getD i 0 ≤ r.getD i 0) (a b : ℕ × ℕ) :
    pieceEntry (T ++ [[r']]) a b ≤ pieceEntry (T ++ [[r]]) a b := by
  have key : ∀ i j l, (((T ++ [[r']]).getD i []).getD j []).getD l 0 ≤
      (((T ++ [[r]]).getD i []).getD j []).getD l 0 := fun i j l => by
    rcases lt_or_ge i T.length with hi | hi
    · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi]
    · rw [List.getD_append_right _ _ _ _ hi, List.getD_append_right _ _ _ _ hi]
      rcases i - T.length with _ | i <;> rcases j with _ | j <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, le_refl]
      exact h l
  unfold pieceEntry
  split_ifs
  · exact key _ _ _
  · exact key _ _ _
  · exact le_rfl

/-- The rows below the row of a further vertex pass the norm test by themselves, so it grows. -/
theorem growsWithin_levelRow {p q m : ℕ} (hG : G.IsGraded d) (hpq : d ^ 2 * q < p)
    {T : List (List (List ℕ))} {lv : ℕ → List V} (h0 : (lv 0).length = 1)
    (hl : ∀ i, i ≤ T.length → IsLevelList G (m + i) (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i)))
    {w : V} (hw : G.depth w = m + T.length + 1) :
    growsWithin p q T (levelRow G (lv T.length) w) = true := by
  refine growsUnder_of_le (r := levelRow G (lv T.length) w) (fun r' hlen hle => ?_) [] _ rfl
  obtain ⟨b₀, hb₀⟩ := List.length_eq_one_iff.1 h0
  obtain ⟨f, -, hf⟩ := exists_embedding_pieceMatrix_next hG lv hb₀ hl hrows
    (List.nodup_singleton w) fun x hx => by rwa [List.mem_singleton.1 hx]
  have htop : (lv T.length).length = topSize T := by
    rcases T.eq_nil_or_concat' with rfl | ⟨T', last, rfl⟩
    · simpa [topSize] using h0
    · have := hrows T'.length (by simp)
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at this
      simp [topSize, this]
  have hlab : pieceLabels (T ++ [[r']]) =
      pieceLabels (T ++ [[levelRow G (lv T.length) w]]) := by
    simp [pieceLabels_concat]
  have hn : (pieceMatrix (T ++ [[r']])).length =
      (pieceMatrix (T ++ [[levelRow G (lv T.length) w]])).length := by
    simp [pieceMatrix, hlab]
  refine withinNorm_of_embedding hG hpq T [r'] (fun x hx => ?_)
    ((finCongr hn).toEmbedding.trans f) fun i j => ?_
  · rw [List.mem_singleton.1 hx, hlen, levelRow, List.length_map, htop]
  · refine le_trans ?_ (hf (finCongr hn i) (finCongr hn j))
    have hi : i.1 < (pieceLabels (T ++ [[r']])).length := by simpa [pieceMatrix] using i.2
    have hj : j.1 < (pieceLabels (T ++ [[r']])).length := by simpa [pieceMatrix] using j.2
    rw [entry_pieceMatrix _ hi hj, finCongr_apply, Fin.val_cast, finCongr_apply, Fin.val_cast,
      List.map_singleton, entry_pieceMatrix _ (hlab ▸ hi) (hlab ▸ hj)]
    simp only [hlab]
    exact pieceEntry_concat_mono T hle _ _

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- **The closed filters are sound.** -/
theorem soundFrom_closedFilters (hst : L.IsStandard) {p q : ℕ} (hpq : L.modulus ^ 2 * q < p)
    (m : ℕ) : (closedFilters p q).SoundFrom (depthMatching L hst) m := by
  classical
  have hF := soundFrom_searchFilters hst hpq m
  have hG := L.isGraded_wgraph hst
  have hG' := L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hpq' : L.dual.modulus ^ 2 * q < p := L.dual_modulus.symm ▸ hpq
  have left : ∀ {lv lv'} {s : List LevelUnits}, IsTruncationFrom (depthMatching L hst) m lv lv' s →
      ∀ x, L.wgraph.depth x = m + s.length + 1 →
        growsWithin p q (s.map LevelUnits.leftRows) (levelRow L.wgraph (lv s.length) x) = true :=
    fun {lv lv' s} hs x hx => by
      have := growsWithin_levelRow (m := m) hG hpq (T := s.map LevelUnits.leftRows) hs.length_left
        (fun i hi => hs.isLevelList_left i (by simpa using hi)) (fun i hi => ?_)
        (w := x) (by simpa using hx)
      · rwa [List.length_map] at this
      · rw [List.length_map] at hi
        rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
        exact (hs.describes i hi).rows_eq.1
  have right : ∀ {lv lv'} {s : List LevelUnits},
      IsTruncationFrom (depthMatching L hst) m lv lv' s →
      ∀ x, L.dual.wgraph.depth x = m + s.length + 1 →
        growsWithin p q (s.map LevelUnits.rightRows) (levelRow L.dual.wgraph (lv' s.length) x) =
          true :=
    fun {lv lv' s} hs x hx => by
      have := growsWithin_levelRow (m := m) hG' hpq' (T := s.map LevelUnits.rightRows)
        hs.length_right (fun i hi => hs.isLevelList_right i (by simpa using hi)) (fun i hi => ?_)
        (w := x) (by simpa using hx)
      · rwa [List.length_map] at this
      · rw [List.length_map] at hi
        rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
        exact (hs.describes i hi).rows_eq.2
  refine ⟨fun lv lv' s hs ho ws hn u hu => ?_, fun lv lv' s hs he os hn u hu => ?_,
    fun lv lv' s hs he os hn u hu => ?_, hF.whole⟩
  · obtain ⟨ws', hp, rfl⟩ := exists_perm_of_perm_map hu rfl
    refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun v hv => ?_,
      List.all_eq_true.2 fun r hr => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := List.sublist_map_iff.1 (List.mem_sublists.1 hv)
      exact hF.paired lv lv' s hs ho w (hw.nodup (hp.nodup_iff.2 hn)) _ (List.Perm.refl _)
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
      exact Bool.and_eq_true_iff.2
        ⟨left hs x.1 x.2, right hs _ ((depthMatching L hst).across _ ho x).2⟩
  · obtain ⟨os', hp, rfl⟩ := exists_perm_of_perm_map hu rfl
    refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun v hv => ?_,
      List.all_eq_true.2 fun r hr => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := List.sublist_map_iff.1 (List.mem_sublists.1 hv)
      exact hF.orbitLeft lv lv' s hs he w
        ((hw.flatMap _).nodup ((hp.flatMap_right _).nodup_iff.2 hn)) _ (List.Perm.refl _)
    · rw [flatMap_unitRows_map_orbitUnit, List.mem_map] at hr
      obtain ⟨x, -, rfl⟩ := hr
      exact left hs x.1 x.2
  · obtain ⟨os', hp, rfl⟩ := exists_perm_of_perm_map hu rfl
    refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun v hv => ?_,
      List.all_eq_true.2 fun r hr => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := List.sublist_map_iff.1 (List.mem_sublists.1 hv)
      exact hF.orbitRight lv lv' s hs he w
        ((hw.flatMap _).nodup ((hp.flatMap_right _).nodup_iff.2 hn)) _ (List.Perm.refl _)
    · rw [flatMap_unitRows_map_orbitUnit, List.mem_map] at hr
      obtain ⟨x, -, rfl⟩ := hr
      exact right hs x.1 x.2

end FarTopology.Subf
