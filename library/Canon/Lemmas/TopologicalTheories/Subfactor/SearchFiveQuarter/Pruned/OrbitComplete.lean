import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.ClosedFilters
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.SquareCount

/-!
# The pruned children at an even depth are complete

A unit that passes by itself stands for rows that pass by themselves, so it is among the
candidates of the pruned program. The matrix by which a side joins the depth is additive in the
units of the side, and at a whole child those of the two sides are equal, so from every first
part of one side the matrix of the other side can be reached by the candidates that remain.

## Main results

* `FarTopology.Subf.mem_fastOrbit_of_filters`: no child is lost, for any filters at least as strict
  as the closed filters of the search.
* `FarTopology.Subf.mem_fastOrbit`: the same for the closed filters of the search.
-/

open SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

/-- The units of the rows that pass are the units all whose rows pass. -/
theorem orbitCandidates_filter (g : List ℕ → Bool) (l : List (List ℕ)) :
    orbitCandidates (l.filter g) = (orbitCandidates l).filter fun b => (unitRows b).all g := by
  simp only [orbitCandidates, List.filter_append, List.filter_map]
  refine congrArg₂ (· ++ ·) (congrArg _ (List.filter_congr fun x _ => by simp [unitRows])) ?_
  induction l with
  | nil => simp
  | cons a l ih =>
    cases ha : g a with
    | true =>
      simp [List.filter_cons_of_pos ha, ih, List.filter_map, Function.comp_def, unitRows, ha]
    | false =>
      simp [List.filter_cons_of_neg (by simp [ha] : ¬g a = true), ih, List.filter_map,
        Function.comp_def, unitRows, ha]

/-- More candidates list no fewer multisets. -/
theorem mem_multisets_of_sublist {β : Type*} {P : List β → Bool} {N : ℕ} {l : List β} :
    ∀ {bs cs : List β}, bs.Sublist cs → ∀ {acc : List β}, l ∈ multisets P N bs acc →
      l ∈ multisets P N cs acc := by
  intro bs cs h
  induction h with
  | slnil => exact fun hl => hl
  | cons a _ ih =>
    intro acc hl
    rw [multisets, List.mem_flatMap]
    exact ⟨acc, by cases N - acc.length <;> simp [grow], ih hl⟩
  | cons_cons a _ ih =>
    intro acc hl
    simp only [multisets, List.mem_flatMap] at hl ⊢
    obtain ⟨g, hg, hl⟩ := hl
    exact ⟨g, hg, ih hl⟩

/-- Fewer rows stay within the column bound. -/
theorem columnsWithin_of_sublist {k : ℕ} {used : List ℕ} {r r' : List (List ℕ)}
    (h : r.Sublist r') (hr' : columnsWithin k used r' = true) : columnsWithin k used r = true := by
  simp only [columnsWithin_eq, List.all_eq_true, Nat.ble_eq] at hr' ⊢
  exact fun i hi => (Nat.add_le_add_left
    ((h.map _).sum_le_sum fun _ _ => Nat.zero_le _) _).trans (hr' i hi)

/-- What makes `reaches` hold on two tables over one list. -/
theorem reaches_map {ι : Type*} {m z : ι → ℕ} {g : ι → Bool} : ∀ {idx : List ι},
    (∀ e ∈ idx, m e ≤ z e ∧ (g e = false → z e ≤ m e)) →
    reaches (idx.map m) (idx.map z) (idx.map g) = true
  | [], _ => rfl
  | e :: idx, h => by
    show (Nat.ble (m e) (z e) &&
      ((g e || Nat.ble (z e) (m e)) && reaches (idx.map m) (idx.map z) (idx.map g))) = true
    obtain ⟨h1, h2⟩ := h e List.mem_cons_self
    rw [reaches_map fun x hx => h x (List.mem_cons_of_mem _ hx), Bool.and_true, Bool.and_eq_true,
      Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
    exact ⟨h1, (Bool.eq_false_or_eq_true (g e)).elim Or.inl fun hg => Or.inr (h2 hg)⟩

/-- An entry additive in the units can be reached from every first part. -/
theorem mayMatch_of_additive {β ι : Type*} {idx : List ι} {key : List β → List (List ℕ)}
    {f : List β → ι → ℕ} (hkey : ∀ u, (key u).flatten = idx.map (f u))
    (hadd : ∀ u v e, f (u ++ v) e + f [] e = f u e + f v e) (hle : ∀ u e, f [] e ≤ f u e)
    {K : List (List ℕ)} {rem a d : List β} (hd : ∀ x ∈ d, x ∈ rem)
    (hK : (key (a ++ d)).flatten ∈ K) : mayMatch key K rem a = true := by
  have hg : growable key rem =
      idx.map fun e => rem.any fun x => !Nat.beq (f [x] e) (f [] e) := by
    clear hd hK
    induction rem with
    | nil => simp [growable, hkey, Function.comp_def]
    | cons x rem ih =>
      rw [growable] at ih ⊢
      rw [List.foldr_cons, ih, hkey, hkey, List.zipWith_map, List.zipWith_self, List.zipWith_map,
        List.zipWith_self]
      exact List.map_congr_left fun e _ => Bool.or_comm _ _
  simp only [mayMatch, List.any_eq_true]
  refine ⟨_, hK, ?_⟩
  rw [hg, hkey, hkey]
  refine reaches_map fun e _ => ?_
  have h1 := hadd a d e
  refine ⟨by have := hle d e; omega, fun hfix => ?_⟩
  have hsame : ∀ d : List β, (∀ x ∈ d, x ∈ rem) → f d e = f [] e := by
    intro d
    induction d with
    | nil => exact fun _ => rfl
    | cons x d ih =>
      intro hd
      have hx : f [x] e = f [] e := by
        have := List.any_eq_false.1 hfix x (hd x List.mem_cons_self)
        exact Nat.eq_of_beq_eq_true (by simpa using this)
      have h2 := hadd [x] d e
      have := ih fun y hy => hd y (List.mem_cons_of_mem _ hy)
      simp only [List.singleton_append] at h2
      omega
  have := hsame d hd
  omega

/-- The products round the square are additive in the units of a side: one entry. -/
theorem dot_twinList_append (rows : List (List ℕ))
    (below d t : List (List ℕ ⊕ List ℕ × List ℕ)) (i j : ℕ) :
    let col := fun (u : List (List ℕ ⊕ List ℕ × List ℕ)) i =>
      (u.flatMap unitRows).map fun r => r.getD i 0
    let X := fun u i => col u i ++ rows.getD i []
    dot (twinList (d ++ t ++ below) (X (d ++ t) i)) (X (d ++ t) j) =
        dot (twinList d (col d i)) (col d j) + dot (twinList (t ++ below) (X t i)) (X t j) ∧
      dot (X (d ++ t) i) (twinList (d ++ t ++ below) (X (d ++ t) j)) =
        dot (col d i) (twinList d (col d j)) + dot (X t i) (twinList (t ++ below) (X t j)) := by
  intro col X
  have hX : ∀ i, X (d ++ t) i = col d i ++ X t i := fun i => by simp [X, col, List.append_assoc]
  simp only [hX, List.append_assoc,
    twinList_append d (t ++ below) (col d _) _ (List.length_map _)]
  exact ⟨dot_append _ _ _ _ (by simp [col, (twinList_perm d _).length_eq]),
    dot_append _ _ _ _ (by simp [col, (twinList_perm d _).length_eq])⟩

variable {s : List LevelUnits}

/-- From a first part of a side of the first graph its matrix can be reached. -/
theorem mayMatch_leftKey {K : List (List ℕ)} {rem a d : List (List ℕ ⊕ List ℕ × List ℕ)}
    (hd : ∀ x ∈ d, x ∈ rem) (hK : (leftKey s (a ++ d)).flatten ∈ K) :
    mayMatch (leftKey s) K rem a = true := by
  let rows := (levelAt s s.length).leftRows
  let below := (levelAt s (s.length - 1)).leftUnits
  refine mayMatch_of_additive (β := List ℕ ⊕ List ℕ × List ℕ)
    (idx := (List.range rows.length).flatMap fun i => (List.range rows.length).map (Prod.mk i))
    (f := fun u e => dot (twinList (u ++ below) ((u.flatMap unitRows).map (fun r => r.getD e.1 0) ++
        rows.getD e.1 [])) ((u.flatMap unitRows).map (fun r => r.getD e.2 0) ++ rows.getD e.2 []))
    (fun u => ?_) (fun u v e => ?_) (fun u e => ?_) hd hK
  · simp only [leftKey, pathsAround, gram_eq, fullRows_eq, List.map_map, Function.comp_def,
      List.flatMap_def, List.map_flatten, rows, below]
  · have h1 := (dot_twinList_append rows below u v e.1 e.2).1
    have h2 := (dot_twinList_append rows below u [] e.1 e.2).1
    simp only [List.append_nil] at h1 h2
    rw [h1, h2]
    exact Nat.add_right_comm _ _ _
  · have h2 := (dot_twinList_append rows below u [] e.1 e.2).1
    simp only [List.append_nil] at h2
    rw [h2]
    exact Nat.le_add_left _ _

/-- From a first part of a side of the second graph its matrix can be reached. -/
theorem mayMatch_rightKey {K : List (List ℕ)} {rem a d : List (List ℕ ⊕ List ℕ × List ℕ)}
    (hd : ∀ x ∈ d, x ∈ rem) (hK : (rightKey s (a ++ d)).flatten ∈ K) :
    mayMatch (rightKey s) K rem a = true := by
  let rows := (levelAt s s.length).rightRows
  let below := (levelAt s (s.length - 1)).rightUnits
  refine mayMatch_of_additive (β := List ℕ ⊕ List ℕ × List ℕ)
    (idx := (List.range rows.length).flatMap fun i => (List.range rows.length).map (Prod.mk i))
    (f := fun u e => dot ((u.flatMap unitRows).map (fun r => r.getD e.1 0) ++ rows.getD e.1 [])
      (twinList (u ++ below) ((u.flatMap unitRows).map (fun r => r.getD e.2 0) ++
        rows.getD e.2 [])))
    (fun u => ?_) (fun u v e => ?_) (fun u e => ?_) hd hK
  · simp only [rightKey, pathsAround, gram_eq, fullRows_eq, List.map_map, Function.comp_def,
      List.flatMap_def, List.map_flatten, rows, below]
  · have h1 := (dot_twinList_append rows below u v e.1 e.2).2
    have h2 := (dot_twinList_append rows below u [] e.1 e.2).2
    simp only [List.append_nil] at h1 h2
    rw [h1, h2]
    exact Nat.add_right_comm _ _ _
  · have h2 := (dot_twinList_append rows below u [] e.1 e.2).2
    simp only [List.append_nil] at h2
    rw [h2]
    exact Nat.le_add_left _ _

/-- At a new even depth the test of associativity on a state compares the two matrices. -/
theorem wholeAssocTest_append_even (he : s.length % 2 = 1)
    (l r : List (List ℕ ⊕ List ℕ × List ℕ)) :
    wholeAssocTest (s ++ [LevelUnits.even l r]) = (leftKey s l == rightKey s r) := by
  have hlen : (s ++ [LevelUnits.even l r]).length = s.length + 1 := by simp
  simp only [wholeAssocTest, hlen, levelAt_append_singleton, Nat.add_sub_cancel,
    show s.length + 1 - 2 = s.length - 1 by omega, levelAt_append s _ le_rfl,
    levelAt_append s _ (Nat.sub_le _ 1), Nat.succ_ne_zero, if_false,
    show ¬(s.length + 1) % 2 = 1 by omega, leftKey, rightKey, pathsAround]
  rfl

/-- A listed side whose units and rows pass by themselves is listed over the units of the rows
that pass, by any test that its stages pass. -/
theorem mem_multisets_soloUnits {k p q : ℕ} {T : List (List (List ℕ))} {rows : List (List ℕ)}
    {Q Q' P : List (List ℕ ⊕ List ℕ × List ℕ) → Bool}
    {l : List (List ℕ ⊕ List ℕ × List ℕ)} (hl : l ∈ orbitChildren k Q' rows)
    (hsolo : ∀ u, Q' u = true → Q u = true ∧
      ∀ r ∈ u.flatMap unitRows, growsWithin p q T r = true)
    (hP : ∀ t, t <:+ l → orbitTest k Q rows t = true → P t = true) :
    l ∈ multisets P (k * rows.length) (soloUnits k p q T rows Q) [] := by
  have hone : ∀ {u}, orbitTest k Q' rows u = true → orbitTest k Q rows u = true := fun {u} h => by
    rw [orbitTest, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, (hsolo u h.2).1⟩
  have hmem := mem_multisets_filter (fun b => orbitTest k Q rows [b] && (unitRows b).all
      fun r => columnsWithin k (rowsSquares rows) [r] && growsWithin p q T r)
    (mem_multisets_of_stages hl fun t ht hlen =>
      hP t ht (hone (stages_of_mem_multisets hl ht hlen)))
    fun x hx => by
      obtain hx | hx := mem_cands_of_mem_multisets hl hx
      · simp at hx
      have hxt := (List.mem_filter.1 hx).2
      have hxo := Bool.and_eq_true_iff.1 hxt
      rw [hone hxt, Bool.true_and, List.all_eq_true]
      intro r hr
      rw [(hsolo _ hxo.2).2 r (by simpa using hr), Bool.and_true,
        columnsWithin_eq, List.all_eq_true]
      intro i hi
      have hc := List.all_eq_true.1 ((columnsWithin_eq _ _ _).symm.trans hxo.1) i hi
      rw [Nat.ble_eq] at hc ⊢
      refine le_trans (Nat.add_le_add_left ?_ _) hc
      simpa using List.single_le_sum (by simp) _
        (List.mem_map_of_mem (f := fun r : List ℕ => r.getD i 0 * r.getD i 0) hr)
  rw [List.filter_comm] at hmem
  simp only [soloUnits, soloRows, grownRows_eq, primitiveNorm_eq, orbitCandidates_filter,
    List.filter_filter]
  exact mem_multisets_of_sublist List.filter_sublist hmem

/-- The first parts of a listed side pass a test that holds on its sublists. -/
theorem orbitTest_of_prefix {k : ℕ} {Q Q' : List (List ℕ ⊕ List ℕ × List ℕ) → Bool}
    {rows : List (List ℕ)} {l a : List (List ℕ ⊕ List ℕ × List ℕ)}
    (hl : l ∈ orbitChildren k Q' rows) (hsub : ∀ u, Q' u = true → ∀ v, v.Sublist u → Q v = true)
    (ha : a <+: l) (hne : a ≠ []) : orbitTest k Q rows a = true := by
  have hl0 : l ≠ [] := fun h => hne (List.prefix_nil.1 (h ▸ ha))
  have h := stages_of_mem_multisets hl (List.suffix_refl l) (List.length_pos_iff.2 hl0)
  rw [orbitTest, Bool.and_eq_true] at h ⊢
  exact ⟨columnsWithin_of_sublist (ha.sublist.flatMap _) h.1, hsub _ h.2 _ ha.sublist⟩

/-- **No child at an even depth is lost**, for filters at least as strict as the closed
filters of the search that test whole states by associativity. -/
theorem mem_fastOrbit_of_filters {k p q : ℕ} {F : StateFilters} {c : List LevelUnits}
    (hL : ∀ u, F.orbitLeft s u = true → (closedFilters p q).orbitLeft s u = true)
    (hR : ∀ u, F.orbitRight s u = true → (closedFilters p q).orbitRight s u = true)
    (hW : ∀ c, F.whole c = true → wholeAssocTest c = true)
    (hs : s.length % 2 = 1) (hc : c ∈ children k F s) : c ∈ fastOrbit k p q s := by
  rw [children, if_neg (by omega), List.mem_filter] at hc
  simp only [List.mem_flatMap, List.mem_map] at hc
  obtain ⟨⟨l, hl, r, hr, rfl⟩, hw⟩ := hc
  simp only [closedFilters, Bool.and_eq_true, List.all_eq_true, List.mem_sublists] at hL hR
  have hkey : leftKey s l = rightKey s r :=
    eq_of_beq (by rw [← wholeAssocTest_append_even hs]; exact hW _ hw)
  have hjoin : ∀ {L R : List (List (List ℕ ⊕ List ℕ × List ℕ))}, l ∈ L → r ∈ R →
      s ++ [LevelUnits.even l r] ∈
        matchByKey (leftKey s) (rightKey s) (fun l r => s ++ [LevelUnits.even l r]) L R := by
    intro L R hlL hrR
    rw [matchByKey_eq _ _ _ wholeAssocTest _ _ fun a b => wholeAssocTest_append_even hs a b]
    exact List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨l, hlL, List.mem_map.2 ⟨r, hrR, rfl⟩⟩, hW _ hw⟩
  have hQL := fun u hu => And.imp_left (fun h => h u (List.Sublist.refl u)) (hL u hu)
  have hQR := fun u hu => And.imp_left (fun h => h u (List.Sublist.refl u)) (hR u hu)
  rw [fastOrbit, reducedSearchFilters_eq]
  dsimp only
  split_ifs
  · refine hjoin (mem_multisets_soloUnits hl hQL fun _ _ h => h) (mem_backMultisets
      (mem_multisets_soloUnits hr hQR fun _ _ h => h) (fun a ha hne => orbitTest_of_prefix hr
        (fun u hu => (hR u hu).1) ha hne) fun rem a d he hd => mayMatch_rightKey hd ?_)
    rw [← he, ← hkey]
    exact List.mem_map_of_mem (f := fun l => (leftKey s l).flatten)
      (mem_multisets_soloUnits hl hQL fun _ _ h => h)
  · refine hjoin (mem_backMultisets (mem_multisets_soloUnits hl hQL fun _ _ h => h)
      (fun a ha hne => orbitTest_of_prefix hl (fun u hu => (hL u hu).1) ha hne)
      fun rem a d he hd => mayMatch_leftKey hd ?_) (mem_multisets_soloUnits hr hQR fun _ _ h => h)
    rw [← he, hkey]
    exact List.mem_map_of_mem (f := fun r => (rightKey s r).flatten)
      (mem_multisets_soloUnits hr hQR fun _ _ h => h)

/-- No child at an even depth under the closed filters of the search is lost. -/
theorem mem_fastOrbit {k p q : ℕ} {c : List LevelUnits} (hs : s.length % 2 = 1)
    (hc : c ∈ children k (closedFilters p q) s) : c ∈ fastOrbit k p q s :=
  mem_fastOrbit_of_filters (fun _ hu => hu) (fun _ hu => hu)
    (fun _ hc => (Bool.and_eq_true_iff.1 hc).1) hs hc

end FarTopology.Subf
