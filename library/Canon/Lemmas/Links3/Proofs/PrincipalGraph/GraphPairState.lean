import Canon.Lemmas.Links3.Proofs.PrincipalGraph.GraphPairRecord
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityTest

/-!
# Weeds and states of the enumeration

The enumeration of pairs of principal graphs writes down a pair depth by depth, in a list of
`LevelUnits`, and `IsTruncationFrom` says that such a state records two graphs with a matching of
their vertices from some even depth on. The official data of a finite graph pair are the same data.
If a state writes down a finite graph pair `P`, it records exactly the translated extensions of `P`.

## Main definitions

* `Published3.Links.GraphPairRecord.IsStateOf`: a state writes down a finite graph pair.
* `Published3.Links.GraphPairRecord.IsMatchingOf`: a matching is the duality of a graph pair.

## Main results

* `Published3.Links.GraphPairRecord.isTranslatedExtension_iff`: weeds and states.
-/

namespace Published3.Links.GraphPairRecord

open FiniteGraphPair SmallIndexSubfactors.Enumeration Subfactor.Gap

universe u

/-- The state writes down an odd depth here. -/
def isOddLevel : LevelUnits → Bool
  | .odd _ => true
  | .even _ _ => false

/-- The state `s` of the enumeration writes down the finite graph pair `P`. -/
structure IsStateOf (s : List LevelUnits) (P : FiniteGraphPair) : Prop where
  /-- The rows of the first graph. -/
  rows_true : P.rows true = s.map LevelUnits.leftRows
  /-- The rows of the second graph. -/
  rows_false : P.rows false = s.map LevelUnits.rightRows
  /-- The odd depths are written down as such. -/
  odd : ∀ i (hi : i < s.length), isOddLevel s[i] = decide (Even i)
  /-- The duals at the even depths of the first graph. -/
  duals_true : ∀ i ≤ s.length, Even i → (P.duals true).getD (i / 2) [] =
    (twinList (levelAt s i).leftUnits (List.range (levelAt s i).leftRows.length)).map (· + 1)
  /-- The duals at the even depths of the second graph. -/
  duals_false : ∀ i ≤ s.length, Even i → (P.duals false).getD (i / 2) [] =
    (twinList (levelAt s i).rightUnits (List.range (levelAt s i).rightRows.length)).map (· + 1)

/-- The exchange of the units commutes with a change of the entries. -/
theorem twinList_map_comm {α α' β : Type*} (f : α → α') :
    ∀ (U : List (β ⊕ β × β)) (l : List α), twinList U (l.map f) = (twinList U l).map f
  | [], l => by cases l <;> rfl
  | .inl _ :: U, [] => rfl
  | .inl _ :: U, a :: l => congrArg (f a :: ·) (twinList_map_comm f U l)
  | .inr _ :: U, [] => rfl
  | .inr _ :: U, [a] => rfl
  | .inr _ :: U, a :: b :: l => congrArg (fun l => f b :: f a :: l) (twinList_map_comm f U l)

/-- The exchange of the units keeps the length. -/
theorem length_twinList {α β : Type*} :
    ∀ (U : List (β ⊕ β × β)) (l : List α), (twinList U l).length = l.length
  | [], l => by cases l <;> rfl
  | .inl _ :: U, [] => rfl
  | .inl _ :: U, _ :: l => congrArg (· + 1) (length_twinList U l)
  | .inr _ :: U, [] => rfl
  | .inr _ :: U, [_] => rfl
  | .inr _ :: U, _ :: _ :: l => congrArg (· + 2) (length_twinList U l)

/-- The exchange of the units, from the places that it gives to the entries. -/
theorem getElem?_twinList {α β : Type*} (U : List (β ⊕ β × β)) (l : List α) {j : ℕ}
    (hj : j < l.length) : (twinList U l)[j]? =
      l[((twinList U (List.range l.length)).map (· + 1)).getD j 0 - 1]? := by
  have key : (twinList U l).map some = (twinList U (List.range l.length)).map (l[·]?) := by
    rw [← twinList_map_comm, ← twinList_map_comm]
    exact congrArg _ (List.ext_getElem (by simp) fun i hi hi' => by simp)
  have hj' : j < (twinList U (List.range l.length)).length := by
    rwa [length_twinList, List.length_range]
  have h := congrArg (fun l => l[j]?) key
  simp only [List.getElem?_map] at h
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem (by rwa [length_twinList])] at h
  rw [List.getElem?_eq_getElem (by rwa [length_twinList])]
  exact Option.some_injective _ h

/-- A list on which an involution exchanges the entries of the units comes from representatives of
its orbits. -/
theorem exists_orbitList {α β : Type*} [DecidableEq α] {τ : α → α} {key : α → β} :
    ∀ {U : List (β ⊕ β × β)} {l : List α}, l.Nodup → l.map key = U.flatMap unitRows →
      l.map τ = twinList U l →
      ∃ os : List α, l = os.flatMap (orbitList τ) ∧ U = os.map (orbitUnit τ key)
  | [], l, _, hkey, _ => ⟨[], by simpa using hkey, rfl⟩
  | .inl r :: U, [], _, hkey, _ => by simp [unitRows] at hkey
  | .inl r :: U, a :: l, hl, hkey, hτ => by
    simp only [List.map_cons, List.flatMap_cons, unitRows, List.cons_append, List.nil_append,
      List.cons.injEq, twinList] at hkey hτ
    obtain ⟨os, h, h'⟩ := exists_orbitList (List.nodup_cons.1 hl).2 hkey.2 hτ.2
    exact ⟨a :: os, by simp [orbitList, hτ.1, ← h], by simp [orbitUnit, hτ.1, hkey.1, ← h']⟩
  | .inr r :: U, [], _, hkey, _ => by simp [unitRows] at hkey
  | .inr r :: U, [a], _, hkey, _ => by simp [unitRows] at hkey
  | .inr r :: U, a :: b :: l, hl, hkey, hτ => by
    simp only [List.map_cons, List.flatMap_cons, unitRows, List.cons_append, List.nil_append,
      List.cons.injEq, twinList] at hkey hτ
    have hl' := List.nodup_cons.1 hl
    have hba : b ≠ a := fun h => hl'.1 (h ▸ List.mem_cons_self)
    obtain ⟨os, h, h'⟩ := exists_orbitList (List.nodup_cons.1 hl'.2).2 hkey.2.2 hτ.2.2
    exact ⟨a :: os, by simp [orbitList, hτ.1, hba, ← h],
      by simp [orbitUnit, hτ.1, hba, hkey.1, hkey.2.1, ← h']⟩

variable {W : Bool → Type u} {Γ : GraphPair W} {P : FiniteGraphPair} {t : ℕ} {s : List LevelUnits}

/-- The rows of a record are those of the finite graph pair. -/
theorem IsRecord.rows_eq {c : ∀ s, ℕ → W s} {lv : ∀ s, ℕ → List (W s)} (h : IsRecord P Γ t c lv)
    {b : Bool} {i : ℕ} (hi : i < (P.rows b).length) :
    (lv b (i + 1)).map (fun w => (lv b i).map fun p => (Γ.graph b).adj p w) =
      (P.rows b).getD i [] := by
  have hlen := h.length_eq b (i + 1) hi
  refine List.ext_getElem ((List.length_map _).trans hlen) fun j hj hj' => ?_
  have hrow := (P.row_ne_zero b i hi _ (List.getElem_mem hj')).1
  rw [List.getElem_map]
  refine List.ext_getElem ((List.length_map _).trans ((h.length_eq b i hi.le).trans hrow.symm))
    fun k hk hk' => ?_
  rw [List.getElem_map, h.adj b i hi k j _ _ (List.getElem?_eq_getElem _)
    (List.getElem?_eq_getElem _), FiniteGraphPair.edges, List.getD_eq_getElem _ _ hj',
    List.getD_eq_getElem _ _ hk']

/-- The matching `D` of two graphs is the duality of the graph pair `Γ`. -/
structure IsMatchingOf {G : WGraph (W true)} {G' : WGraph (W false)} (D : DepthMatching G G')
    (Γ : GraphPair W) : Prop where
  /-- The depths of the first graph. -/
  depth_true : ∀ v, G.depth v = Γ.depth true v
  /-- The depths of the second graph. -/
  depth_false : ∀ v, G'.depth v = Γ.depth false v
  /-- The edges of the first graph. -/
  adj_true : ∀ v w, G.adj v w = (Γ.graph true).adj v w
  /-- The edges of the second graph. -/
  adj_false : ∀ v w, G'.adj v w = (Γ.graph false).adj v w
  /-- The duals of the vertices of even depth of the first graph. -/
  dual_true : ∀ v, Even (G.depth v) → Γ.dual ⟨true, v⟩ = ⟨true, D.leftMap v⟩
  /-- The duals of the vertices of even depth of the second graph. -/
  dual_false : ∀ v, Even (G'.depth v) → Γ.dual ⟨false, v⟩ = ⟨false, D.rightMap v⟩
  /-- The duals of the vertices of odd depth. -/
  dual_across : ∀ v w, D.Matched v w → Γ.dual ⟨true, v⟩ = ⟨false, w⟩

variable {G : WGraph (W true)} {G' : WGraph (W false)} {D : DepthMatching G G'}
  {c : ∀ s, ℕ → W s} {lv : ∀ s, ℕ → List (W s)}

/-- The duals of the vertices of an even depth of a record, for a state of `P`. -/
theorem IsRecord.map_dual_eq (h : IsRecord P Γ t c lv) {b : Bool} {i : ℕ}
    (hi : i ≤ (P.rows b).length) (he : Even i) {τ : W b → W b}
    (hτ : ∀ v ∈ lv b i, Γ.dual ⟨b, v⟩ = ⟨b, τ v⟩) {U : List (List ℕ ⊕ List ℕ × List ℕ)}
    (hU : (P.duals b).getD (i / 2) [] =
      (twinList U (List.range (lv b i).length)).map (· + 1)) :
    (lv b i).map τ = twinList U (lv b i) := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map]
  rcases lt_or_ge j (lv b i).length with hj | hj
  · rw [getElem?_twinList U _ hj, ← hU, List.getElem?_eq_getElem hj]
    obtain ⟨w, hw, hw'⟩ := h.even b i hi he j _ (List.getElem?_eq_getElem hj)
    have := (hτ _ (List.getElem_mem hj)).symm.trans hw'
    exact (congrArg some (eq_of_heq (Sigma.mk.inj this).2)).trans hw.symm
  · rw [List.getElem?_eq_none hj, List.getElem?_eq_none (by rwa [length_twinList])]
    rfl

/-- A list with entries that have a property, as a list of the subtype. -/
theorem exists_subtype_list {α : Type*} {p : α → Prop} {l : List α} (h : ∀ v ∈ l, p v) :
    ∃ ws : List {v // p v}, l = ws.map Subtype.val :=
  ⟨l.attachWith p h, (List.attachWith_map_subtype_val h).symm⟩

section Describes

variable {V V' : Type*} {H : WGraph V} {H' : WGraph V'} {M : DepthMatching H H'} {n : ℕ}
  {prev next : List V} {prev' next' : List V'}

/-- An odd depth is described by the rows of its vertices if those at the same places are
matched. -/
theorem describesLevel_odd (hn : Odd (n + 1)) (hl : IsLevelList H (n + 1) next)
    (hlen : next'.length = next.length)
    (hm : ∀ (j : ℕ) v w, next[j]? = some v → next'[j]? = some w → M.Matched v w)
    {u : List (List ℕ × List ℕ)} (hrow : u.map Prod.fst = next.map (levelRow H prev))
    (hrow' : u.map Prod.snd = next'.map (levelRow H' prev')) :
    DescribesLevel M n prev prev' next next' (.odd u) := by
  obtain ⟨ws, rfl⟩ := exists_subtype_list fun v hv => (hl.2 v).1 hv
  obtain rfl : next' = ws.map fun v => (M.across _ hn v).1 := by
    rw [List.length_map] at hlen
    refine List.ext_getElem (by rwa [List.length_map]) fun j hj hj' => ?_
    obtain ⟨k, hk, x, hx, hx'⟩ := hm j ws[j].1 next'[j]
      (by rw [List.getElem?_map, List.getElem?_eq_getElem (hlen ▸ hj)]; rfl)
      (List.getElem?_eq_getElem hj)
    obtain rfl : k = n + 1 := x.2.symm.trans ((congrArg H.depth hx).trans ws[j].2)
    rw [List.getElem_map, ← Subtype.ext hx, hx']
  rw [List.map_map] at hrow hrow'
  exact ⟨hn, ws, rfl, rfl, (List.map_id' u).symm.trans (List.zip_map'.symm.trans
    ((congrArg₂ List.zip hrow hrow').trans List.zip_map'))⟩

/-- An even depth is described by units if these give the rows and the involutions. -/
theorem describesLevel_even (hn : Even (n + 1)) (hl : IsLevelList H (n + 1) next)
    (hl' : IsLevelList H' (n + 1) next') {l r : List (List ℕ ⊕ List ℕ × List ℕ)}
    (hrow : l.flatMap unitRows = next.map (levelRow H prev))
    (hrow' : r.flatMap unitRows = next'.map (levelRow H' prev'))
    (hτ : next.map M.leftMap = twinList l next) (hτ' : next'.map M.rightMap = twinList r next') :
    DescribesLevel M n prev prev' next next' (.even l r) := by
  classical
  obtain ⟨ws, hws⟩ := exists_subtype_list fun v hv => (hl.2 v).1 hv
  obtain ⟨ws', hws'⟩ := exists_subtype_list fun v hv => (hl'.2 v).1 hv
  have key : ws.map (M.left (n + 1)) = twinList l ws := by
    refine List.map_injective_iff.2 Subtype.val_injective ?_
    rw [← twinList_map_comm, ← hws, ← hτ, hws, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => (M.leftMap_coe x).symm
  have key' : ws'.map (M.right (n + 1)) = twinList r ws' := by
    refine List.map_injective_iff.2 Subtype.val_injective ?_
    rw [← twinList_map_comm, ← hws', ← hτ', hws', List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => (M.rightMap_coe x).symm
  obtain ⟨os, hos, hos₂⟩ := exists_orbitList (key := fun v => levelRow H prev v.1)
    (List.Nodup.of_map _ (hws ▸ hl.1))
    ((List.map_map.symm.trans (congrArg _ hws.symm)).trans hrow.symm) key
  obtain ⟨os', hos', hos₂'⟩ := exists_orbitList (key := fun v => levelRow H' prev' v.1)
    (List.Nodup.of_map _ (hws' ▸ hl'.1))
    ((List.map_map.symm.trans (congrArg _ hws'.symm)).trans hrow'.symm) key'
  exact ⟨hn, os, os', hws.trans (congrArg _ hos), hws'.trans (congrArg _ hos'), hos₂, hos₂'⟩

end Describes

/-- **From a record to a truncation.** -/
theorem IsRecord.isTruncationFrom (h : IsRecord P Γ t c lv) (hs : IsStateOf s P)
    (hD : IsMatchingOf D Γ) : IsTruncationFrom D (2 * t) (lv true) (lv false) s := by
  have hl : (P.rows true).length = s.length := by rw [hs.rows_true, List.length_map]
  have hl' : (P.rows false).length = s.length := by rw [hs.rows_false, List.length_map]
  have hlev (i : ℕ) (hi : i ≤ s.length) : IsLevelList G (2 * t + i) (lv true i) :=
    ⟨h.nodup true i (hl ▸ hi), fun v => by
      rw [hD.depth_true]
      exact h.mem_iff true i (hl ▸ hi) v⟩
  have hlev' (i : ℕ) (hi : i ≤ s.length) : IsLevelList G' (2 * t + i) (lv false i) :=
    ⟨h.nodup false i (hl' ▸ hi), fun v => by
      rw [hD.depth_false]
      exact h.mem_iff false i (hl' ▸ hi) v⟩
  refine ⟨even_two_mul t, h.length_eq true 0 (Nat.zero_le _), h.length_eq false 0 (Nat.zero_le _),
    hlev, hlev', fun i hi => ?_⟩
  have hrow : s[i].leftRows = (lv true (i + 1)).map (levelRow G (lv true i)) := by
    have := h.rows_eq (b := true) (hl ▸ hi)
    rw [hs.rows_true, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at this
    refine this.symm.trans (List.map_congr_left fun w _ => List.map_congr_left fun p _ => ?_)
    exact (hD.adj_true p w).symm
  have hrow' : s[i].rightRows = (lv false (i + 1)).map (levelRow G' (lv false i)) := by
    have := h.rows_eq (b := false) (hl' ▸ hi)
    rw [hs.rows_false, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at this
    refine this.symm.trans (List.map_congr_left fun w _ => List.map_congr_left fun p _ => ?_)
    exact (hD.adj_false p w).symm
  have hodd := hs.odd i hi
  cases hu : s[i] with
  | odd u =>
    rw [hu] at hodd hrow hrow'
    have he : Even i := of_decide_eq_true hodd.symm
    have ho : Odd (2 * t + i + 1) := ((even_two_mul t).add he).add_one
    have ho' : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using he
    refine describesLevel_odd ho (hlev (i + 1) hi) ?_ (fun j v w hv hw => ?_) hrow hrow'
    · rw [h.length_eq false (i + 1) (hl' ▸ hi), ← P.levelSize_odd (i + 1) (by omega) ho',
        ← h.length_eq true (i + 1) (hl ▸ hi)]
    · obtain ⟨w', hw', hd⟩ := h.odd true (i + 1) (hl ▸ hi) ho' j v hv
      obtain rfl : w' = w := Option.some_injective _ (hw'.symm.trans hw)
      have hx := ((hlev (i + 1) hi).2 v).1 (List.mem_of_getElem? hv)
      refine ⟨_, ho, ⟨v, hx⟩, rfl, ?_⟩
      exact eq_of_heq (Sigma.mk.inj ((hD.dual_across _ _ ⟨_, ho, ⟨v, hx⟩, rfl, rfl⟩).symm.trans
        hd)).2
  | even l r =>
    rw [hu] at hodd hrow hrow'
    have he : Even (i + 1) := Nat.even_add_one.2 (of_decide_eq_false hodd.symm)
    have hn : Even (2 * t + (i + 1)) := (even_two_mul t).add he
    have hat : levelAt s (i + 1) = .even l r := (List.getD_eq_getElem _ _ hi).trans hu
    have hd := hs.duals_true (i + 1) hi he
    have hd' := hs.duals_false (i + 1) hi he
    rw [hat, hrow, List.length_map] at hd
    rw [hat, hrow', List.length_map] at hd'
    exact describesLevel_even hn (hlev (i + 1) hi) (hlev' (i + 1) hi) hrow hrow'
      (h.map_dual_eq (hl ▸ hi) he (fun v hv => hD.dual_true v
        ((((hlev (i + 1) hi).2 v).1 hv).symm ▸ hn)) hd)
      (h.map_dual_eq (hl' ▸ hi) he (fun v hv => hD.dual_false v
        ((((hlev' (i + 1) hi).2 v).1 hv).symm ▸ hn)) hd')

/-- **From a truncation to a record.** -/
theorem IsRecord.of_isTruncationFrom (hs : IsStateOf s P) (hD : IsMatchingOf D Γ)
    (hc : G.IsChainOf (2 * t + 1) (c true)) (hc' : G'.IsChainOf (2 * t + 1) (c false))
    (h : IsTruncationFrom D (2 * t) (lv true) (lv false) s) : IsRecord P Γ t c lv := by
  have hl : (P.rows true).length = s.length := by rw [hs.rows_true, List.length_map]
  have hl' : (P.rows false).length = s.length := by rw [hs.rows_false, List.length_map]
  have hrow (i : ℕ) (hi : i < s.length) :
      (P.rows true).getD i [] = (lv true (i + 1)).map (levelRow G (lv true i)) := by
    rw [hs.rows_true, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    exact (h.describes i hi).rows_eq.1
  have hrow' (i : ℕ) (hi : i < s.length) :
      (P.rows false).getD i [] = (lv false (i + 1)).map (levelRow G' (lv false i)) := by
    rw [hs.rows_false, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    exact (h.describes i hi).rows_eq.2
  have hlen (b) (i : ℕ) (hi : i ≤ (P.rows b).length) :
      (lv b i).length = levelSize (P.rows b) i := by
    rcases i with - | i <;> cases b
    · exact h.length_right
    · exact h.length_left
    · rw [levelSize, hrow' i (by omega), List.length_map]
    · rw [levelSize, hrow i (by omega), List.length_map]
  have hadj {V : Type u} {H : WGraph V} {prev next : List V} {j j' : ℕ} {p w : V}
      (hp : prev[j]? = some p) (hw : next[j']? = some w) :
      ((next.map (levelRow H prev)).getD j' []).getD j 0 = H.adj p w := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, hw]
    change ((levelRow H prev w)[j]?).getD 0 = _
    rw [levelRow, List.getElem?_map, hp]
    rfl
  have hplace {V : Type u} {L : List V} {U : List (List ℕ ⊕ List ℕ × List ℕ)} {τ : V → V} {j : ℕ}
      {v : V} {d : List ℕ} (hU : twinList U L = L.map τ) (hv : L[j]? = some v)
      (hd : d = (twinList U (List.range L.length)).map (· + 1)) :
      L[d.getD j 0 - 1]? = some (τ v) := by
    rw [hd, ← getElem?_twinList U L (List.getElem?_eq_some_iff.1 hv).1, hU, List.getElem?_map, hv]
    rfl
  have hn₀ {i : ℕ} (he : Even i) : Even (2 * t + i) := (even_two_mul t).add he
  refine ⟨fun b k hk v => ?_, fun b k hk => ?_, fun b i hi => ?_, fun b i hi v => ?_, hlen,
    fun b i hi j j' p w hp hw => ?_, fun b i hi hn j v hv => ?_, fun b i hi he j v hv => ?_⟩
  · cases b
    · have := hc'.1 k (by omega)
      rw [← hD.depth_false]
      exact ⟨this.2 v, fun h => h ▸ this.1⟩
    · have := hc.1 k (by omega)
      rw [← hD.depth_true]
      exact ⟨this.2 v, fun h => h ▸ this.1⟩
  · cases b
    · exact (hD.adj_false _ _).symm.trans (hc'.2 k (by omega))
    · exact (hD.adj_true _ _).symm.trans (hc.2 k (by omega))
  · cases b
    · exact (h.isLevelList_right i (hl' ▸ hi)).1
    · exact (h.isLevelList_left i (hl ▸ hi)).1
  · cases b
    · rw [← hD.depth_false]
      exact (h.isLevelList_right i (hl' ▸ hi)).2 v
    · rw [← hD.depth_true]
      exact (h.isLevelList_left i (hl ▸ hi)).2 v
  · cases b
    · rw [FiniteGraphPair.edges, hrow' i (hl' ▸ hi), hadj hp hw, hD.adj_false]
    · rw [FiniteGraphPair.edges, hrow i (hl ▸ hi), hadj hp hw, hD.adj_true]
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => hn (h0 ▸ .zero)
    have hi' : i < s.length := by cases b; exacts [hl' ▸ hi, hl ▸ hi]
    have hodd := hs.odd i hi'
    have hd := h.describes i hi'
    cases hu : s[i] with
    | even l r =>
      rw [hu] at hodd
      exact absurd (Nat.even_add_one.2 (of_decide_eq_false hodd.symm)) hn
    | odd u =>
      rw [hu] at hd
      obtain ⟨ho, ws, hws, hws', -⟩ := hd
      cases b
      · rw [hws', List.getElem?_map, Option.map_eq_some_iff] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        refine ⟨x.1, (congrArg (·[j]?) hws).trans (by rw [List.getElem?_map, hx]; rfl), ?_⟩
        rw [← hD.dual_across _ _ ⟨_, ho, x, rfl, rfl⟩, Γ.dual_dual]
        rfl
      · rw [hws, List.getElem?_map, Option.map_eq_some_iff] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        exact ⟨_, (congrArg (·[j]?) hws').trans (by rw [List.getElem?_map, hx]; rfl),
          hD.dual_across _ _ ⟨_, ho, x, rfl, rfl⟩⟩
  · have hi' : i ≤ s.length := by cases b; exacts [hl' ▸ hi, hl ▸ hi]
    have hdepth := hn₀ he
    have hr := h.rows_levelAt hi'
    cases b
    · have ht := (h.twinList_levelAt hi' he).2 id
      rw [List.map_id] at ht
      have hd := hs.duals_false i hi' he
      rw [hr.2, List.length_map] at hd
      exact ⟨_, hplace ht hv hd, hD.dual_false v (((h.isLevelList_right i hi').2 v).1
        (List.mem_of_getElem? hv) ▸ hdepth)⟩
    · have ht := (h.twinList_levelAt hi' he).1 id
      rw [List.map_id] at ht
      have hd := hs.duals_true i hi' he
      rw [hr.1, List.length_map] at hd
      exact ⟨_, hplace ht hv hd, hD.dual_true v (((h.isLevelList_left i hi').2 v).1
        (List.mem_of_getElem? hv) ▸ hdepth)⟩

/-- The two graphs are chains up to some even depth, and the state `s` records them from there
on. -/
def IsRecordedBy {V V' : Type*} {H : WGraph V} {H' : WGraph V'} (M : DepthMatching H H')
    (s : List LevelUnits) : Prop :=
  ∃ (t : ℕ) (c : ℕ → V) (c' : ℕ → V') (lv : ℕ → List V) (lv' : ℕ → List V'),
    H.IsChainOf (2 * t + 1) c ∧ H'.IsChainOf (2 * t + 1) c' ∧ IsTruncationFrom M (2 * t) lv lv' s

/-- **Weeds and states.** Let `s` be the state of the enumeration that writes down a finite graph
pair `P`. The translated extensions of `P` are the graph pairs that `s` records above some even
depth. -/
theorem isTranslatedExtension_iff (hs : IsStateOf s P) (hD : IsMatchingOf D Γ)
    (hne : ∀ b, levelSize (P.rows b) s.length ≠ 0) :
    P.toGraphPair.IsTranslatedExtension Γ ↔ IsRecordedBy D s := by
  have hl : (P.rows true).length = s.length := by rw [hs.rows_true, List.length_map]
  have hl' : (P.rows false).length = s.length := by rw [hs.rows_false, List.length_map]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨c, lv, h⟩ := exists_isRecord (fun b => by cases b; exacts [hl' ▸ hne _, hl ▸ hne _]) ht
    refine ⟨t, c true, c false, lv true, lv false, ⟨fun k hk => ?_, fun k hk => ?_⟩,
      ⟨fun k hk => ?_, fun k hk => ?_⟩, h.isTruncationFrom hs hD⟩
    · have := h.chain true k (Nat.le_of_lt_succ hk)
      simp only [hD.depth_true]
      exact ⟨(this _).2 rfl, fun v => (this v).1⟩
    · exact (hD.adj_true _ _).trans (h.chain_adj true k (Nat.lt_of_succ_lt_succ hk))
    · have := h.chain false k (Nat.le_of_lt_succ hk)
      simp only [hD.depth_false]
      exact ⟨(this _).2 rfl, fun v => (this v).1⟩
    · exact (hD.adj_false _ _).trans (h.chain_adj false k (Nat.lt_of_succ_lt_succ hk))
  · rintro ⟨t, c, c', lv, lv', hc, hc', h⟩
    exact ⟨t, (IsRecord.of_isTruncationFrom (c := fun b => match b with | true => c | false => c')
      (lv := fun b => match b with | true => lv | false => lv') hs hD hc hc' h).isExtension
        (hl.trans hl'.symm)⟩

end Published3.Links.GraphPairRecord
