import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.FastChildren

/-!
# The paths round the square at a new odd depth

The associativity test on a state with a new odd depth says that the numbers of paths agree at
the pairs of entries that the two ways round the square identify. These numbers are additive in
the pairs of rows of the new depth, so part of a depth that passes bounds the rest.

## Main results

* `FarTopology.Subf.pathCount_eq_of_wholeAssocTest`: the test gives equal numbers of paths.
* `FarTopology.Subf.mayBalance_of_prefix`: a first part of such a depth may balance.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

/-- The exchange commutes with maps. -/
theorem twinList_map_comm {α β γ : Type*} (f : α → γ) :
    ∀ (us : List (β ⊕ β × β)) (l : List α), twinList us (l.map f) = (twinList us l).map f
  | [], l => by simp [twinList]
  | Sum.inl _ :: us, [] => by simp [twinList]
  | Sum.inl _ :: us, a :: l => by simp [twinList, twinList_map_comm f us l]
  | Sum.inr _ :: us, [] => by simp [twinList]
  | Sum.inr _ :: us, [a] => by simp [twinList]
  | Sum.inr _ :: us, a :: b :: l => by simp [twinList, twinList_map_comm f us l]

/-- The exchange permutes. -/
theorem twinList_perm {α β : Type*} :
    ∀ (us : List (β ⊕ β × β)) (l : List α), (twinList us l).Perm l
  | [], l => by simp [twinList]
  | Sum.inl _ :: us, [] => by simp [twinList]
  | Sum.inl _ :: us, a :: l => by simpa [twinList] using twinList_perm us l
  | Sum.inr _ :: us, [] => by simp [twinList]
  | Sum.inr _ :: us, [a] => by simp [twinList]
  | Sum.inr _ :: us, a :: b :: l => by
    simpa [twinList] using (List.Perm.swap a b _).trans (((twinList_perm us l).cons b).cons a)

/-- The product of appended lists. -/
theorem dot_append : ∀ (a b a' b' : List ℕ), a.length = a'.length →
    dot (a ++ b) (a' ++ b') = dot a a' + dot b b'
  | [], _, [], _, _ => (Nat.zero_add _).symm
  | x :: a, b, y :: a', b', h => by
    show x * y + dot (a ++ b) (a' ++ b') = x * y + dot a a' + dot b b'
    rw [dot_append a b a' b' (Nat.succ_inj.1 h), Nat.add_assoc]

/-- The rows with their edges to the next depth, position by position. -/
theorem fullRows_eq (next rows : List (List ℕ)) :
    fullRows next rows = (List.range rows.length).map fun i =>
      next.map (fun r => r.getD i 0) ++ rows.getD i [] := by
  refine List.ext_getElem (by simp [fullRows, columns_eq]) fun i h h' => ?_
  simp only [List.length_map, List.length_range] at h'
  simp [fullRows, columns_eq, List.getElem?_eq_getElem h']

/-- **Equal numbers of paths round the square.** If the state with the new odd depth `l` passes
the associativity test, the numbers of paths agree at the identified entries. -/
theorem pathCount_eq_of_wholeAssocTest {s : List LevelUnits} {l : List (List ℕ × List ℕ)}
    (hs : s.length % 2 = 0) (h : wholeAssocTest (s ++ [LevelUnits.odd l]) = true) :
    ∀ e ∈ squarePairs (levelAt s s.length),
      pathCount (levelAt s s.length) l e.1 = pathCount (levelAt s s.length) l e.2 := by
  have hlen : (s ++ [LevelUnits.odd l]).length = s.length + 1 := by simp
  simp only [wholeAssocTest, hlen, levelAt_append_singleton, Nat.add_sub_cancel,
    levelAt_append s _ le_rfl, Nat.succ_ne_zero, if_false,
    show (s.length + 1) % 2 = 1 by omega, if_true, beq_iff_eq] at h
  intro e he
  set mid := levelAt s s.length with hmid
  simp only [squarePairs, List.mem_flatMap, List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, k, hk, rfl⟩ := he
  simp only [fullRows_eq, gram_eq, twinList_map_comm, List.map_map] at h
  generalize hS : twinList mid.rightUnits (List.range mid.rightRows.length) = S at h
  generalize hS' : twinList mid.leftUnits (List.range mid.leftRows.length) = S' at h
  have hlS : S.length = mid.rightRows.length := by
    rw [← hS, (twinList_perm _ _).length_eq, List.length_range]
  have hlS' : S'.length = mid.leftRows.length := by
    rw [← hS', (twinList_perm _ _).length_eq, List.length_range]
  have hjk := congrArg (fun K : List (List ℕ) => (K.getD j []).getD k 0) h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Function.comp_def,
    List.getElem?_eq_getElem (hlS.symm ▸ hj : j < S.length),
    List.getElem?_eq_getElem (hlS'.symm ▸ hk : k < S'.length),
    List.getElem?_range hj, List.getElem?_range hk, Option.map_some, Option.getD_some,
    show (LevelUnits.odd l).leftRows = l.map Prod.fst from rfl,
    show (LevelUnits.odd l).rightRows = l.map Prod.snd from rfl] at hjk
  rw [dot_append _ _ _ _ (by simp), dot_append _ _ _ _ (by simp)] at hjk
  simp only [List.map_map, Function.comp_def, dot_map, ← List.getD_eq_getElem?_getD] at hjk
  simpa [pathCount, List.getD_eq_getElem, hS, hS', hlS, hlS', hj, hk] using hjk

/-- The numbers of paths are additive in the pairs. -/
theorem pathCount_append (mid : LevelUnits) (p d : List (List ℕ × List ℕ)) (a : ℕ × ℕ) :
    pathCount mid (p ++ d) a =
      pathCount mid p a + (d.map fun x => x.2.getD a.1 0 * x.1.getD a.2 0).sum := by
  simp only [pathCount, List.map_append, List.sum_append]
  omega

/-- **Part of a balanced depth may balance**, as long as the pairs still to be added are among
those that remain. -/
theorem mayBalance_of_prefix {mid : LevelUnits} {rem p d : List (List ℕ × List ℕ)}
    (hd : ∀ x ∈ d, x ∈ rem)
    (h : ∀ e ∈ squarePairs mid, pathCount mid (p ++ d) e.1 = pathCount mid (p ++ d) e.2) :
    mayBalance mid rem p = true := by
  have key : ∀ a b, pathCount mid (p ++ d) a = pathCount mid (p ++ d) b →
      addsPaths rem a = true ∨ pathCount mid p b ≤ pathCount mid p a := by
    intro a b hab
    by_cases ha : addsPaths rem a = true
    · exact .inl ha
    · refine .inr ?_
      simp only [addsPaths, List.any_eq_true, not_exists, not_and, bne_iff_ne,
        not_not] at ha
      rw [pathCount_append, pathCount_append, List.sum_eq_zero (l := d.map _) fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact ha x (hd x hx)] at hab
      omega
  simp only [mayBalance, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  exact fun e he => ⟨key e.1 e.2 (h e he), key e.2 e.1 (h e he).symm⟩

end FarTopology.Subf
