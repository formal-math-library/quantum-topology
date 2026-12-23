import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.TwinLists

/-!
# The associativity tests on states

Through a matching of two graphs the edges of the twisted copies of Ocneanu's four-partite graph
are edges of the two graphs, so the equality of the numbers of paths round the square is a
condition on the rows of a state. Between two depths `n - 1` and `n + 1` it is a condition on each
unit of the depth `n + 1` alone, which prunes the generator; between two vertices of depth `n` it
is a condition on the depths `n - 1`, `n` and `n + 1` together.

## Main results

* `SmallIndexSubfactors.Enumeration.IsTwist`: what the tests need of a matching and of the
  numbers of twisted edges.
* `SmallIndexSubfactors.Enumeration.pairedAssocTest_eq_true`,
  `SmallIndexSubfactors.Enumeration.orbitLeftAssocTest_eq_true`,
  `SmallIndexSubfactors.Enumeration.orbitRightAssocTest_eq_true`,
  `SmallIndexSubfactors.Enumeration.wholeAssocTest_eq_true`: soundness of the four tests.
* `SmallIndexSubfactors.Enumeration.soundFrom_assocFilters`: soundness as filters of the
  generator.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

/-! ### The programs -/

/-- The depth `j` of a state; depth `0` is the self-dual base with its empty row. -/
def levelAt (s : List LevelUnits) : ℕ → LevelUnits
  | 0 => .even [Sum.inl []] [Sum.inl []]
  | j + 1 => s.getD j (.even [] [])

/-- The test on pairs of rows of a new odd depth: the paths to the depth two below. -/
noncomputable def pairedAssocTest (s : List LevelUnits) (u : List (List ℕ × List ℕ)) : Bool :=
  let E := levelAt s s.length
  let m := (levelAt s (s.length - 1)).leftRows.length
  let C := columns (twinList E.leftUnits E.leftRows) m
  let C' := columns (twinList E.rightUnits E.rightRows) m
  u.all fun p => sameDots p.1 p.2 C C'

/-- The test on one unit, with the rows `rows` of the odd depth below it in the other graph, and
the units `units` of the even depth below that. -/
noncomputable def orbitUnitAssocTest (units : List (List ℕ ⊕ List ℕ × List ℕ))
    (rows : List (List ℕ)) (u : List (List ℕ ⊕ List ℕ × List ℕ)) : Bool :=
  let C := columns rows (units.flatMap unitRows).length
  let C' := twinList units C
  u.all fun x => sameDots (x.elim id Prod.fst) (x.elim id Prod.snd) C' C

/-- The test on units of a new even depth of the first graph. -/
noncomputable def orbitLeftAssocTest (s : List LevelUnits)
    (u : List (List ℕ ⊕ List ℕ × List ℕ)) : Bool :=
  orbitUnitAssocTest (levelAt s (s.length - 1)).rightUnits (levelAt s s.length).rightRows u

/-- The test on units of a new even depth of the second graph. -/
noncomputable def orbitRightAssocTest (s : List LevelUnits)
    (u : List (List ℕ ⊕ List ℕ × List ℕ)) : Bool :=
  orbitUnitAssocTest (levelAt s (s.length - 1)).leftUnits (levelAt s s.length).leftRows u

/-- For each vertex of a depth with rows `rows`, its edges to the next depth, of rows `next`,
followed by those to the depth below. -/
noncomputable def fullRows (next rows : List (List ℕ)) : List (List ℕ) :=
  List.zipWith (· ++ ·) (columns next rows.length) rows

/-- The test on the last depth but one of a state: the paths between two vertices of that
depth. -/
noncomputable def wholeAssocTest (s : List LevelUnits) : Bool :=
  let top := levelAt s s.length
  let mid := levelAt s (s.length - 1)
  let X := fullRows top.rightRows mid.rightRows
  let Y := fullRows top.leftRows mid.leftRows
  if s.length = 0 then true
  else if s.length % 2 = 1 then
    gram (twinList mid.rightUnits X) Y == gram X (twinList mid.leftUnits Y)
  else
    let U := top.leftUnits ++ (levelAt s (s.length - 2)).leftUnits
    let U' := top.rightUnits ++ (levelAt s (s.length - 2)).rightUnits
    gram (Y.map (twinList U)) Y == gram X (X.map (twinList U'))

/-- The associativity tests as filters of the generator. -/
noncomputable def assocFilters : StateFilters where
  paired := pairedAssocTest
  orbitLeft := orbitLeftAssocTest
  orbitRight := orbitRightAssocTest
  whole := wholeAssocTest

/-! ### The hypotheses -/

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d d' : ℝ}

/-- The involution of the first graph on all its vertices. -/
def DepthMatching.leftMap (D : DepthMatching G G') (v : V) : V :=
  (D.left (G.depth v) ⟨v, rfl⟩).1

/-- The involution of the second graph on all its vertices. -/
def DepthMatching.rightMap (D : DepthMatching G G') (v : V') : V' :=
  (D.right (G'.depth v) ⟨v, rfl⟩).1

/-- Two vertices of one odd depth are matched. -/
def DepthMatching.Matched (D : DepthMatching G G') (z : V) (z' : V') : Prop :=
  ∃ (n : ℕ) (h : Odd n) (x : {v // G.depth v = n}), x.1 = z ∧ (D.across n h x).1 = z'

/-- The numbers `T` of twisted edges are those of a matching: an edge between matched vertices
and a vertex of even depth is read in the graph of the matched vertex on the other side, and the
two ways round the square have the same numbers of paths. -/
structure IsTwist (D : DepthMatching G G') (T : V' → V → ℕ) : Prop where
  /-- A twisted edge from an odd depth of the second graph is an edge of the first. -/
  twist_left : ∀ (z : V) (z' : V') (w : V), D.Matched z z' → Even (G.depth w) →
    (G.depth w = G.depth z + 1 ∨ G.depth z = G.depth w + 1) →
      T z' w = G.adj (D.leftMap w) z
  /-- A twisted edge to an odd depth of the first graph is an edge of the second. -/
  twist_right : ∀ (z : V) (z' : V') (v : V'), D.Matched z z' → Even (G'.depth v) →
    (G'.depth v = G'.depth z' + 1 ∨ G'.depth z' = G'.depth v + 1) →
      T v z = G'.adj z' (D.rightMap v)
  /-- The numbers of paths agree. -/
  assoc : ∀ (v : V') (w : V) (l : List V) (l' : List V'), l.Nodup → l'.Nodup →
    (∀ x, x ∈ l ↔ (G.depth x = G'.depth v + 1 ∨ G'.depth v = G.depth x + 1) ∧
      (G.depth x = G.depth w + 1 ∨ G.depth w = G.depth x + 1)) →
    (∀ x, x ∈ l' ↔ (G'.depth x = G'.depth v + 1 ∨ G'.depth v = G'.depth x + 1) ∧
      (G'.depth x = G.depth w + 1 ∨ G.depth w = G'.depth x + 1)) →
      (l.map fun x => T v x * G.adj x w).sum = (l'.map fun x => G'.adj v x * T x w).sum

variable {D : DepthMatching G G'}

/-- The involution on all vertices restricts to that of each depth. -/
theorem DepthMatching.leftMap_coe {n : ℕ} (x : {v // G.depth v = n}) :
    D.leftMap x.1 = (D.left n x).1 := by
  obtain ⟨v, rfl⟩ := x
  rfl

/-- The involution on all vertices restricts to that of each depth. -/
theorem DepthMatching.rightMap_coe {n : ℕ} (x : {v // G'.depth v = n}) :
    D.rightMap x.1 = (D.right n x).1 := by
  obtain ⟨v, rfl⟩ := x
  rfl

/-- The involution keeps the depth. -/
theorem DepthMatching.depth_leftMap (v : V) : G.depth (D.leftMap v) = G.depth v :=
  (D.left _ ⟨v, rfl⟩).2

/-- The involution keeps the depth. -/
theorem DepthMatching.depth_rightMap (v : V') : G'.depth (D.rightMap v) = G'.depth v :=
  (D.right _ ⟨v, rfl⟩).2

/-- It is an involution. -/
theorem DepthMatching.leftMap_leftMap (v : V) : D.leftMap (D.leftMap v) = v := by
  rw [show D.leftMap v = (D.left _ ⟨v, rfl⟩).1 from rfl, D.leftMap_coe, D.left_left]

/-- It is an involution. -/
theorem DepthMatching.rightMap_rightMap (v : V') : D.rightMap (D.rightMap v) = v := by
  rw [show D.rightMap v = (D.right _ ⟨v, rfl⟩).1 from rfl, D.rightMap_coe, D.right_right]

/-- Matched vertices have the same, odd, depth. -/
theorem DepthMatching.Matched.depth {z : V} {z' : V'} (h : D.Matched z z') :
    G'.depth z' = G.depth z ∧ Odd (G.depth z) := by
  obtain ⟨n, hn, x, rfl, rfl⟩ := h
  exact ⟨(D.across n hn x).2.trans x.2.symm, x.2.symm ▸ hn⟩

/-- A permutation of an enumerated depth. -/
theorem perm_map_of_involutive {l : List V} {n : ℕ} (hl : IsLevelList G n l) {f : V → V}
    (hf : ∀ v, f (f v) = v) (hd : ∀ v, G.depth (f v) = G.depth v) : (l.map f).Perm l := by
  classical
  refine (List.perm_ext_iff_of_nodup (hl.1.map fun a b h => by rw [← hf a, h, hf b]) hl.1).2
    fun v => ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact (hl.2 _).2 ((hd u).trans ((hl.2 u).1 hu))
  · exact List.mem_map.2 ⟨f v, (hl.2 _).2 ((hd v).trans ((hl.2 v).1 hv)), hf v⟩

/-! ### The depths of a truncation -/

variable {m : ℕ} {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits}

/-- The enumeration one depth below, empty below depth `0`. -/
def belowList {α : Type*} (lv : ℕ → List α) : ℕ → List α
  | 0 => []
  | j + 1 => lv j

/-- The rows of a depth of a truncation. -/
theorem IsTruncationFrom.rows_levelAt
    (h : IsTruncationFrom D m lv lv' s) {j : ℕ} (hj : j ≤ s.length) :
    (levelAt s j).leftRows = (lv j).map (levelRow G (belowList lv j)) ∧
      (levelAt s j).rightRows = (lv' j).map (levelRow G' (belowList lv' j)) := by
  rcases j with _ | i
  · exact ⟨(map_levelRow_nil_of_length_one h.length_left).symm,
      (map_levelRow_nil_of_length_one h.length_right).symm⟩
  · rw [levelAt, List.getD_eq_getElem _ _ (by omega)]
    exact (h.describes i (by omega)).rows_eq

/-- At an even depth of a truncation the exchange of the units is the involution. -/
theorem IsTruncationFrom.twinList_levelAt
    (h : IsTruncationFrom D m lv lv' s) {j : ℕ} (hj : j ≤ s.length) (he : Even j) {α : Type*} :
    (∀ f : V → α, twinList (levelAt s j).leftUnits ((lv j).map f) =
        (lv j).map fun v => f (D.leftMap v)) ∧
      ∀ f : V' → α, twinList (levelAt s j).rightUnits ((lv' j).map f) =
        (lv' j).map fun v => f (D.rightMap v) := by
  classical
  rcases j with _ | i
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h.length_left
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 h.length_right
    have hl := h.isLevelList_left 0 hj
    have hl' := h.isLevelList_right 0 hj
    rw [ha] at hl
    rw [hb] at hl'
    have ha' : D.leftMap a = a := List.mem_singleton.1 ((hl.2 _).2
      ((D.depth_leftMap a).trans ((hl.2 a).1 (List.mem_singleton_self a))))
    have hb' : D.rightMap b = b := List.mem_singleton.1 ((hl'.2 _).2
      ((D.depth_rightMap b).trans ((hl'.2 b).1 (List.mem_singleton_self b))))
    rw [ha, hb]
    exact ⟨fun f => by simp [levelAt, LevelUnits.leftUnits, twinList, ha'],
      fun f => by simp [levelAt, LevelUnits.rightUnits, twinList, hb']⟩
  · have hd := h.describes i (by omega)
    rw [levelAt, List.getD_eq_getElem _ _ (by omega)]
    cases hu : s[i]'(by omega) with
    | odd u =>
      rw [hu] at hd
      obtain ⟨ho, -⟩ := hd
      have := Nat.odd_iff.1 ho
      have := Nat.even_iff.1 he
      have := Nat.even_iff.1 h.even
      omega
    | even l r =>
      rw [hu] at hd
      obtain ⟨-, os, os', hl, hl', rfl, rfl⟩ := hd
      rw [hl, hl']
      refine ⟨fun f => ?_, fun f => ?_⟩
      · rw [List.map_map, List.map_map, LevelUnits.leftUnits,
          twinList_map (D.left_left _)]
        exact List.map_congr_left fun x _ => congrArg f (D.leftMap_coe x).symm
      · rw [List.map_map, List.map_map, LevelUnits.rightUnits,
          twinList_map (D.right_right _)]
        exact List.map_congr_left fun x _ => congrArg f (D.rightMap_coe x).symm

/-- The units of an even depth of a truncation are as long as the depth. -/
theorem IsTruncationFrom.length_units
    (h : IsTruncationFrom D m lv lv' s) {j : ℕ} (hj : j ≤ s.length) (he : Even j) :
    ((levelAt s j).leftUnits.flatMap unitRows).length = (lv j).length ∧
      ((levelAt s j).rightUnits.flatMap unitRows).length = (lv' j).length := by
  have key : (levelAt s j).leftUnits.flatMap unitRows = (levelAt s j).leftRows ∧
      (levelAt s j).rightUnits.flatMap unitRows = (levelAt s j).rightRows := by
    rcases j with _ | i
    · exact ⟨rfl, rfl⟩
    · have hd := h.describes i (by omega)
      rw [levelAt, List.getD_eq_getElem _ _ (by omega)]
      cases hu : s[i]'(by omega) with
      | odd u =>
        rw [hu] at hd
        obtain ⟨ho, -⟩ := hd
        have := Nat.odd_iff.1 ho
        have := Nat.even_iff.1 he
        have := Nat.even_iff.1 h.even
        omega
      | even l r => exact ⟨rfl, rfl⟩
  rw [key.1, key.2, (h.rows_levelAt hj).1, (h.rows_levelAt hj).2, List.length_map,
    List.length_map]
  exact ⟨rfl, rfl⟩

/-- The depth of a recorded depth has the parity of its place in the state. -/
theorem IsTruncationFrom.even_add_iff (h : IsTruncationFrom D m lv lv' s) {j : ℕ} :
    Even (m + j) ↔ Even j := by
  rw [Nat.even_add]
  exact iff_true_left h.even

/-- An odd depth of a truncation consists of matched pairs. -/
theorem IsTruncationFrom.exists_matched (h : IsTruncationFrom D m lv lv' s) {j : ℕ}
    (hj : j ≤ s.length) (ho : Odd j) :
    ∃ P : List (V × V'), lv j = P.map Prod.fst ∧ lv' j = P.map Prod.snd ∧
      ∀ p ∈ P, D.Matched p.1 p.2 := by
  rcases j with _ | i
  · exact absurd ho (by decide)
  · have hd := h.describes i (by omega)
    cases hu : s[i]'(by omega) with
    | even l r =>
      rw [hu] at hd
      have := Nat.even_iff.1 hd.1
      have := Nat.odd_iff.1 ho
      have := Nat.even_iff.1 h.even
      omega
    | odd u =>
      rw [hu] at hd
      obtain ⟨hodd, ws, hl, hl', -⟩ := hd
      refine ⟨ws.map fun x => (x.1, (D.across _ hodd x).1), ?_, ?_, fun p hp => ?_⟩
      · rw [hl, List.map_map]
        rfl
      · rw [hl', List.map_map]
        rfl
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
        exact ⟨_, hodd, x, rfl, rfl⟩

/-! ### Soundness -/

variable {T : V' → V → ℕ}

/-- Soundness of the test at an odd depth. -/
theorem pairedAssocTest_eq_true (hG : G.IsGraded d) (hG' : G'.IsGraded d') (hT : IsTwist D T)
    (h : IsTruncationFrom D m lv lv' s) (hodd' : Odd (m + s.length + 1))
    {u : List (List ℕ × List ℕ)} (hu : ∀ p ∈ u, ∃ w : {v // G.depth v = m + s.length + 1},
      p = (levelRow G (lv s.length) w.1,
        levelRow G' (lv' s.length) (D.across _ hodd' w).1)) :
    pairedAssocTest s u = true := by
  obtain ⟨n, hn⟩ : ∃ n, s.length = n := ⟨_, rfl⟩
  rw [pairedAssocTest, List.all_eq_true]
  intro p hp
  obtain ⟨w, rfl⟩ := hu p hp
  refine sameDots_eq_true ?_
  rcases n with _ | k
  · -- at depth one there is nothing below
    have hs : s = [] := List.length_eq_zero_iff.1 hn
    subst hs
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h.length_left
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 h.length_right
    simp [levelAt, LevelUnits.leftRows, LevelUnits.rightRows, LevelUnits.leftUnits,
      LevelUnits.rightUnits, twinList, columns_eq, unitRows, levelRow, dot, List.range_succ, ha, hb]
  have heven : Even (k + 1) := by
    rw [← hn, ← h.even_add_iff]
    exact Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hodd')
  have hme : Even (m + (k + 1)) := h.even_add_iff.2 heven
  obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := k) (by omega)
    (Nat.not_even_iff_odd.1 (Nat.even_add_one.1 heven))
  have hl := h.isLevelList_left (k + 1) (by omega)
  have hl' := h.isLevelList_right (k + 1) (by omega)
  have hk := h.isLevelList_left k (by omega)
  have hk' := h.isLevelList_right k (by omega)
  have hrows := h.rows_levelAt (j := k + 1) (by omega)
  have htw := h.twinList_levelAt (j := k + 1) (by omega) heven (α := List ℕ)
  simp only [hn, Nat.add_sub_cancel]
  rw [(h.rows_levelAt (j := k) (by omega)).1, List.length_map, hrows.1, hrows.2,
    htw.1, htw.2]
  change (columns _ (lv k).length).map (dot ((lv (k + 1)).map fun y => G.adj y w.1)) =
    (columns _ (lv k).length).map (dot ((lv' (k + 1)).map fun y => G'.adj y (D.across _ hodd' w).1))
  conv_rhs => rw [show (lv k).length = (lv' k).length by rw [hP, hP']; simp]
  rw [show (lv (k + 1)).map (fun v => levelRow G (belowList lv (k + 1)) (D.leftMap v)) =
      ((lv (k + 1)).map D.leftMap).map (levelRow G (lv k)) by rw [List.map_map]; rfl,
    show (lv' (k + 1)).map (fun v => levelRow G' (belowList lv' (k + 1)) (D.rightMap v)) =
      ((lv' (k + 1)).map D.rightMap).map (levelRow G' (lv' k)) by rw [List.map_map]; rfl,
    columns_map_levelRow, columns_map_levelRow]
  rw [hP, hP', List.map_map, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun z hz => ?_
  simp only [Function.comp_apply, List.map_map, dot_map]
  have hm := hPm z hz
  have hdz : G.depth z.1 = m + k := (hk.2 _).1 (hP ▸ List.mem_map.2 ⟨z, hz, rfl⟩)
  have hdz' : G'.depth z.2 = m + k := hm.depth.1.trans hdz
  have hwd : G.depth w.1 = m + k + 2 := by have := w.2; omega
  have hwm : D.Matched w.1 (D.across _ hodd' w).1 := ⟨_, hodd', w, rfl, rfl⟩
  have hwd' : G'.depth (D.across _ hodd' w).1 = m + k + 2 := hwm.depth.1.trans hwd
  have key := hT.assoc z.2 w.1 (lv (k + 1)) (lv' (k + 1)) hl.1 hl'.1
    (fun x => by rw [hl.2, hdz', hwd]; omega) (fun x => by rw [hl'.2, hdz', hwd]; omega)
  have e1 : ((lv (k + 1)).map fun y => T z.2 y * G.adj y w.1) =
      (lv (k + 1)).map fun y => G.adj y w.1 * G.adj z.1 (D.leftMap y) :=
    List.map_congr_left fun y hy => by
      have hyd := (hl.2 y).1 hy
      rw [hT.twist_left z.1 z.2 y hm (hyd.symm ▸ hme) (by omega), hG.adj_comm (D.leftMap y),
        mul_comm]
  have e2 : ((lv' (k + 1)).map fun y => G'.adj z.2 y * T y w.1) =
      (lv' (k + 1)).map fun y =>
        G'.adj (D.rightMap y) (D.across _ hodd' w).1 * G'.adj z.2 y :=
    List.map_congr_left fun y hy => by
      have hyd := (hl'.2 y).1 hy
      rw [hT.twist_right w.1 _ y hwm (hyd.symm ▸ hme) (by omega),
        hG'.adj_comm (D.across _ hodd' w).1, mul_comm]
  rw [e1, e2] at key
  refine key.trans ?_
  have hperm := (perm_map_of_involutive hl' D.rightMap_rightMap D.depth_rightMap).map
    fun y => G'.adj (D.rightMap y) (D.across _ hodd' w).1 * G'.adj z.2 y
  rw [← hperm.sum_eq, List.map_map]
  simp only [Function.comp_def, D.rightMap_rightMap]

/-- Soundness of the test at an even depth of the first graph. -/
theorem orbitLeftAssocTest_eq_true (hG : G.IsGraded d) (hG' : G'.IsGraded d') (hT : IsTwist D T)
    (h : IsTruncationFrom D m lv lv' s) (heven : Even (m + s.length + 1))
    {u : List (List ℕ ⊕ List ℕ × List ℕ)} (hu : ∀ x ∈ u, ∃ w : V, G.depth w = m + s.length + 1 ∧
      x.elim id Prod.fst = levelRow G (lv s.length) w ∧
      x.elim id Prod.snd = levelRow G (lv s.length) (D.leftMap w)) :
    orbitLeftAssocTest s u = true := by
  obtain ⟨k, hn⟩ : ∃ k, s.length = k + 1 := ⟨s.length - 1, by
    have := Nat.even_iff.1 h.even
    have := Nat.even_iff.1 heven
    omega⟩
  have hodd : Odd (k + 1) := by
    rw [← hn, ← Nat.not_even_iff_odd, ← h.even_add_iff, ← Nat.even_add_one]
    exact heven
  have hke : Even k := Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hodd)
  have hmk : Even (m + k) := h.even_add_iff.2 hke
  obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := k + 1) (by omega) hodd
  have hl := h.isLevelList_left (k + 1) (by omega)
  have hl' := h.isLevelList_right (k + 1) (by omega)
  have hk' := h.isLevelList_right k (by omega)
  rw [orbitLeftAssocTest, orbitUnitAssocTest, List.all_eq_true]
  intro x hx
  obtain ⟨w, hw, hfst, hsnd⟩ := hu x hx
  refine sameDots_eq_true ?_
  rw [hfst, hsnd]
  simp only [hn, Nat.add_sub_cancel]
  rw [(h.length_units (j := k) (by omega) hke).2,
    (h.rows_levelAt (j := k + 1) (by omega)).2, show belowList lv' (k + 1) = lv' k from rfl,
    columns_map_levelRow, (h.twinList_levelAt (j := k) (by omega) hke).2]
  simp only [levelRow, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  simp only [Function.comp_apply, hP, hP', List.map_map, dot_map]
  have hid : G'.depth i = m + k := (hk'.2 i).1 hi
  have hwd : G.depth w = m + k + 2 := by omega
  have key := hT.assoc i w (lv (k + 1)) (lv' (k + 1)) hl.1 hl'.1
    (fun y => by rw [hl.2, hid, hwd]; omega) (fun y => by rw [hl'.2, hid, hwd]; omega)
  rw [hP, hP', List.map_map, List.map_map] at key
  refine Eq.trans ?_ (key.trans ?_)
  · refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    simp only [Function.comp_apply]
    have hzd : G'.depth z.2 = m + (k + 1) := (hl'.2 _).1 (hP' ▸ List.mem_map.2 ⟨z, hz, rfl⟩)
    rw [hT.twist_right z.1 z.2 i (hPm z hz) (hid.symm ▸ hmk) (by omega),
      hG'.adj_comm z.2, mul_comm]
  · refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    simp only [Function.comp_apply]
    have hzd : G.depth z.1 = m + (k + 1) := (hl.2 _).1 (hP ▸ List.mem_map.2 ⟨z, hz, rfl⟩)
    rw [hT.twist_left z.1 z.2 w (hPm z hz) (hwd.symm ▸ (by
      rw [Nat.even_add]; simpa using hmk)) (by omega), hG.adj_comm (D.leftMap w), mul_comm]

/-- Soundness of the test at an even depth of the second graph. -/
theorem orbitRightAssocTest_eq_true (hG : G.IsGraded d) (hG' : G'.IsGraded d') (hT : IsTwist D T)
    (h : IsTruncationFrom D m lv lv' s) (heven : Even (m + s.length + 1))
    {u : List (List ℕ ⊕ List ℕ × List ℕ)} (hu : ∀ x ∈ u, ∃ w : V', G'.depth w = m + s.length + 1 ∧
      x.elim id Prod.fst = levelRow G' (lv' s.length) w ∧
      x.elim id Prod.snd = levelRow G' (lv' s.length) (D.rightMap w)) :
    orbitRightAssocTest s u = true := by
  obtain ⟨k, hn⟩ : ∃ k, s.length = k + 1 := ⟨s.length - 1, by
    have := Nat.even_iff.1 h.even
    have := Nat.even_iff.1 heven
    omega⟩
  have hodd : Odd (k + 1) := by
    rw [← hn, ← Nat.not_even_iff_odd, ← h.even_add_iff, ← Nat.even_add_one]
    exact heven
  have hke : Even k := Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hodd)
  have hmk : Even (m + k) := h.even_add_iff.2 hke
  obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := k + 1) (by omega) hodd
  have hl := h.isLevelList_left (k + 1) (by omega)
  have hl' := h.isLevelList_right (k + 1) (by omega)
  have hk := h.isLevelList_left k (by omega)
  rw [orbitRightAssocTest, orbitUnitAssocTest, List.all_eq_true]
  intro x hx
  obtain ⟨v, hv, hfst, hsnd⟩ := hu x hx
  refine sameDots_eq_true ?_
  rw [hfst, hsnd]
  simp only [hn, Nat.add_sub_cancel]
  rw [(h.length_units (j := k) (by omega) hke).1,
    (h.rows_levelAt (j := k + 1) (by omega)).1, show belowList lv (k + 1) = lv k from rfl,
    columns_map_levelRow, (h.twinList_levelAt (j := k) (by omega) hke).1]
  simp only [levelRow, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  simp only [Function.comp_apply, hP, hP', List.map_map, dot_map]
  have hjd : G.depth j = m + k := (hk.2 j).1 hj
  have hvd : G'.depth v = m + k + 2 := by omega
  have hev : Even (G'.depth v) := by
    rw [hvd, Nat.even_add]
    simpa using hmk
  have key := hT.assoc v j (lv (k + 1)) (lv' (k + 1)) hl.1 hl'.1
    (fun y => by rw [hl.2, hvd, hjd]; omega) (fun y => by rw [hl'.2, hvd, hjd]; omega)
  rw [hP, hP', List.map_map, List.map_map] at key
  refine Eq.trans ?_ (key.symm.trans ?_)
  · refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    simp only [Function.comp_apply]
    have hzd : G.depth z.1 = m + (k + 1) := (hl.2 _).1 (hP ▸ List.mem_map.2 ⟨z, hz, rfl⟩)
    rw [hT.twist_left z.1 z.2 j (hPm z hz) (hjd.symm ▸ hmk) (by omega), hG'.adj_comm v z.2]
  · refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    simp only [Function.comp_apply]
    have hzd : G'.depth z.2 = m + (k + 1) := (hl'.2 _).1 (hP' ▸ List.mem_map.2 ⟨z, hz, rfl⟩)
    rw [hT.twist_right z.1 z.2 v (hPm z hz) hev (by omega), hG.adj_comm j z.1]

/-- The lists of edges to the two neighbouring depths. -/
theorem fullRows_map_levelRow {W : Type*} (H : WGraph W) (h : ∀ a b, H.adj a b = H.adj b a)
    (next mid below : List W) :
    fullRows (next.map (levelRow H mid)) (mid.map (levelRow H below)) =
      mid.map fun v => (next ++ below).map fun x => H.adj v x := by
  rw [fullRows, List.length_map, columns_map_levelRow, List.zipWith_map, List.zipWith_self]
  refine List.map_congr_left fun v _ => ?_
  rw [List.map_append]
  congr 1
  exact List.map_congr_left fun x _ => h x v

/-- Three consecutive recorded depths: the outer two are the neighbours of the middle one. -/
theorem nodup_append_of_isLevelList {W : Type*} {H : WGraph W} {lo hi : List W} {n : ℕ}
    (hlo : IsLevelList H n lo) (hhi : IsLevelList H (n + 2) hi) :
    (hi ++ lo).Nodup ∧ ∀ x, x ∈ hi ++ lo ↔ H.depth x = n + 2 ∨ H.depth x = n := by
  refine ⟨List.nodup_append.2 ⟨hhi.1, hlo.1, fun a ha b hb hab => ?_⟩, fun x => ?_⟩
  · have := (hhi.2 a).1 ha
    have := (hlo.2 b).1 hb
    subst hab
    omega
  · rw [List.mem_append, hhi.2, hlo.2]

/-- Soundness of the test on a whole state. -/
theorem wholeAssocTest_eq_true (hG : G.IsGraded d) (hG' : G'.IsGraded d') (hT : IsTwist D T)
    (h : IsTruncationFrom D m lv lv' s) : wholeAssocTest s = true := by
  obtain ⟨n, hn⟩ : ∃ n, s.length = n := ⟨_, rfl⟩
  rcases n with _ | k
  · simp [wholeAssocTest, hn]
  have htop := h.rows_levelAt (j := k + 1) (by omega)
  have hmid := h.rows_levelAt (j := k) (by omega)
  have hk := h.isLevelList_left k (by omega)
  have hk' := h.isLevelList_right k (by omega)
  simp only [wholeAssocTest, hn, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, htop.1, htop.2,
    hmid.1, hmid.2]
  rw [show belowList lv (k + 1) = lv k from rfl, show belowList lv' (k + 1) = lv' k from rfl,
    fullRows_map_levelRow G hG.adj_comm, fullRows_map_levelRow G' hG'.adj_comm]
  rcases k with _ | i
  · -- around the single vertex at the bottom both sides are the same sums
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h.length_left
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 h.length_right
    simp [ha, hb, levelAt, LevelUnits.leftUnits, LevelUnits.rightUnits, twinList]
  obtain ⟨hnd, hmem⟩ := nodup_append_of_isLevelList (h.isLevelList_left i (by omega))
    (h.isLevelList_left (i + 1 + 1) (by omega))
  obtain ⟨hnd', hmem'⟩ := nodup_append_of_isLevelList (h.isLevelList_right i (by omega))
    (h.isLevelList_right (i + 1 + 1) (by omega))
  rcases Nat.even_or_odd (i + 1) with hke | hko
  · have hodd : Odd (i + 1 + 1) := hke.add_one
    have hmk : Even (m + (i + 1)) := h.even_add_iff.2 hke
    rw [if_pos (Nat.odd_iff.1 hodd), beq_iff_eq]
    obtain ⟨P, hP, hP', hPm⟩ : ∃ P : List (V × V'),
        lv (i + 1 + 1) ++ lv i = P.map Prod.fst ∧
        lv' (i + 1 + 1) ++ lv' i = P.map Prod.snd ∧ ∀ p ∈ P, D.Matched p.1 p.2 := by
      obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := i + 1 + 1) (by omega) hodd
      obtain ⟨Q, hQ, hQ', hQm⟩ := h.exists_matched (j := i) (by omega)
        (Nat.not_even_iff_odd.1 (Nat.even_add_one.1 hke))
      exact ⟨P ++ Q, by simp [hP, hQ], by simp [hP', hQ'],
        fun p hp => (List.mem_append.1 hp).elim (hPm p) (hQm p)⟩
    rw [(h.twinList_levelAt (j := i + 1) (by omega) hke).1,
      (h.twinList_levelAt (j := i + 1) (by omega) hke).2]
    simp only [gram_eq, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp_apply]
    refine List.map_congr_left fun b hb => ?_
    simp only [Function.comp_apply, belowList, hP, hP', List.map_map, dot_map]
    have hid := (hk'.2 a).1 ha
    have hjd := (hk.2 b).1 hb
    have key := hT.assoc a b _ _ hnd hnd' (fun x => by rw [hmem, hid, hjd]; omega)
      (fun x => by rw [hmem', hid, hjd]; omega)
    rw [hP, hP', List.map_map, List.map_map] at key
    refine Eq.trans ?_ (key.trans ?_)
    · refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
      simp only [Function.comp_apply]
      have hz' : z.2 ∈ lv' (i + 1 + 1) ++ lv' i := hP' ▸ List.mem_map.2 ⟨z, hz, rfl⟩
      have := (hmem' _).1 hz'
      rw [hT.twist_right z.1 z.2 a (hPm z hz) (hid.symm ▸ hmk) (by omega),
        hG'.adj_comm z.2, hG.adj_comm z.1]
    · refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
      simp only [Function.comp_apply]
      have hz' : z.1 ∈ lv (i + 1 + 1) ++ lv i := hP ▸ List.mem_map.2 ⟨z, hz, rfl⟩
      have := (hmem _).1 hz'
      rw [hT.twist_left z.1 z.2 b (hPm z hz) (hjd.symm ▸ hmk) (by omega)]
  · have heven : Even (i + 1 + 1) := hko.add_one
    rw [if_neg (by rw [Nat.even_iff.1 heven]; omega), beq_iff_eq]
    have hie : Even i := Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hko)
    have hme : Even (m + (i + 1 + 1)) := h.even_add_iff.2 heven
    have hmi : Even (m + i) := h.even_add_iff.2 hie
    obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := i + 1) (by omega) hko
    have htwl : ∀ f : V → ℕ,
        twinList ((levelAt s (i + 1 + 1)).leftUnits ++ (levelAt s i).leftUnits)
          ((lv (i + 1 + 1) ++ lv i).map f) =
        (lv (i + 1 + 1) ++ lv i).map fun x => f (D.leftMap x) := fun f => by
      rw [List.map_append, twinList_append _ _ _ _ (by
          rw [List.length_map, (h.length_units (j := i + 1 + 1) (by omega) heven).1]),
        (h.twinList_levelAt (j := i + 1 + 1) (by omega) heven).1,
        (h.twinList_levelAt (j := i) (by omega) hie).1, List.map_append]
    have htwr : ∀ f : V' → ℕ,
        twinList ((levelAt s (i + 1 + 1)).rightUnits ++ (levelAt s i).rightUnits)
          ((lv' (i + 1 + 1) ++ lv' i).map f) =
        (lv' (i + 1 + 1) ++ lv' i).map fun x => f (D.rightMap x) := fun f => by
      rw [List.map_append, twinList_append _ _ _ _ (by
          rw [List.length_map, (h.length_units (j := i + 1 + 1) (by omega) heven).2]),
        (h.twinList_levelAt (j := i + 1 + 1) (by omega) heven).2,
        (h.twinList_levelAt (j := i) (by omega) hie).2, List.map_append]
    simp only [gram_eq, List.map_map, hP, hP', show i + 1 + 1 - 2 = i by omega,
      show belowList lv (i + 1) = lv i from rfl, show belowList lv' (i + 1) = lv' i from rfl,
      Function.comp_def, htwl, htwr]
    refine List.map_congr_left fun a ha => List.map_congr_left fun b hb => ?_
    rw [dot_map, dot_map]
    have hbd : G.depth b.1 = m + (i + 1) := (hk.2 _).1 (hP ▸ List.mem_map.2 ⟨b, hb, rfl⟩)
    have had : G'.depth a.2 = m + (i + 1) := (hk'.2 _).1 (hP' ▸ List.mem_map.2 ⟨a, ha, rfl⟩)
    have had' : G.depth a.1 = m + (i + 1) := (hk.2 _).1 (hP ▸ List.mem_map.2 ⟨a, ha, rfl⟩)
    have hbd' : G'.depth b.2 = m + (i + 1) := (hk'.2 _).1 (hP' ▸ List.mem_map.2 ⟨b, hb, rfl⟩)
    have key := hT.assoc a.2 b.1 _ _ hnd hnd' (fun x => by rw [hmem, had, hbd]; omega)
      (fun x => by rw [hmem', had, hbd]; omega)
    refine Eq.trans ?_ (key.trans ?_)
    · refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      have hxd : G.depth x = m + i + 2 ∨ G.depth x = m + i := (hmem x).1 hx
      rw [hT.twist_left a.1 a.2 x (hPm a ha)
          (by rcases hxd with h' | h'
              · rw [h', Nat.add_assoc]; exact hme
              · rw [h']; exact hmi) (by omega),
        hG.adj_comm (D.leftMap x), hG.adj_comm x b.1]
    · refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      have hxd : G'.depth x = m + i + 2 ∨ G'.depth x = m + i := (hmem' x).1 hx
      rw [hT.twist_right b.1 b.2 x (hPm b hb)
          (by rcases hxd with h' | h'
              · rw [h', Nat.add_assoc]; exact hme
              · rw [h']; exact hmi) (by omega)]

open Classical in
/-- The units of selected orbits are those of their vertices. -/
theorem exists_of_mem_perm_orbitUnit {n : ℕ} {prev : List V}
    {f : V → V} {os : List {v // G.depth v = n}} {τ : {v // G.depth v = n} → {v // G.depth v = n}}
    (hτ : ∀ x, f x.1 = (τ x).1) {u : List (List ℕ ⊕ List ℕ × List ℕ)}
    (hu : u.Perm (os.map (orbitUnit τ fun v => levelRow G prev v.1))) :
    ∀ x ∈ u, ∃ w : V, G.depth w = n ∧ x.elim id Prod.fst = levelRow G prev w ∧
      x.elim id Prod.snd = levelRow G prev (f w) := by
  intro x hx
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 (hu.subset hx)
  refine ⟨v.1, v.2, ?_⟩
  rw [hτ v, orbitUnit]
  split_ifs with hfix
  · rw [hfix]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- **Soundness of the associativity filters.** -/
theorem soundFrom_assocFilters (hG : G.IsGraded d) (hG' : G'.IsGraded d') (hT : IsTwist D T) :
    assocFilters.SoundFrom D m where
  paired lv lv' s h hodd ws _ u hu :=
    pairedAssocTest_eq_true hG hG' hT h hodd fun p hp => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 (hu.subset hp)
      exact ⟨w, rfl⟩
  orbitLeft lv lv' s h he os _ u hu :=
    orbitLeftAssocTest_eq_true hG hG' hT h he
      (exists_of_mem_perm_orbitUnit (fun x => D.leftMap_coe x) hu)
  orbitRight lv lv' s h he os _ u hu :=
    orbitRightAssocTest_eq_true hG hG' hT h he
      (exists_of_mem_perm_orbitUnit (fun x => D.rightMap_coe x) hu)
  whole lv lv' s h := wholeAssocTest_eq_true hG hG' hT h

end SmallIndexSubfactors.Enumeration
