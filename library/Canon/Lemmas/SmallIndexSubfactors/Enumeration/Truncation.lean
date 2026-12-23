import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Children
import Mathlib.Algebra.Group.Nat.Even

/-!
# Truncations of a pair of graphs with matched depths

Two weighted graded graphs are matched as a principal graph and its dual are: at every depth an
involution of each graph, at every odd depth a bijection of the vertices of the two graphs. A
state records both graphs up to some depth, an odd depth as pairs of rows, an even depth as the
units of the two involutions. States and their children do not see the depth `m` they start
from, as long as it is even and has one vertex in each graph; `m = 0` is the base. The step lemma
says that the truncation one depth further is, in some order, among the children of a truncation,
for any filters that every truncation passes.

## Main results

* `SmallIndexSubfactors.Enumeration.exists_child_from`: the step lemma.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

/-- One depth of a state: pairs of rows at an odd depth, units of the two graphs at an even
one. -/
inductive LevelUnits
  /-- An odd depth: the rows of the matched vertices of the two graphs. -/
  | odd (units : List (List ℕ × List ℕ))
  /-- An even depth: the units of the involution of each graph. -/
  | even (left right : List (List ℕ ⊕ List ℕ × List ℕ))
deriving DecidableEq

/-- The units of the first graph at an even depth of a state. -/
def LevelUnits.leftUnits : LevelUnits → List (List ℕ ⊕ List ℕ × List ℕ)
  | .odd _ => []
  | .even l _ => l

/-- The units of the second graph at an even depth of a state. -/
def LevelUnits.rightUnits : LevelUnits → List (List ℕ ⊕ List ℕ × List ℕ)
  | .odd _ => []
  | .even _ r => r

/-- The rows of the first graph at a depth of a state. -/
def LevelUnits.leftRows : LevelUnits → List (List ℕ)
  | .odd u => u.map Prod.fst
  | .even l _ => l.flatMap unitRows

/-- The rows of the second graph at a depth of a state. -/
def LevelUnits.rightRows : LevelUnits → List (List ℕ)
  | .odd u => u.map Prod.snd
  | .even _ r => r.flatMap unitRows

/-- The rows of the first graph at the last depth of a state; at depth `0` the empty row of the
base. -/
def topLeft (s : List LevelUnits) : List (List ℕ) :=
  (s.getLast?.map LevelUnits.leftRows).getD [[]]

/-- The rows of the second graph at the last depth of a state; at depth `0` the empty row of the
base. -/
def topRight (s : List LevelUnits) : List (List ℕ) :=
  (s.getLast?.map LevelUnits.rightRows).getD [[]]

/-- The tests used by the generator: on part of a new odd depth, on part of a new even depth of
either graph, and on a finished state. -/
structure StateFilters where
  /-- The test on part of a new odd depth. -/
  paired : List LevelUnits → List (List ℕ × List ℕ) → Bool
  /-- The test on part of a new even depth of the first graph. -/
  orbitLeft : List LevelUnits → List (List ℕ ⊕ List ℕ × List ℕ) → Bool
  /-- The test on part of a new even depth of the second graph. -/
  orbitRight : List LevelUnits → List (List ℕ ⊕ List ℕ × List ℕ) → Bool
  /-- The test on a state with its new depth complete. -/
  whole : List LevelUnits → Bool

/-- The states one depth further: `s` has depths `1` to `s.length`. -/
noncomputable def children (k : ℕ) (F : StateFilters) (s : List LevelUnits) :
    List (List LevelUnits) :=
  (if s.length % 2 = 0 then
      (pairedChildren k (F.paired s) (topLeft s) (topRight s)).map fun u => s ++ [.odd u]
    else (orbitChildren k (F.orbitLeft s) (topLeft s)).flatMap fun l =>
      (orbitChildren k (F.orbitRight s) (topRight s)).map fun r => s ++ [.even l r]).filter F.whole

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d d' : ℝ} {k : ℕ}

/-- A matching of two graded graphs in the manner of duality: involutions of each depth of either
graph and a bijection of the vertices of each odd depth. -/
structure DepthMatching (G : WGraph V) (G' : WGraph V') where
  /-- The involution of a depth of the first graph. -/
  left : ∀ n, {v // G.depth v = n} → {v // G.depth v = n}
  /-- It is an involution. -/
  left_left : ∀ n v, left n (left n v) = v
  /-- The involution of a depth of the second graph. -/
  right : ∀ n, {v // G'.depth v = n} → {v // G'.depth v = n}
  /-- It is an involution. -/
  right_right : ∀ n v, right n (right n v) = v
  /-- The bijection at an odd depth. -/
  across : ∀ n, Odd n → ({v // G.depth v = n} ≃ {v // G'.depth v = n})

open Classical in
/-- A depth `n + 1` of a state describes the enumerations `next`, `next'` of that depth over the
enumerations `prev`, `prev'` of depth `n`, in the order that the matching gives. -/
def DescribesLevel (D : DepthMatching G G') (n : ℕ) (prev : List V) (prev' : List V')
    (next : List V) (next' : List V') : LevelUnits → Prop
  | .odd u => ∃ (h : Odd (n + 1)) (ws : List {v // G.depth v = n + 1}),
      next = ws.map Subtype.val ∧ next' = ws.map (fun v => (D.across (n + 1) h v).1) ∧
        u = ws.map fun v => (levelRow G prev v.1, levelRow G' prev' (D.across (n + 1) h v).1)
  | .even l r => Even (n + 1) ∧
      ∃ (os : List {v // G.depth v = n + 1}) (os' : List {v // G'.depth v = n + 1}),
        next = (os.flatMap (orbitList (D.left (n + 1)))).map Subtype.val ∧
        next' = (os'.flatMap (orbitList (D.right (n + 1)))).map Subtype.val ∧
        l = os.map (orbitUnit (D.left (n + 1)) fun v => levelRow G prev v.1) ∧
        r = os'.map (orbitUnit (D.right (n + 1)) fun v => levelRow G' prev' v.1)

/-- The state records the two graphs from depth `m` on, where both have one vertex, in the orders
`lv`, `lv'` of their depths. -/
structure IsTruncationFrom (D : DepthMatching G G') (m : ℕ) (lv : ℕ → List V) (lv' : ℕ → List V')
    (s : List LevelUnits) : Prop where
  /-- The offset is even. -/
  even : Even m
  /-- The first graph has one vertex at depth `m`. -/
  length_left : (lv 0).length = 1
  /-- The second graph has one vertex at depth `m`. -/
  length_right : (lv' 0).length = 1
  /-- The depths of the first graph are enumerated. -/
  isLevelList_left : ∀ i, i ≤ s.length → IsLevelList G (m + i) (lv i)
  /-- The depths of the second graph are enumerated. -/
  isLevelList_right : ∀ i, i ≤ s.length → IsLevelList G' (m + i) (lv' i)
  /-- Each depth is described. -/
  describes : ∀ i (hi : i < s.length),
    DescribesLevel D (m + i) (lv i) (lv' i) (lv (i + 1)) (lv' (i + 1)) s[i]

open Classical in
/-- Every truncation recorded from an even depth `m`, with some vertices or orbits of its next
depth, passes the tests. -/
structure StateFilters.SoundFrom (F : StateFilters) (D : DepthMatching G G') (m : ℕ) : Prop where
  /-- Soundness of the test at an odd depth. -/
  paired : ∀ lv lv' s, IsTruncationFrom D m lv lv' s → ∀ h : Odd (m + s.length + 1),
    ∀ ws : List {v // G.depth v = m + s.length + 1}, ws.Nodup →
      ∀ u : List (List ℕ × List ℕ), u.Perm (ws.map fun v => (levelRow G (lv s.length) v.1,
        levelRow G' (lv' s.length) (D.across _ h v).1)) → F.paired s u = true
  /-- Soundness of the test at an even depth of the first graph. -/
  orbitLeft : ∀ lv lv' s, IsTruncationFrom D m lv lv' s → Even (m + s.length + 1) →
    ∀ os : List {v // G.depth v = m + s.length + 1},
      (os.flatMap (orbitList (D.left _))).Nodup → ∀ u,
      u.Perm (os.map (orbitUnit (D.left _) fun v => levelRow G (lv s.length) v.1)) →
        F.orbitLeft s u = true
  /-- Soundness of the test at an even depth of the second graph. -/
  orbitRight : ∀ lv lv' s, IsTruncationFrom D m lv lv' s → Even (m + s.length + 1) →
    ∀ os : List {v // G'.depth v = m + s.length + 1},
      (os.flatMap (orbitList (D.right _))).Nodup → ∀ u,
      u.Perm (os.map (orbitUnit (D.right _) fun v => levelRow G' (lv' s.length) v.1)) →
        F.orbitRight s u = true
  /-- Soundness of the test on whole states. -/
  whole : ∀ lv lv' s, IsTruncationFrom D m lv lv' s → F.whole s = true

/-- The rows of a described depth are the rows of its vertices. -/
theorem DescribesLevel.rows_eq {D : DepthMatching G G'} {n : ℕ} {prev next : List V}
    {prev' next' : List V'} {u : LevelUnits} (h : DescribesLevel D n prev prev' next next' u) :
    u.leftRows = next.map (levelRow G prev) ∧ u.rightRows = next'.map (levelRow G' prev') := by
  cases u with
  | odd l =>
    obtain ⟨_, ws, rfl, rfl, rfl⟩ := h
    simp only [LevelUnits.leftRows, LevelUnits.rightRows, List.map_map]
    exact ⟨rfl, rfl⟩
  | even l r =>
    obtain ⟨-, os, os', rfl, rfl, rfl, rfl⟩ := h
    simp only [LevelUnits.leftRows, LevelUnits.rightRows, flatMap_unitRows_map_orbitUnit,
      List.map_map]
    exact ⟨rfl, rfl⟩

/-- The rows of a one-vertex level to no vertices below: one empty row. -/
theorem map_levelRow_nil_of_length_one {W : Type*} {H : WGraph W} {l : List W}
    (h : l.length = 1) : l.map (levelRow H []) = [[]] := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h
  rfl

/-- The last depth of a translated truncation as the generator reads it. -/
theorem IsTruncationFrom.exists_below {D : DepthMatching G G'} {m : ℕ} {lv : ℕ → List V}
    {lv' : ℕ → List V'} {s : List LevelUnits} (h : IsTruncationFrom D m lv lv' s) :
    ∃ below below', below.Nodup ∧ below'.Nodup ∧
      (∀ u ∈ below, G.depth u + 1 = m + s.length) ∧
      (∀ u ∈ below', G'.depth u + 1 = m + s.length) ∧
      topLeft s = (lv s.length).map (levelRow G below) ∧
      topRight s = (lv' s.length).map (levelRow G' below') := by
  rcases List.eq_nil_or_concat s with rfl | ⟨t, u, rfl⟩
  · exact ⟨[], [], List.nodup_nil, List.nodup_nil, by simp, by simp,
      (map_levelRow_nil_of_length_one h.length_left).symm,
      (map_levelRow_nil_of_length_one h.length_right).symm⟩
  · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at *
    have hlen : t.length < (t ++ [u]).length := by simp
    have hdesc := h.describes t.length hlen
    rw [List.getElem_concat_length rfl] at hdesc
    have hl := h.isLevelList_left t.length hlen.le
    have hr := h.isLevelList_right t.length hlen.le
    refine ⟨lv t.length, lv' t.length, hl.1, hr.1,
      fun v hv => by rw [(hl.2 v).1 hv, Nat.add_assoc],
      fun v hv => by rw [(hr.2 v).1 hv, Nat.add_assoc], ?_, ?_⟩
    · rw [topLeft, List.getLast?_concat, Option.map_some, Option.getD_some, hdesc.rows_eq.1]
    · rw [topRight, List.getLast?_concat, Option.map_some, Option.getD_some, hdesc.rows_eq.2]

open Classical in
/-- A translated truncation is extended by a further depth. -/
theorem IsTruncationFrom.concat {D : DepthMatching G G'} {m : ℕ} {lv : ℕ → List V}
    {lv' : ℕ → List V'} {s : List LevelUnits} (h : IsTruncationFrom D m lv lv' s)
    {next : List V} {next' : List V'} (hnext : IsLevelList G (m + s.length + 1) next)
    (hnext' : IsLevelList G' (m + s.length + 1) next') {u : LevelUnits}
    (hu : DescribesLevel D (m + s.length) (lv s.length) (lv' s.length) next next' u) :
    IsTruncationFrom D m (Function.update lv (s.length + 1) next)
      (Function.update lv' (s.length + 1) next') (s ++ [u]) where
  even := h.even
  length_left := by rw [Function.update_of_ne (Nat.succ_ne_zero _).symm]; exact h.length_left
  length_right := by rw [Function.update_of_ne (Nat.succ_ne_zero _).symm]; exact h.length_right
  isLevelList_left i hi := by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hie : i = s.length + 1
    · subst hie; rw [Function.update_self]; exact hnext
    · rw [Function.update_of_ne hie]; exact h.isLevelList_left i (by omega)
  isLevelList_right i hi := by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hie : i = s.length + 1
    · subst hie; rw [Function.update_self]; exact hnext'
    · rw [Function.update_of_ne hie]; exact h.isLevelList_right i (by omega)
  describes i hi := by
    rw [List.length_append, List.length_singleton] at hi
    rw [Function.update_of_ne (show i ≠ s.length + 1 by omega),
      Function.update_of_ne (show i ≠ s.length + 1 by omega)]
    by_cases his : i = s.length
    · subst his
      rw [Function.update_self, Function.update_self, List.getElem_concat_length rfl]
      exact hu
    · rw [Function.update_of_ne (show i + 1 ≠ s.length + 1 by omega),
        Function.update_of_ne (show i + 1 ≠ s.length + 1 by omega),
        List.getElem_append_left (show i < s.length by omega)]
      exact h.describes i (by omega)

/-- **The step lemma at an offset.** The truncation one depth further is among the children. -/
theorem exists_child_from (hG : G.IsGraded d) (hG' : G'.IsGraded d') (hk : d ^ 2 < k + 1)
    (hk' : d' ^ 2 < k + 1) {D : DepthMatching G G'} {F : StateFilters} {m : ℕ}
    (hF : F.SoundFrom D m) {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits}
    (h : IsTruncationFrom D m lv lv' s) :
    ∃ s' ∈ children k F s, ∃ lv₁ lv₁', IsTruncationFrom D m lv₁ lv₁' s' ∧
      ∀ i, i ≤ s.length → lv₁ i = lv i ∧ lv₁' i = lv' i := by
  classical
  obtain ⟨below, below', hb, hb', hd, hd', htop, htop'⟩ := h.exists_below
  have hprev := h.isLevelList_left s.length le_rfl
  have hprev' := h.isLevelList_right s.length le_rfl
  obtain ⟨j, hj⟩ := h.even
  have hkeep : ∀ (next : List V) (next' : List V') (i : ℕ), i ≤ s.length →
      Function.update lv (s.length + 1) next i = lv i ∧
        Function.update lv' (s.length + 1) next' i = lv' i := fun next next' i hi =>
    ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩
  by_cases hpar : s.length % 2 = 0
  · have hodd : Odd (m + s.length + 1) := Nat.odd_iff.2 (by omega)
    obtain ⟨ws, hn, hn', hmem⟩ := exists_mem_pairedChildren hG hG' hk hk' hprev hprev' hb hb'
      hd hd' (D.across _ hodd) (Q := F.paired s)
      fun ws hws u hu => hF.paired lv lv' s h hodd ws hws u hu
    have ht := h.concat hn hn' (u := .odd _) ⟨hodd, ws, rfl, rfl, rfl⟩
    refine ⟨_, List.mem_filter.2 ⟨?_, hF.whole _ _ _ ht⟩, _, _, ht, hkeep _ _⟩
    rw [if_pos hpar, htop, htop']
    exact List.mem_map.2 ⟨_, hmem, rfl⟩
  · have heven : Even (m + s.length + 1) := Nat.even_iff.2 (by omega)
    obtain ⟨os, hn, hmem⟩ := exists_mem_orbitChildren hG hk hprev hb hd (D.left_left _)
      (Q := F.orbitLeft s) fun os hos u hu => hF.orbitLeft lv lv' s h heven os hos u hu
    obtain ⟨os', hn', hmem'⟩ := exists_mem_orbitChildren hG' hk' hprev' hb' hd'
      (D.right_right _) (Q := F.orbitRight s)
      fun os hos u hu => hF.orbitRight lv lv' s h heven os hos u hu
    have ht := h.concat hn hn' (u := .even _ _) ⟨heven, os, os', rfl, rfl, rfl, rfl⟩
    refine ⟨_, List.mem_filter.2 ⟨?_, hF.whole _ _ _ ht⟩, _, _, ht, hkeep _ _⟩
    rw [if_neg hpar, htop, htop']
    exact List.mem_flatMap.2 ⟨_, hmem, List.mem_map.2 ⟨_, hmem', rfl⟩⟩

end SmallIndexSubfactors.Enumeration
