import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityTest
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Relabel
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Translate

/-!
# States that begin with given depths past a chain

A weed is given by a few depths behind a chain of any length. A state contains it if its first
depths are, up to relabelling, those of the chain followed by those of the weed; its truncation
then has an enumeration of these depths in which rows, involutions and matched pairs are those
of the weed. A weed in the opposite orientation is read through the exchange of the two graphs.

## Main results

* `SmallIndexSubfactors.hasTail`: the test.
* `SmallIndexSubfactors.Enumeration.IsTruncationFrom.exists_of_hasTail`: its soundness.
* `SmallIndexSubfactors.Enumeration.IsTruncationFrom.rows_tail`,
  `SmallIndexSubfactors.Enumeration.IsTruncationFrom.twinList_tail`,
  `SmallIndexSubfactors.Enumeration.IsTruncationFrom.matched_tail`: the facts read off the depths.
* `SmallIndexSubfactors.Enumeration.IsTruncationFrom.exchange`: the two graphs exchanged.
-/

namespace SmallIndexSubfactors

open Subfactor.Gap Enumeration

/-- The test that the depths of a state just past `r` chain edges begin with `tail`, up to
relabelling. -/
def hasTail (r : ℕ) (tail s : List LevelUnits) : Bool :=
  Nat.ble (r + tail.length) s.length &&
    sameUpTo (s.take (r + tail.length)) (chainState r ++ tail)

namespace Enumeration

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {D : DepthMatching G G'} {m : ℕ}
  {lv : ℕ → List V} {lv' : ℕ → List V'} {s tail : List LevelUnits} {r i : ℕ}

/-- The first depths of a truncation are a truncation. -/
theorem IsTruncationFrom.take (h : IsTruncationFrom D m lv lv' s) (k : ℕ) :
    IsTruncationFrom D m lv lv' (s.take k) where
  even := h.even
  length_left := h.length_left
  length_right := h.length_right
  isLevelList_left j hj := h.isLevelList_left j (hj.trans (List.length_take_le' k s))
  isLevelList_right j hj := h.isLevelList_right j (hj.trans (List.length_take_le' k s))
  describes j hj := by
    rw [List.getElem_take]
    exact h.describes j (lt_of_lt_of_le hj (List.length_take_le' k s))

/-- **Soundness of `hasTail`.** -/
theorem IsTruncationFrom.exists_of_hasTail (h : IsTruncationFrom D m lv lv' s)
    (hs : hasTail r tail s = true) :
    ∃ kv kv', IsTruncationFrom D m kv kv' (chainState r ++ tail) := by
  simp only [hasTail, Bool.and_eq_true] at hs
  exact (h.take _).exists_of_sameUpTo hs.2

/-- The depths of the chain followed by `tail`, past the chain. -/
theorem levelAt_chainState_append (r : ℕ) (hi : i < tail.length) :
    levelAt (chainState r ++ tail) (r + i + 1) = tail[i] := by
  rw [levelAt, List.getD_eq_getElem _ _ (by simp [length_chainState, hi]),
    List.getElem_append_right (by simp [length_chainState])]
  simp [length_chainState]

variable {kv : ℕ → List V} {kv' : ℕ → List V'}

/-- The enumerations and rows of the depths past the chain. -/
theorem IsTruncationFrom.rows_tail (h : IsTruncationFrom D m kv kv' (chainState r ++ tail))
    (hi : i < tail.length) :
    IsLevelList G (m + (r + i + 1)) (kv (r + i + 1)) ∧
      IsLevelList G' (m + (r + i + 1)) (kv' (r + i + 1)) ∧
      (kv (r + i + 1)).map (levelRow G (kv (r + i))) = tail[i].leftRows ∧
      (kv' (r + i + 1)).map (levelRow G' (kv' (r + i))) = tail[i].rightRows := by
  have hlen : r + i + 1 ≤ (chainState r ++ tail).length := by
    simp only [List.length_append, length_chainState]; omega
  refine ⟨h.isLevelList_left _ hlen, h.isLevelList_right _ hlen, ?_, ?_⟩
  · rw [← levelAt_chainState_append r hi, (h.rows_levelAt hlen).1]
    rfl
  · rw [← levelAt_chainState_append r hi, (h.rows_levelAt hlen).2]
    rfl

/-- The involutions at the even depths past the chain. -/
theorem IsTruncationFrom.twinList_tail (h : IsTruncationFrom D m kv kv' (chainState r ++ tail))
    (hi : i < tail.length) (he : Even (r + i + 1)) :
    (kv (r + i + 1)).map D.leftMap = twinList tail[i].leftUnits (kv (r + i + 1)) ∧
      (kv' (r + i + 1)).map D.rightMap = twinList tail[i].rightUnits (kv' (r + i + 1)) := by
  have hlen : r + i + 1 ≤ (chainState r ++ tail).length := by
    simp only [List.length_append, length_chainState]; omega
  have ht := h.twinList_levelAt (α := V) hlen he
  have ht' := h.twinList_levelAt (α := V') hlen he
  have e := (ht.1 id).symm
  have e' := (ht'.2 id).symm
  rw [List.map_id, levelAt_chainState_append r hi] at e e'
  exact ⟨e, e'⟩

/-- The vertices at the same place of an odd depth past the chain are matched. -/
theorem IsTruncationFrom.matched_tail (h : IsTruncationFrom D m kv kv' (chainState r ++ tail))
    (hi : i < tail.length) (ho : Odd (r + i + 1)) :
    ∀ p ∈ (kv (r + i + 1)).zip (kv' (r + i + 1)), D.Matched p.1 p.2 := by
  obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := r + i + 1)
    (by simp only [List.length_append, length_chainState]; omega) ho
  rw [hP, hP', List.zip_map']
  simpa using hPm

/-- Matched vertices have equal weights if the bijections of the odd depths keep them. -/
theorem DepthMatching.Matched.wt_eq {z : V} {z' : V'} (h : D.Matched z z')
    (hwt : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1) :
    G'.wt z' = G.wt z := by
  obtain ⟨n, hn, x, rfl, rfl⟩ := h
  exact hwt n hn x

/-- The matching read from the second graph. -/
def DepthMatching.exchange (D : DepthMatching G G') : DepthMatching G' G where
  left := D.right
  left_left := D.right_right
  right := D.left
  right_right := D.left_left
  across n h := (D.across n h).symm

/-- A depth with the two graphs exchanged. -/
def LevelUnits.exchange : LevelUnits → LevelUnits
  | .odd u => .odd (u.map Prod.swap)
  | .even l l' => .even l' l

/-- Exchanging twice changes nothing. -/
theorem LevelUnits.exchange_exchange (u : LevelUnits) : u.exchange.exchange = u := by
  cases u <;> simp [LevelUnits.exchange]

/-- A chain looks the same from both graphs. -/
theorem map_exchange_chainState : ∀ r, (chainState r).map LevelUnits.exchange = chainState r
  | 0 => rfl
  | r + 1 => by
    rw [chainState, List.map_append, map_exchange_chainState r]
    split <;> rfl

/-- A described depth, read from the second graph. -/
theorem DescribesLevel.exchange {n : ℕ} {prev next : List V} {prev' next' : List V'}
    {u : LevelUnits} (h : DescribesLevel D n prev prev' next next' u) :
    DescribesLevel D.exchange n prev' prev next' next u.exchange := by
  cases u with
  | odd u =>
    obtain ⟨ho, ws, rfl, rfl, rfl⟩ := h
    refine ⟨ho, ws.map (D.across _ ho), ?_, ?_, ?_⟩ <;>
      simp [DepthMatching.exchange, List.map_map, Function.comp_def]
  | even l l' =>
    obtain ⟨he, os, os', hn, hn', hl, hl'⟩ := h
    exact ⟨he, os', os, hn', hn, hl', hl⟩

/-- **The two graphs exchanged.** -/
theorem IsTruncationFrom.exchange (h : IsTruncationFrom D m lv lv' s) :
    IsTruncationFrom D.exchange m lv' lv (s.map LevelUnits.exchange) where
  even := h.even
  length_left := h.length_right
  length_right := h.length_left
  isLevelList_left j hj := h.isLevelList_right j (by simpa using hj)
  isLevelList_right j hj := h.isLevelList_left j (by simpa using hj)
  describes j hj := by
    rw [List.getElem_map]
    exact (h.describes j (by simpa using hj)).exchange

/-- A truncation that begins with an exchanged tail is one of the exchanged graphs that begins
with the tail. -/
theorem IsTruncationFrom.exists_of_hasTail_exchange (h : IsTruncationFrom D m lv lv' s)
    (hs : hasTail r (tail.map LevelUnits.exchange) s = true) :
    ∃ kv kv', IsTruncationFrom D.exchange m kv kv' (chainState r ++ tail) := by
  obtain ⟨kv, kv', hk⟩ := h.exists_of_hasTail hs
  refine ⟨kv', kv, ?_⟩
  have := hk.exchange
  rwa [List.map_append, map_exchange_chainState, List.map_map,
    show LevelUnits.exchange ∘ LevelUnits.exchange = id from
      funext LevelUnits.exchange_exchange, List.map_id] at this

end Enumeration

end SmallIndexSubfactors
