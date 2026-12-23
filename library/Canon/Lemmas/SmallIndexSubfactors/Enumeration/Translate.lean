/-
The search started at an arbitrary even depth of the initial chain.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation

/-!
# Translated truncations

A pair of graphs that are chains up to an even depth `m` is recorded from depth `m` on by the
same states as a pair recorded from the base: the states and their children do not see `m`. So
one run of the search covers every length of the initial chain of the right parity, provided the
filters are sound at every such `m`.

* `SmallIndexSubfactors.Enumeration.exists_isTruncationFrom_chainState`: chains as root states.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'}

/-- The state of a pair of chains with `r` edges. -/
def chainState : ℕ → List LevelUnits
  | 0 => []
  | r + 1 => chainState r ++
      [if r % 2 = 0 then .odd [([1], [1])] else .even [Sum.inl [1]] [Sum.inl [1]]]

/-- The chain state has one entry for each edge. -/
theorem length_chainState : ∀ r, (chainState r).length = r
  | 0 => rfl
  | r + 1 => by simp [chainState, length_chainState r]

/-- Two chains are recorded from an even depth by the chain state. -/
theorem exists_isTruncationFrom_chainState (D : DepthMatching G G') {m : ℕ} (hm : Even m)
    {c : ℕ → V} {c' : ℕ → V'} : ∀ {r : ℕ}, G.IsChainOf (m + r + 1) c →
      G'.IsChainOf (m + r + 1) c' → ∃ lv lv', IsTruncationFrom D m lv lv' (chainState r) ∧
        ∀ i, i ≤ r → lv i = [c (m + i)] ∧ lv' i = [c' (m + i)]
  | 0, hc, hc' => by
    refine ⟨fun i => [c (m + i)], fun i => [c' (m + i)],
      ⟨hm, rfl, rfl, ?_, ?_, fun i hi => absurd hi (by simp [chainState])⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    all_goals
      intro i hi
      obtain rfl : i = 0 := by simpa [chainState] using hi
      refine ⟨List.nodup_singleton _, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
    · rw [List.mem_singleton.1 hv]; exact (hc.1 m (by omega)).1
    · exact List.mem_singleton.2 ((hc.1 m (by omega)).2 v hv)
    · rw [List.mem_singleton.1 hv]; exact (hc'.1 m (by omega)).1
    · exact List.mem_singleton.2 ((hc'.1 m (by omega)).2 v hv)
  | r + 1, hc, hc' => by
    classical
    obtain ⟨lv, lv', ht, heq⟩ := exists_isTruncationFrom_chainState D hm (r := r)
      ⟨fun k hk => hc.1 k (by omega), fun k hk => hc.2 k (by omega)⟩
      ⟨fun k hk => hc'.1 k (by omega), fun k hk => hc'.2 k (by omega)⟩
    have hlen := length_chainState r
    have h1 := hc.1 (m + r + 1) (by omega)
    have h1' := hc'.1 (m + r + 1) (by omega)
    let w : {v // G.depth v = m + r + 1} := ⟨c (m + r + 1), h1.1⟩
    let w' : {v // G'.depth v = m + r + 1} := ⟨c' (m + r + 1), h1'.1⟩
    have hw : ∀ v : {v // G.depth v = m + r + 1}, v = w := fun v => Subtype.ext (h1.2 v.1 v.2)
    have hw' : ∀ v : {v // G'.depth v = m + r + 1}, v = w' :=
      fun v => Subtype.ext (h1'.2 v.1 v.2)
    have hn : IsLevelList G (m + (chainState r).length + 1) [c (m + r + 1)] := by
      rw [hlen]
      exact ⟨List.nodup_singleton _, fun v =>
        ⟨fun hv => by rw [List.mem_singleton.1 hv]; exact h1.1,
        fun hv => List.mem_singleton.2 (h1.2 v hv)⟩⟩
    have hn' : IsLevelList G' (m + (chainState r).length + 1) [c' (m + r + 1)] := by
      rw [hlen]
      exact ⟨List.nodup_singleton _, fun v =>
        ⟨fun hv => by rw [List.mem_singleton.1 hv]; exact h1'.1,
        fun hv => List.mem_singleton.2 (h1'.2 v hv)⟩⟩
    have hadj : G.adj (c (m + r)) (c (m + r + 1)) = 1 := hc.2 (m + r) (by omega)
    have hadj' : G'.adj (c' (m + r)) (c' (m + r + 1)) = 1 := hc'.2 (m + r) (by omega)
    have hrow : levelRow G [c (m + r)] (c (m + r + 1)) = [1] := by simp [levelRow, hadj]
    have hrow' : levelRow G' [c' (m + r)] (c' (m + r + 1)) = [1] := by simp [levelRow, hadj']
    obtain ⟨j, hj⟩ := hm
    have hu : DescribesLevel D (m + (chainState r).length) (lv (chainState r).length)
        (lv' (chainState r).length) [c (m + r + 1)] [c' (m + r + 1)]
        (if r % 2 = 0 then .odd [([1], [1])] else .even [Sum.inl [1]] [Sum.inl [1]]) := by
      rw [hlen, (heq r le_rfl).1, (heq r le_rfl).2]
      split_ifs with hr
      · exact ⟨Nat.odd_iff.2 (by omega), [w], rfl, by rw [List.map_singleton, hw' (D.across _ _ w)],
          by rw [List.map_singleton, hw' (D.across _ _ w), hrow, hrow']⟩
      · refine ⟨Nat.even_iff.2 (by omega), [w], [w'], ?_, ?_, ?_, ?_⟩
        · simp [orbitList, hw (D.left _ w), w]
        · simp [orbitList, hw' (D.right _ w'), w']
        · simp [orbitUnit, hw (D.left _ w), w, hrow]
        · simp [orbitUnit, hw' (D.right _ w'), w', hrow']
    refine ⟨_, _, ht.concat hn hn' hu, fun i hi => ?_⟩
    by_cases hir : i = r + 1
    · subst hir
      rw [hlen, Function.update_self, Function.update_self]
      exact ⟨rfl, rfl⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact heq i (by omega)

end SmallIndexSubfactors.Enumeration
