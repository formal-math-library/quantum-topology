import Canon.Lemmas.SmallIndexSubfactors.Completeness.SpokeYDead

/-!
# States with a stable quadruple point and one univalent branch

The test `SmallIndexSubfactors.spokeOneDead` accepts a state whose first branch level has, in the
first graph, three vertices with one edge each to the end of the chain and a stable step above it
that continues exactly two of them, with a stable step of the second graph at the same depth; the
states behind two chain edges that stop one depth above the branches are left to the shape of
`2221`.

## Main results

* `SmallIndexSubfactors.exists_spoke_of_isOneArmSpoke`: what the test on one graph gives.
* `SmallIndexSubfactors.exists_depth_ge_of_hasVertexFrom`: what the test on the height gives.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- The test on one graph: three single edges at the branch level and a stable step above it that
continues exactly two of the three branches. -/
def isOneArmSpoke (branch above : List (List ℕ)) : Bool :=
  isShortSpoke branch above && above.length == 2

/-- The test that a state has a vertex at depth `k + 1` or deeper. -/
def hasVertexFrom (k : ℕ) (s : List LevelUnits) : Bool :=
  (List.range s.length).any fun j => Nat.ble k j && !(s.getD j (.even [] [])).leftRows.isEmpty

/-- The test on a state with `r` chain edges: exactly one univalent branch at a stable quadruple
point of the first graph, the second graph stable there, and not the height of `2221`. -/
def spokeOneDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r && Nat.ble (r + 2) s.length &&
    isOneArmSpoke (s.getD r (.even [] [])).leftRows (s.getD (r + 1) (.even [] [])).leftRows &&
    isStableStep (s.getD r (.even [] [])).rightRows.length
      (s.getD (r + 1) (.even [] [])).rightRows &&
    (r != 2 || hasVertexFrom (r + 2) s)

/-- What the test on one graph gives. -/
theorem exists_spoke_of_isOneArmSpoke {V : Type*} {G : WGraph V} {d : ℝ} (hG : G.IsGraded d)
    {n : ℕ} {v₀ : V} {lA lB : List V} (hA : IsLevelList G n lA)
    (hB : IsLevelList G (n + 1) lB)
    (h : isOneArmSpoke (lA.map (levelRow G [v₀])) (lB.map (levelRow G lA)) = true) :
    ∃ B P Q, B ≠ P ∧ B ≠ Q ∧ P ≠ Q ∧ (∀ w, G.depth w = n ↔ w = B ∨ w = P ∨ w = Q) ∧
      (∀ w, G.depth w = n → G.adj v₀ w = 1) ∧ (∀ y, G.depth y = n + 1 → G.adj B y = 0) ∧
      (∃ y, G.depth y = n + 1 ∧ G.adj P y ≠ 0) ∧ (∃ y, G.depth y = n + 1 ∧ G.adj Q y ≠ 0) ∧
      IsStableDepth G n := by
  simp only [isOneArmSpoke, Bool.and_eq_true, beq_iff_eq, List.length_map] at h
  obtain ⟨B, P, Q, hBP, hBQ, hPQ, hlev, hdown, hB0, hs⟩ :=
    exists_spoke_of_isShortSpoke hA hB h.1
  obtain ⟨y, z, rfl⟩ := List.length_eq_two.1 h.2
  have hyz : y ≠ z := by simpa using hB.1
  have hy : G.depth y = n + 1 := (hB.2 y).1 (by simp)
  have hz : G.depth z = n + 1 := (hB.2 z).1 (by simp)
  have parent : ∀ w, G.depth w = n + 1 →
      ∃ u, G.depth u = n ∧ G.adj u w ≠ 0 ∧ (u = P ∨ u = Q) := fun w hw => by
    obtain ⟨u, hu, huw⟩ := hG.exists_parent w (by omega)
    refine ⟨u, by omega, huw, ((hlev u).1 (by omega)).resolve_left ?_⟩
    rintro rfl
    exact huw (hB0 w hw)
  obtain ⟨u, hu, huy, hu'⟩ := parent y hy
  obtain ⟨v, hv, hvz, hv'⟩ := parent z hz
  have huv : u ≠ v := fun e => hyz ((hs u v y z hu hv hy hz huy hvz).1.1 e)
  refine ⟨B, P, Q, hBP, hBQ, hPQ, hlev, hdown, hB0, ?_, ?_, hs⟩ <;>
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
  all_goals first
    | exact absurd rfl huv
    | exact ⟨y, hy, huy⟩
    | exact ⟨z, hz, hvz⟩

/-- What the test on the height gives. -/
theorem exists_depth_ge_of_hasVertexFrom {V V' : Type*} {G : WGraph V} {G' : WGraph V'}
    {D : DepthMatching G G'} {m : ℕ} {lv : ℕ → List V} {lv' : ℕ → List V'}
    {s : List LevelUnits} (h : IsTruncationFrom D m lv lv' s) {k : ℕ}
    (hk : hasVertexFrom k s = true) : ∃ v, m + k + 1 ≤ G.depth v := by
  simp only [hasVertexFrom, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hk
  obtain ⟨j, hj, hkj, hne⟩ := hk
  rw [List.getD_eq_getElem _ _ hj, ((h.describes j hj).rows_eq).1, ne_eq, List.map_eq_nil_iff]
    at hne
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  have := ((h.isLevelList_left (j + 1) hj).2 v).1 hv
  exact ⟨v, by omega⟩

end SmallIndexSubfactors
