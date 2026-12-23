import Canon.Lemmas.SmallIndexSubfactors.Enumeration.StableSteps
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSpoke
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States with a stable quadruple point and two univalent branches on both sides

The test `SmallIndexSubfactors.spokeQPoint` accepts a state whose first branch level has in both
graphs three vertices with one edge each to the end of the chain and a stable step above it, with
at most one of them continuing: the weeds Q and Q prime of Jones, Morrison and Snyder.
`SmallIndexSubfactors.spokeQDead` adds that the branch is not at depth four or that the arm
does not end at depth six, as it does in `3311`.

## Main results

* `SmallIndexSubfactors.exists_quadrupleSpoke_of_spokeQPoint`: what the test gives.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- The test on one graph: three single edges at the branch level, a stable step above it and all
but one of the three without an edge there. -/
def isTwoLeafPoint (branch above : List (List ℕ)) : Bool :=
  branch == [[1], [1], [1]] && isStableStep 3 above &&
    (List.range 3).any fun p => (List.range 3).all fun i =>
      i == p || above.all fun ρ => ρ.getD i 0 == 0

/-- The test on a state with `r` chain edges. -/
def spokeQPoint (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble (r + 2) s.length &&
    isTwoLeafPoint (s.getD r (.even [] [])).leftRows (s.getD (r + 1) (.even [] [])).leftRows &&
    isTwoLeafPoint (s.getD r (.even [] [])).rightRows (s.getD (r + 1) (.even [] [])).rightRows

/-- Such a point, unless it is at depth four and its arm can still end at depth six. -/
def spokeQDead (r : ℕ) (s : List LevelUnits) : Bool :=
  spokeQPoint r s && (r != 3 ||
    (Nat.ble 6 s.length && (s.getD 5 (.even [] [])).leftRows.isEmpty) ||
    (Nat.ble 7 s.length && !(s.getD 6 (.even [] [])).leftRows.isEmpty))

/-- What the test on one graph gives. -/
theorem exists_of_isTwoLeafPoint {V : Type*} {G : WGraph V} {n : ℕ} {v₀ : V} {lA lB : List V}
    (hA : IsLevelList G n lA) (hB : IsLevelList G (n + 1) lB)
    (h : isTwoLeafPoint (lA.map (levelRow G [v₀])) (lB.map (levelRow G lA)) = true) :
    ∃ P B C, (P ≠ B ∧ P ≠ C ∧ B ≠ C) ∧ (∀ w, G.depth w = n ↔ w = P ∨ w = B ∨ w = C) ∧
      (∀ w, G.depth w = n → G.adj v₀ w = 1) ∧
      (∀ y, G.depth y = n + 1 → G.adj B y = 0 ∧ G.adj C y = 0) ∧ IsStableDepth G n := by
  simp only [isTwoLeafPoint, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  obtain ⟨⟨hrows, hst⟩, p, hp, hzero⟩ := h
  have hlen : lA.length = 3 := by simpa using congrArg List.length hrows
  have hs := isStableDepth_of_isStableStep hA hB (by rw [hlen]; exact hst)
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hlen
  simp only [List.map_cons, List.map_nil, List.cons.injEq, levelRow, and_true] at hrows
  have hnd : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    have := hA.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_self, and_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hlev : ∀ w, G.depth w = n ↔ w = x ∨ w = y ∨ w = z := fun w => by simp [← hA.2]
  have hdown : ∀ w, G.depth w = n → G.adj v₀ w = 1 := fun w hw => by
    rcases (hlev w).1 hw with rfl | rfl | rfl
    exacts [hrows.1, hrows.2.1, hrows.2.2]
  have hup : ∀ i, i < 3 → i ≠ p → ∀ w, G.depth w = n + 1 →
      (levelRow G [x, y, z] w).getD i 0 = 0 := fun i hi hip w hw =>
    ((hzero i hi).resolve_left hip) w ((hB.2 w).2 hw)
  match p, hp with
  | 0, _ =>
    exact ⟨x, y, z, hnd, hlev, hdown, fun w hw => ⟨hup 1 (by norm_num) (by norm_num) w hw,
      hup 2 (by norm_num) (by norm_num) w hw⟩, hs⟩
  | 1, _ =>
    exact ⟨y, x, z, ⟨hnd.1.symm, hnd.2.2, hnd.2.1⟩, fun w => by rw [hlev]; tauto, hdown,
      fun w hw => ⟨hup 0 (by norm_num) (by norm_num) w hw,
        hup 2 (by norm_num) (by norm_num) w hw⟩, hs⟩
  | 2, _ =>
    exact ⟨z, x, y, ⟨hnd.2.1.symm, hnd.2.2.symm, hnd.1⟩, fun w => by rw [hlev]; tauto, hdown,
      fun w hw => ⟨hup 0 (by norm_num) (by norm_num) w hw,
        hup 1 (by norm_num) (by norm_num) w hw⟩, hs⟩

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} {c : ℕ → L.PrincipalVertex}
  {c' : ℕ → L.dual.PrincipalVertex} {lv : ℕ → List L.PrincipalVertex}
  {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}

/-- **The test gives a quadruple spoke** at depth `m + r + 1`. -/
theorem exists_quadrupleSpoke_of_spokeQPoint (hr : 1 ≤ r)
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (h : IsTruncationFrom D m lv lv' s) (hs : spokeQPoint r s = true) :
    ∃ P B C P' B' C', IsQuadrupleSpoke L (m + r + 1) c c' P B C P' B' C' := by
  simp only [spokeQPoint, Bool.and_eq_true, Nat.ble_eq] at hs
  obtain ⟨⟨hlen, hl⟩, hrt⟩ := hs
  obtain ⟨h0, h0'⟩ := (h.describes r (by omega)).rows_eq
  obtain ⟨h1, h1'⟩ := (h.describes (r + 1) (by omega)).rows_eq
  rw [List.getD_eq_getElem _ _ (show r < s.length by omega),
    List.getD_eq_getElem _ _ (show r + 1 < s.length by omega)] at hl hrt
  have e := levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega))
  have e' := levelList_eq_chain hc' (Nat.lt_succ_self _) (h.isLevelList_right r (by omega))
  rw [h0, h1, e] at hl
  rw [h0', h1', e'] at hrt
  have hA := h.isLevelList_left (r + 1) (by omega)
  have hB := h.isLevelList_left (r + 1 + 1) (by omega)
  have hA' := h.isLevelList_right (r + 1) (by omega)
  have hB' := h.isLevelList_right (r + 1 + 1) (by omega)
  rw [← Nat.add_assoc] at hA hA'
  rw [← Nat.add_assoc, ← Nat.add_assoc] at hB hB'
  obtain ⟨P, B, C, hne, hlev, hdown, hup, hst⟩ := exists_of_isTwoLeafPoint hA hB hl
  obtain ⟨P', B', C', hne', hlev', hdown', hup', hst'⟩ := exists_of_isTwoLeafPoint hA' hB' hrt
  exact ⟨P, B, C, P', B', C', ⟨by omega, hc, hc', hne, hne', hlev, hlev', hdown, hdown', hup,
    hup', hst, hst'⟩⟩

end SmallIndexSubfactors
