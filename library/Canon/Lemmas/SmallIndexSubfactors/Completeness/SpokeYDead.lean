import Canon.Lemmas.SmallIndexSubfactors.Enumeration.StableSteps
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Spoke
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States with a stable quadruple point and a short arm on both sides

The test `SmallIndexSubfactors.spokeYDead` accepts a state whose first branch level has, in both
graphs, three vertices with one edge each to the end of the chain, one of them univalent, and a
stable step above it. No standard λ-lattice of modulus `√5` has such a truncation at any chain
length `r ≥ 1`, by `SmallIndexSubfactors.false_of_stable_short_arm_pair`: this covers both the
self-paired spoke and the longer ones.

## Main results

* `SmallIndexSubfactors.false_of_spokeYDead`: soundness of the test.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- The test on one graph: three single edges at the branch level, a stable step above it and a
vertex of the branch level without an edge there. -/
def isShortSpoke (branch above : List (List ℕ)) : Bool :=
  branch == [[1], [1], [1]] && isStableStep 3 above &&
    (List.range 3).any fun i => above.all fun ρ => ρ.getD i 0 == 0

/-- The test on a state with `r` chain edges. -/
def spokeYDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 1 r && Nat.ble (r + 2) s.length &&
    isShortSpoke (s.getD r (.even [] [])).leftRows (s.getD (r + 1) (.even [] [])).leftRows &&
    isShortSpoke (s.getD r (.even [] [])).rightRows (s.getD (r + 1) (.even [] [])).rightRows

/-- What the test on one graph gives. -/
theorem exists_spoke_of_isShortSpoke {V : Type*} {G : WGraph V} {n : ℕ} {v₀ : V} {lA lB : List V}
    (hA : IsLevelList G n lA) (hB : IsLevelList G (n + 1) lB)
    (h : isShortSpoke (lA.map (levelRow G [v₀])) (lB.map (levelRow G lA)) = true) :
    ∃ B P Q, B ≠ P ∧ B ≠ Q ∧ P ≠ Q ∧ (∀ w, G.depth w = n ↔ w = B ∨ w = P ∨ w = Q) ∧
      (∀ w, G.depth w = n → G.adj v₀ w = 1) ∧ (∀ y, G.depth y = n + 1 → G.adj B y = 0) ∧
      IsStableDepth G n := by
  simp only [isShortSpoke, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true,
    List.mem_range, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  obtain ⟨⟨hrows, hst⟩, i, hi, hzero⟩ := h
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
  have hup : ∀ w, G.depth w = n + 1 → (levelRow G [x, y, z] w).getD i 0 = 0 := fun w hw =>
    hzero w ((hB.2 w).2 hw)
  match i, hi with
  | 0, _ =>
    exact ⟨x, y, z, hnd.1, hnd.2.1, hnd.2.2, hlev, hdown, fun w hw => hup w hw, hs⟩
  | 1, _ =>
    exact ⟨y, x, z, hnd.1.symm, hnd.2.2, hnd.2.1, fun w => by rw [hlev]; tauto, hdown,
      fun w hw => hup w hw, hs⟩
  | 2, _ =>
    exact ⟨z, x, y, hnd.2.1.symm, hnd.2.2.symm, hnd.1, fun w => by rw [hlev]; tauto, hdown,
      fun w hw => hup w hw, hs⟩

/-- **Soundness of the test.** -/
theorem false_of_spokeYDead {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (hst : L.IsStandard) (hd : L.modulus = √5)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom D m lv lv' s) (hdead : spokeYDead r s = true) : False := by
  simp only [spokeYDead, Bool.and_eq_true, Nat.ble_eq] at hdead
  obtain ⟨⟨⟨hr, hlen⟩, hl⟩, hrt⟩ := hdead
  obtain ⟨h0, h0'⟩ := (h.describes r (by omega)).rows_eq
  obtain ⟨h1, h1'⟩ := (h.describes (r + 1) (by omega)).rows_eq
  rw [List.getD_eq_getElem _ _ (show r < s.length by omega),
    List.getD_eq_getElem _ _ (show r + 1 < s.length by omega)] at hl hrt
  have e := levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega))
  have e' := levelList_eq_chain hc' (Nat.lt_succ_self _) (h.isLevelList_right r (by omega))
  rw [h0, h1, e] at hl
  rw [h0', h1', e'] at hrt
  have hA : IsLevelList L.wgraph (m + r + 1) (lv (r + 1)) := by
    rw [Nat.add_assoc]; exact h.isLevelList_left (r + 1) (by omega)
  have hB : IsLevelList L.wgraph (m + r + 1 + 1) (lv (r + 1 + 1)) := by
    rw [show m + r + 1 + 1 = m + (r + 1 + 1) by omega]
    exact h.isLevelList_left (r + 1 + 1) (by omega)
  have hA' : IsLevelList L.dual.wgraph (m + r + 1) (lv' (r + 1)) := by
    rw [Nat.add_assoc]; exact h.isLevelList_right (r + 1) (by omega)
  have hB' : IsLevelList L.dual.wgraph (m + r + 1 + 1) (lv' (r + 1 + 1)) := by
    rw [show m + r + 1 + 1 = m + (r + 1 + 1) by omega]
    exact h.isLevelList_right (r + 1 + 1) (by omega)
  obtain ⟨B, P, Q, n₁, n₂, n₃, hlev, hdown, hup, hs⟩ := exists_spoke_of_isShortSpoke hA hB hl
  obtain ⟨B', P', Q', n₁', n₂', n₃', hlev', hdown', hup', hs'⟩ :=
    exists_spoke_of_isShortSpoke hA' hB' hrt
  exact false_of_stable_short_arm_pair L hst hd (by omega) hc hc' n₁ n₂ n₃ hlev
    (fun w hw => hdown w hw) hup n₁' n₂' n₃' hlev' (fun w hw => hdown' w hw) hup' hs hs'

end SmallIndexSubfactors
