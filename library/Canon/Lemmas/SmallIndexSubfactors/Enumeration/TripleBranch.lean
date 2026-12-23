import Canon.Lemmas.SmallIndexSubfactors.Duality.DoubleDual
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointInequality
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# The triple point inequality on states

A state shows a triple point when at the first branch both graphs have two vertices, each joined
by one edge to the end of the chain. If one of the two branches of a graph is univalent, the
weights of the two branches of the other graph differ by at most one.

## Main results

* `SmallIndexSubfactors.Enumeration.abs_wt_sub_wt_le_one_left`,
  `SmallIndexSubfactors.Enumeration.abs_wt_sub_wt_le_one_right`: the inequality.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap SmallIndexSubfactors.Vines

/-- The test on one graph: two single edges at the branch level and a branch without an edge to
the rows above. -/
def hasUnivalentBranch (branch above : List (List ℕ)) : Bool :=
  branch == [[1], [1]] && (List.range 2).any fun i => above.all fun ρ => ρ.getD i 0 == 0

/-- The test that a state with `r` chain edges bounds the difference of the two branches of the
first graph: two single edges there and a univalent branch of the second graph. -/
def triplePointLeft (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble (r + 2) s.length && (s.getD r (.even [] [])).leftRows == [[1], [1]] &&
    hasUnivalentBranch (s.getD r (.even [] [])).rightRows (s.getD (r + 1) (.even [] [])).rightRows

/-- The same test with the graphs exchanged. -/
def triplePointRight (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble (r + 2) s.length && (s.getD r (.even [] [])).rightRows == [[1], [1]] &&
    hasUnivalentBranch (s.getD r (.even [] [])).leftRows (s.getD (r + 1) (.even [] [])).leftRows

variable {V : Type*} {G : WGraph V}

/-- What two single edges at a depth give. -/
theorem exists_pair_of_rows {n : ℕ} {v₀ : V} {l : List V} (hl : IsLevelList G n l)
    (h : l.map (levelRow G [v₀]) = [[1], [1]]) :
    ∃ P Q, l = [P, Q] ∧ P ≠ Q ∧ (∀ w, G.depth w = n ↔ w = P ∨ w = Q) ∧ G.adj v₀ P = 1 ∧
      G.adj v₀ Q = 1 := by
  match l, (by simpa using congrArg List.length h : l.length = 2) with
  | [P, Q], _ =>
    simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true] at h
    exact ⟨P, Q, rfl, fun he => (List.nodup_cons.1 hl.1).1 (by simp [he]),
      fun w => by simp [← hl.2], h.1, h.2⟩

/-- What the test on one graph gives. -/
theorem exists_univalent_of_hasUnivalentBranch {n : ℕ} {v₀ : V} {lA lB : List V}
    (hA : IsLevelList G n lA) (hB : IsLevelList G (n + 1) lB)
    (h : hasUnivalentBranch (lA.map (levelRow G [v₀])) (lB.map (levelRow G lA)) = true) :
    ∃ P Q, P ≠ Q ∧ (∀ w, G.depth w = n ↔ w = P ∨ w = Q) ∧ G.adj v₀ P = 1 ∧ G.adj v₀ Q = 1 ∧
      ∀ y, G.depth y = n + 1 → G.adj P y = 0 := by
  simp only [hasUnivalentBranch, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    List.all_eq_true, List.mem_range, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  obtain ⟨hrows, i, hi, hzero⟩ := h
  obtain ⟨P, Q, rfl, hne, hlev, hP, hQ⟩ := exists_pair_of_rows hA hrows
  have hup : ∀ w, G.depth w = n + 1 → (levelRow G [P, Q] w).getD i 0 = 0 := fun w hw =>
    hzero w ((hB.2 w).2 hw)
  match i, hi with
  | 0, _ => exact ⟨P, Q, hne, hlev, hP, hQ, hup⟩
  | 1, _ => exact ⟨Q, P, hne.symm, fun w => (hlev w).trans Or.comm, hQ, hP, hup⟩

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The inequality at the first branch for lists of the two levels. -/
theorem abs_wt_sub_wt_le_one {L : LambdaLattice 𝔄} (hst : L.IsStandard) {n : ℕ} (hn : 1 ≤ n)
    {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf (n + 1) c₁) (hc₂ : L.dual.wgraph.IsChainOf (n + 1) c₂)
    {l : List L.PrincipalVertex} (hl : IsLevelList L.wgraph (n + 1) l)
    (hrows : l.map (levelRow L.wgraph [c₁ n]) = [[1], [1]])
    {lA lB : List L.dual.PrincipalVertex} (hA : IsLevelList L.dual.wgraph (n + 1) lA)
    (hB : IsLevelList L.dual.wgraph (n + 1 + 1) lB)
    (huni : hasUnivalentBranch (lA.map (levelRow L.dual.wgraph [c₂ n]))
      (lB.map (levelRow L.dual.wgraph lA)) = true) :
    ∃ P Q, l = [P, Q] ∧ |L.wgraph.wt P - L.wgraph.wt Q| ≤ 1 := by
  obtain ⟨P, Q, rfl, hne, hlev, hP, hQ⟩ := exists_pair_of_rows hl hrows
  obtain ⟨P', Q', hne', hlev', hP', hQ', hup⟩ :=
    exists_univalent_of_hasUnivalentBranch hA hB huni
  exact ⟨P, Q, rfl, (sq_le_one_iff_abs_le_one _).1 (sq_wt_sub_wt_le_one_of_univalent L hst
    (by omega) hc₁ hc₂ hne hlev hP hQ hne' hlev' hP' hQ' hup)⟩

variable {L : LambdaLattice 𝔄} {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ}
  {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {s : List LevelUnits}

/-- **The triple point inequality on a state.** The branches of the first graph. -/
theorem abs_wt_sub_wt_le_one_left (hst : L.IsStandard) (hr : 1 ≤ r)
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (h : IsTruncationFrom D m lv lv' s) (ht : triplePointLeft r s = true) :
    ∃ P Q, lv (r + 1) = [P, Q] ∧ |L.wgraph.wt P - L.wgraph.wt Q| ≤ 1 := by
  simp only [triplePointLeft, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at ht
  obtain ⟨⟨hlen, hl⟩, hr'⟩ := ht
  obtain ⟨h0, h0'⟩ := (h.describes r (by omega)).rows_eq
  obtain ⟨-, h1'⟩ := (h.describes (r + 1) (by omega)).rows_eq
  simp only [List.getD_eq_getElem _ _ (show r < s.length by omega),
    List.getD_eq_getElem _ _ (show r + 1 < s.length by omega), h0, h0', h1',
    levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega)),
    levelList_eq_chain hc' (Nat.lt_succ_self _) (h.isLevelList_right r (by omega))] at hl hr'
  exact abs_wt_sub_wt_le_one hst (by omega) hc hc'
    (by rw [Nat.add_assoc]; exact h.isLevelList_left _ (by omega)) hl
    (by rw [Nat.add_assoc]; exact h.isLevelList_right _ (by omega))
    (by rw [Nat.add_assoc, Nat.add_assoc]; exact h.isLevelList_right _ (by omega)) hr'

/-- The triple point inequality for the branches of the second graph. -/
theorem abs_wt_sub_wt_le_one_right (hst : L.IsStandard) (hr : 1 ≤ r)
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (h : IsTruncationFrom D m lv lv' s) (ht : triplePointRight r s = true) :
    ∃ P Q, lv' (r + 1) = [P, Q] ∧ |L.dual.wgraph.wt P - L.dual.wgraph.wt Q| ≤ 1 := by
  simp only [triplePointRight, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at ht
  obtain ⟨⟨hlen, hl⟩, hr'⟩ := ht
  obtain ⟨h0, h0'⟩ := (h.describes r (by omega)).rows_eq
  obtain ⟨h1, -⟩ := (h.describes (r + 1) (by omega)).rows_eq
  simp only [List.getD_eq_getElem _ _ (show r < s.length by omega),
    List.getD_eq_getElem _ _ (show r + 1 < s.length by omega), h0, h0', h1,
    levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega)),
    levelList_eq_chain hc' (Nat.lt_succ_self _) (h.isLevelList_right r (by omega))] at hl hr'
  obtain ⟨σ, -, hσ⟩ := exists_wgraph_dual_dual_equiv L
  have hrow : ∀ (prev : List L.PrincipalVertex) (w : L.PrincipalVertex),
      levelRow L.dual.dual.wgraph (prev.map σ) (σ w) = levelRow L.wgraph prev w := fun prev w => by
    simp only [levelRow, List.map_map, Function.comp_def, (hσ _).2.2]
  have hlist : ∀ {k : ℕ} {l : List L.PrincipalVertex}, IsLevelList L.wgraph k l →
      IsLevelList L.dual.dual.wgraph k (l.map σ) := fun {k l} hkl =>
    ⟨hkl.1.map σ.injective, fun v => by
      obtain ⟨v, rfl⟩ := σ.surjective v
      rw [List.mem_map_of_injective σ.injective, (hσ v).1, hkl.2]⟩
  have hchain : L.dual.dual.wgraph.IsChainOf (m + r + 1) (σ ∘ c) := by
    refine ⟨fun k hk => ⟨by rw [Function.comp_apply, (hσ _).1, (hc.1 k hk).1], fun v hv => ?_⟩,
      fun k hk => by rw [Function.comp_apply, Function.comp_apply, (hσ _).2.2, hc.2 k hk]⟩
    obtain ⟨v, rfl⟩ := σ.surjective v
    rw [(hσ v).1] at hv
    exact congrArg σ ((hc.1 k hk).2 v hv)
  have hmap : hasUnivalentBranch
      (((lv (r + 1)).map σ).map (levelRow L.dual.dual.wgraph [(σ ∘ c) (m + r)]))
      (((lv (r + 1 + 1)).map σ).map (levelRow L.dual.dual.wgraph ((lv (r + 1)).map σ))) = true := by
    rw [List.map_map, List.map_map, show [(σ ∘ c) (m + r)] = [c (m + r)].map σ from rfl]
    simpa only [Function.comp_def, hrow] using hr'
  exact abs_wt_sub_wt_le_one (L.dual_isStandard hst) (by omega) hc' hchain
    (by rw [Nat.add_assoc]; exact h.isLevelList_right _ (by omega)) hl
    (hlist (by rw [Nat.add_assoc]; exact h.isLevelList_left _ (by omega)))
    (hlist (by rw [Nat.add_assoc, Nat.add_assoc]; exact h.isLevelList_left _ (by omega))) hmap

end SmallIndexSubfactors.Enumeration
