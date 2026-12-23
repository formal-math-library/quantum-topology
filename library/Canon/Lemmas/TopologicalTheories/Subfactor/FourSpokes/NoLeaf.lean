import Canon.Lemmas.TopologicalTheories.Subfactor.FourSpokes.ArmLengths
import Canon.Lemmas.SmallIndexSubfactors.Completeness.QuadrupleSpokeState

/-!
# States with a stable quadruple point and no univalent branch

The test accepts a state whose first branch level has, in both graphs, three vertices with one
edge each to the end of the chain and a stable step above it that continues all three. A standard
λ-lattice with `5 < d ^ 2 ≤ 21 / 4` whose squared modulus is cyclotomic at finite depth and that
has such a truncation starts it at the base, and has the depths of one of three closed spokes.

## Main definitions

* `FarTopology.Subf.noLeafSpokes`: the test.

## Main results

* `FarTopology.Subf.sizes_of_noLeafSpokes`: the depths.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration
  SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- The test on one graph: three single edges at the branch level and a stable step above it that
continues all three. -/
def isNoLeafPoint (branch above : List (List ℕ)) : Bool :=
  branch == [[1], [1], [1]] && isStableStep 3 above &&
    (List.range 3).all fun i => above.any fun ρ => ρ.getD i 0 != 0

/-- The test on a state with `r` chain edges. -/
def noLeafSpokes (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r && Nat.ble (r + 2) s.length &&
    isNoLeafPoint (s.getD r (.even [] [])).leftRows (s.getD (r + 1) (.even [] [])).leftRows &&
    isNoLeafPoint (s.getD r (.even [] [])).rightRows (s.getD (r + 1) (.even [] [])).rightRows

/-- What the test on one graph gives. -/
theorem exists_of_isNoLeafPoint {V : Type*} {G : WGraph V} {n : ℕ} {v₀ : V} {lA lB : List V}
    (hA : IsLevelList G n lA) (hB : IsLevelList G (n + 1) lB)
    (h : isNoLeafPoint (lA.map (levelRow G [v₀])) (lB.map (levelRow G lA)) = true) :
    ∃ A : Fin 3 → V, Function.Injective A ∧ (∀ w, G.depth w = n ↔ ∃ i, A i = w) ∧
      (∀ i, G.adj v₀ (A i) = 1) ∧ (∀ i, ∃ y, G.depth y = n + 1 ∧ G.adj (A i) y ≠ 0) ∧
      IsStableDepth G n := by
  simp only [isNoLeafPoint, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, List.mem_map, bne_iff_ne, exists_exists_and_eq_and] at h
  obtain ⟨⟨hrows, hst⟩, hcont⟩ := h
  have hlen : lA.length = 3 := by simpa using congrArg List.length hrows
  have hs := isStableDepth_of_isStableStep hA hB (by rw [hlen]; exact hst)
  refine ⟨fun i => lA[i.1]'(by omega),
    fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hA.1).1 hij), fun w => ?_, fun i => ?_,
    fun i => ?_, hs⟩
  · rw [← hA.2, List.mem_iff_getElem]
    exact ⟨fun ⟨j, hj, e⟩ => ⟨⟨j, by omega⟩, e⟩, fun ⟨i, e⟩ => ⟨i.1, by omega, e⟩⟩
  · have h1 := List.getElem_of_eq hrows (show i.1 < (lA.map (levelRow G [v₀])).length by simp; omega)
    fin_cases i <;> simpa [levelRow] using h1
  · obtain ⟨y, hy, hy0⟩ := hcont i.1 i.2
    refine ⟨y, (hB.2 y).1 hy, ?_⟩
    rwa [levelRow, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map] at hy0

/-- **The depths.** A truncation that passes the test starts at the base, behind two, three or
four chain edges, and both graphs have the depths of the closed spokes. -/
theorem sizes_of_noLeafSpokes {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4)
    (hcyc : L.HasFiniteDepth → ((L.modulus ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hmr : m = 0 ∨ 4 ≤ r)
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom D m lv lv' s) (hs : noLeafSpokes r s = true) :
    m = 0 ∧ ∃ b, (r, b) ∈ [(2, [1, 1, 3, 3, 3, 3, 0]), (3, [1, 1, 1, 3, 3, 3, 0]),
        (4, [1, 1, 1, 1, 3, 3, 2, 2, 0])] ∧
      ∀ i < b.length, (L.wgraph.level (i + 1)).card = b.getD i 0 ∧
        (L.dual.wgraph.level (i + 1)).card = b.getD i 0 := by
  simp only [noLeafSpokes, Bool.and_eq_true, Nat.ble_eq] at hs
  obtain ⟨⟨⟨hr, hlen⟩, hl⟩, hrt⟩ := hs
  obtain ⟨h0, h0'⟩ := (h.describes r (by omega)).rows_eq
  obtain ⟨h1, h1'⟩ := (h.describes (r + 1) (by omega)).rows_eq
  rw [List.getD_eq_getElem _ _ (show r < s.length by omega),
    List.getD_eq_getElem _ _ (show r + 1 < s.length by omega)] at hl hrt
  rw [h0, h1, levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega))] at hl
  rw [h0', h1', levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by omega))] at hrt
  obtain ⟨k, hk⟩ : ∃ k, m + r = k + 1 := ⟨m + r - 1, by omega⟩
  rw [hk] at hl hrt hc hc'
  have lvl : ∀ {V : Type _} {G : WGraph V} {l : ℕ → List V},
      (∀ i, i ≤ s.length → IsLevelList G (m + i) (l i)) →
      IsLevelList G (k + 2) (l (r + 1)) ∧ IsLevelList G (k + 2 + 1) (l (r + 1 + 1)) := fun hl => by
    have h2 := hl (r + 1) (by omega)
    have h3 := hl (r + 1 + 1) (by omega)
    rw [show m + (r + 1) = k + 2 by omega] at h2
    rw [show m + (r + 1 + 1) = k + 2 + 1 by omega] at h3
    exact ⟨h2, h3⟩
  obtain ⟨A, hA, hlev, hdown, hup, hst₁⟩ := exists_of_isNoLeafPoint (lvl h.isLevelList_left).1
    (lvl h.isLevelList_left).2 hl
  obtain ⟨A', hA', hlev', hdown', hup', hst₂⟩ := exists_of_isNoLeafPoint
    (lvl h.isLevelList_right).1 (lvl h.isLevelList_right).2 hrt
  obtain ⟨P, hP, rfl, hcard⟩ := card_level_of_quadruple hst h5 h21 hcyc (by omega) hc hc' hA hA'
    hlev hlev' hdown hdown' hup hup' hst₁ hst₂
  have hk3 : P.1 ≤ 3 := by
    fin_cases hP <;> simp
  obtain rfl : m = 0 := by omega
  have g := L.isGraded_wgraph hst
  have g' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  refine ⟨rfl, List.replicate (P.1 + 1) 1 ++ P.2 ++ [0], ?_, fun i _ => ?_⟩
  · rw [show r = P.1 + 1 by omega]
    fin_cases hP <;> simp
  rcases (by omega : i < P.1 + 1 ∨ P.1 + 1 ≤ i) with hi | hi
  · rw [g.level_eq_of_isChainOf hc (by omega), g'.level_eq_of_isChainOf hc' (by omega),
      List.append_assoc, List.getD_append _ _ _ _ (by simpa using hi), List.getD_replicate _ hi]
    exact ⟨rfl, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = P.1 + 1 + j := ⟨i - (P.1 + 1), by omega⟩
    rw [show P.1 + 1 + j + 1 = P.1 + 2 + j by omega, (hcard j).1, (hcard j).2, List.append_assoc,
      List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left]
    rcases Nat.lt_or_ge j P.2.length with hj | hj
    · rw [List.getD_append _ _ _ _ hj]
      exact ⟨rfl, rfl⟩
    · rw [List.getD_eq_default _ _ hj, List.getD_append_right _ _ _ _ hj]
      cases j - P.2.length <;> simp

end FarTopology.Subf
