import Canon.Lemmas.SmallIndexSubfactors.Completeness.SpokeOneDead
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.OneLeafSpokeUpper

/-!
# States with a stable quadruple point and one univalent branch on both sides

The test accepts a state whose first branch level has, in both graphs, three vertices with one
edge each to the end of the chain and a stable step above it that continues exactly two of them.
No standard λ-lattice with `5 < d ^ 2 ≤ 21 / 4` whose squared modulus is cyclotomic at finite
depth has such a truncation, by `SmallIndexSubfactors.false_of_oneLeaf_spoke_upper`.

## Main definitions

* `FarTopology.Subf.oneLeafSpokesDead`: the test.

## Main results

* `FarTopology.Subf.false_of_oneLeafSpokesDead`: its soundness.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration
  SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- The test on a state with `r` chain edges: three branches of which exactly two continue, at a
stable step, in both graphs. -/
def oneLeafSpokesDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 1 r && Nat.ble (r + 2) s.length &&
    isOneArmSpoke (s.getD r (.even [] [])).leftRows (s.getD (r + 1) (.even [] [])).leftRows &&
    isOneArmSpoke (s.getD r (.even [] [])).rightRows (s.getD (r + 1) (.even [] [])).rightRows

/-- **Soundness of the test.** -/
theorem false_of_oneLeafSpokesDead {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4)
    (hcyc : L.HasFiniteDepth → ((L.modulus ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom D m lv lv' s) (hdead : oneLeafSpokesDead r s = true) : False := by
  simp only [oneLeafSpokesDead, Bool.and_eq_true, Nat.ble_eq] at hdead
  obtain ⟨⟨⟨hr, hlen⟩, hl⟩, hrt⟩ := hdead
  obtain ⟨h0, h0'⟩ := (h.describes r (by omega)).rows_eq
  obtain ⟨h1, h1'⟩ := (h.describes (r + 1) (by omega)).rows_eq
  rw [List.getD_eq_getElem _ _ (show r < s.length by omega),
    List.getD_eq_getElem _ _ (show r + 1 < s.length by omega)] at hl hrt
  rw [h0, h1, levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega))] at hl
  rw [h0', h1', levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by omega))] at hrt
  have g := L.isGraded_wgraph hst
  have g' : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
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
  obtain ⟨B, P, Q, n₁, n₂, n₃, hlev, hdown, hup, hP, hQ, hs⟩ :=
    exists_spoke_of_isOneArmSpoke g hA hB hl
  obtain ⟨B', P', Q', n₁', n₂', n₃', hlev', hdown', hup', hP', hQ', hs'⟩ :=
    exists_spoke_of_isOneArmSpoke g' hA' hB' hrt
  exact false_of_oneLeaf_spoke_upper hst h5 h21 hcyc (n := m + r + 1) (by omega) hc hc'
    n₁ n₂ n₃ hlev (fun w hw => hdown w hw) hup hP hQ n₁' n₂' n₃' hlev'
    (fun w hw => hdown' w hw) hup' hP' hQ' hs hs'

end FarTopology.Subf
