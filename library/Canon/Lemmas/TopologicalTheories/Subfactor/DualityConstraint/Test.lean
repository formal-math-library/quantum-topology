import Canon.Lemmas.TopologicalTheories.Subfactor.DualityConstraint.Branches
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityTest
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States whose graphs have different numbers of self-dual branches

The test `FarTopology.Subf.dualityDead` accepts a state in which both graphs branch in single
edges at an even depth behind `r` chain edges and duality fixes different numbers of these
branches in the two graphs. By `FarTopology.Subf.card_evenDual_fixed_eq` no standard λ-lattice
has such a truncation.

## Main definitions

* `FarTopology.Subf.dualityDead`: the test.

## Main results

* `FarTopology.Subf.false_of_dualityDead`: soundness of the test.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- The test on a state with `r` chain edges: the first branches lie at an even depth, are single
edges and have different numbers of self-dual ones in the two graphs. -/
noncomputable def dualityDead (r : ℕ) (s : List LevelUnits) : Bool :=
  (r % 2 == 1) && Nat.ble (r + 1) s.length &&
    (levelAt s (r + 1)).leftRows.all (· == [1]) &&
    (levelAt s (r + 1)).rightRows.all (· == [1]) &&
    !(levelAt s (r + 1)).leftRows.isEmpty && !(levelAt s (r + 1)).rightRows.isEmpty &&
    ((levelAt s (r + 1)).leftUnits.countP Sum.isLeft !=
      (levelAt s (r + 1)).rightUnits.countP Sum.isLeft)

/-- The units of one point among the orbits of an involution count its fixed points. -/
theorem countP_isLeft_map_orbitUnit {α β : Type*} {_ : DecidableEq α} {τ : α → α}
    (hτ : ∀ v, τ (τ v) = v)
    (key : α → β) {os : List α} (hnd : (os.flatMap (orbitList τ)).Nodup)
    (hall : ∀ v, v ∈ os.flatMap (orbitList τ)) :
    (os.map (orbitUnit τ key)).countP Sum.isLeft = Nat.card {v // τ v = v} := by
  have hmem : ∀ v, τ v = v → v ∈ os := fun v hv => by
    obtain ⟨o, ho, hvo⟩ := List.mem_flatMap.1 (hall v)
    unfold orbitList at hvo
    split at hvo
    · exact List.mem_singleton.1 hvo ▸ ho
    · rcases List.mem_pair.1 hvo with rfl | h
      · exact ho
      · have : τ v = o := by rw [h, hτ]
        rwa [← this, hv] at ho
  have hsub : ∀ {l : List α}, (l.flatMap (orbitList τ)).Nodup → l.Nodup := fun {l} h => by
    refine List.Nodup.sublist ?_ h
    induction l with
    | nil => exact List.Sublist.slnil
    | cons a l ih =>
      rw [List.flatMap_cons]
      refine List.Sublist.append (l₁ := [a]) ?_ (ih (List.nodup_append.1 h).2.1)
      unfold orbitList
      split <;> simp
  have hfin : Set.Finite {v | τ v = v} := os.finite_toSet.subset hmem
  let _ : Fintype {v // τ v = v} := hfin.fintype
  rw [List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((hsub hnd).filter _), Nat.card_eq_fintype_card]
  refine (Fintype.card_of_subtype _ fun v => ?_).symm
  simp only [List.mem_toFinset, List.mem_filter, Function.comp_apply, orbitUnit]
  by_cases hv : τ v = v
  · simp [hv, hmem v hv]
  · simp [hv]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **Soundness of the test.** -/
theorem false_of_dualityDead (hst : L.IsStandard) {m r : ℕ}
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : dualityDead r s = true) : False := by
  simp only [dualityDead, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, bne_iff_ne,
    Bool.not_eq_true', List.all_eq_true] at hdead
  obtain ⟨⟨⟨⟨⟨⟨hr, hlen⟩, hb⟩, hb'⟩, hne⟩, hne'⟩, hcount⟩ := hdead
  have hn : Even (m + r + 1) := by
    have := Nat.even_iff.1 h.even
    exact Nat.even_iff.2 (by omega)
  have hl := h.isLevelList_left (r + 1) hlen
  have hl' := h.isLevelList_right (r + 1) hlen
  rw [← Nat.add_assoc] at hl hl'
  rw [(h.rows_levelAt hlen).1, show belowList lv (r + 1) = lv r from rfl,
    levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega))] at hb hne
  rw [(h.rows_levelAt hlen).2, show belowList lv' (r + 1) = lv' r from rfl,
    levelList_eq_chain hc' (Nat.lt_succ_self _) (h.isLevelList_right r (by omega))] at hb' hne'
  have hadj : ∀ w, L.wgraph.depth w = m + r + 1 → L.wgraph.adj (c (m + r + 1 - 1)) w = 1 :=
    fun w hw => by simpa [levelRow] using hb _ (List.mem_map.2 ⟨w, (hl.2 w).2 hw, rfl⟩)
  have hadj' : ∀ w, L.dual.wgraph.depth w = m + r + 1 →
      L.dual.wgraph.adj (c' (m + r + 1 - 1)) w = 1 :=
    fun w hw => by simpa [levelRow] using hb' _ (List.mem_map.2 ⟨w, (hl'.2 w).2 hw, rfl⟩)
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (show lv (r + 1) ≠ [] by simpa using hne)
  obtain ⟨v', hv'⟩ := List.exists_mem_of_ne_nil _ (show lv' (r + 1) ≠ [] by simpa using hne')
  have : Nonempty {v : L.PrincipalVertex // v.1 = m + r + 1} := ⟨⟨v, (hl.2 v).1 hv⟩⟩
  have : Nonempty {v : L.dual.PrincipalVertex // v.1 = m + r + 1} := ⟨⟨v', (hl'.2 v').1 hv'⟩⟩
  have hd := h.describes r (by omega)
  rw [levelAt, List.getD_eq_getElem _ _ (by omega)] at hcount
  cases hu : s[r]'(by omega) with
  | odd u =>
    rw [hu] at hd
    exact (Nat.not_odd_iff_even.2 hn) hd.choose
  | even l l' =>
    rw [hu] at hd hcount
    obtain ⟨-, os, os', hs, hs', rfl, rfl⟩ := hd
    rw [hs] at hl
    rw [hs'] at hl'
    refine hcount ?_
    simp only [LevelUnits.leftUnits, LevelUnits.rightUnits]
    have key := countP_isLeft_map_orbitUnit ((depthMatching L hst).left_left _)
      (fun v => levelRow L.wgraph (lv r) v.1) (os := os) (hl.1.of_map _) fun v => by
        obtain ⟨x, hx, hxv⟩ := List.mem_map.1 ((hl.2 v.1).2 v.2)
        rwa [← Subtype.ext hxv]
    have key' := countP_isLeft_map_orbitUnit ((depthMatching L hst).right_right _)
      (fun v => levelRow L.dual.wgraph (lv' r) v.1) (os := os') (hl'.1.of_map _) fun v => by
        obtain ⟨x, hx, hxv⟩ := List.mem_map.1 ((hl'.2 v.1).2 v.2)
        rwa [← Subtype.ext hxv]
    refine key.trans (Eq.trans ?_ key'.symm)
    have e : (depthMatching L hst).left (m + r + 1) = evenDual L hst hn :=
      funext (depthDual_of_even hst hn)
    have e' : (depthMatching L hst).right (m + r + 1) =
        evenDual L.dual (L.dual_isStandard hst) hn :=
      funext (depthDual_of_even (L.dual_isStandard hst) hn)
    rw [e, e']
    exact card_evenDual_fixed_eq hst hn (by omega) hc hc' hadj hadj'

end FarTopology.Subf
