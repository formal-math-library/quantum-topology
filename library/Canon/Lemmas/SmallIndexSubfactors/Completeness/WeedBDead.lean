import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedBAnyIndex
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States that contain the weed B

The test accepts a state that has, past an odd number `r ≥ 3` of chain edges, the four depths of
the weed B with either dual data: the four vertices two above the branch in one graph, of which
either the two that continue are exchanged by duality and the two of the other graph are fixed, or
the two that end and the two of the other graph are exchanged and those that continue are fixed.
Either orientation of the two graphs is accepted. No standard λ-lattice of modulus above `2` has
such a truncation.

## Main results

* `SmallIndexSubfactors.weedBDead`: the test.
* `SmallIndexSubfactors.false_of_weedBDead`: its soundness.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- The tails of the weed B with either dual data, the graph of four vertices first. -/
def weedBTails : List (List LevelUnits) :=
  [[.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([1, 0], [1, 0]), ([0, 1], [1, 0])],
    .even [Sum.inl [0, 1], Sum.inl [1, 0], Sum.inr ([1, 0], [0, 1])]
      [Sum.inl [1, 0], Sum.inl [0, 1]],
    .odd [([0, 0, 0, 1], [1, 0]), ([0, 0, 1, 0], [0, 1])]],
   [.even [Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1]],
    .odd [([1, 0], [1, 0]), ([0, 1], [1, 0])],
    .even [Sum.inr ([0, 1], [1, 0]), Sum.inl [1, 0], Sum.inl [0, 1]]
      [Sum.inr ([1, 0], [0, 1])],
    .odd [([0, 0, 0, 1], [1, 0]), ([0, 0, 1, 0], [0, 1])]]]

/-- The test on a state with `r` chain edges. -/
def weedBDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 3 r && r % 2 == 1 &&
    weedBTails.any fun t => hasTail r t s || hasTail r (t.map LevelUnits.exchange) s

open Classical in
/-- A truncation with a tail of the weed B is stable two depths above the branch, with one pair of
weights and different numbers of self-dual continuing vertices. -/
theorem exists_stable_fixed_card_ne_of_mem_weedBTails {V V' : Type*} {G : WGraph V}
    {G' : WGraph V'} {d : ℝ} (hG : G.IsGraded d) (hG' : G'.IsGraded d) (hd : 2 < d)
    {D : DepthMatching G G'}
    (hleft : ∀ n (v : {v // G.depth v = n}), G.wt (D.left n v).1 = G.wt v.1)
    (hacr : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1)
    {m r : ℕ} (hr : r % 2 = 1) {t : List LevelUnits} (ht : t ∈ weedBTails)
    {kv : ℕ → List V} {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ t)) {z : V} (hz : kv r = [z]) :
    ∃ c e : ℝ, IsStableDepth G (m + r + 3) ∧ IsStableDepth G' (m + r + 3) ∧
      (∀ v w, G.depth v = m + r + 3 → G.depth w = m + r + 3 + 1 → G.adj v w ≠ 0 →
        G.wt v = c ∧ G.wt w = e) ∧
      (∀ v w, G'.depth v = m + r + 3 → G'.depth w = m + r + 3 + 1 → G'.adj v w ≠ 0 →
        G'.wt v = c ∧ G'.wt w = e) ∧
      ((G.level (m + r + 3)).filter fun x => D.leftMap x = x ∧
          ∃ y, G.depth y = m + r + 3 + 1 ∧ G.adj x y ≠ 0).card ≠
        ((G'.level (m + r + 3)).filter fun x => D.rightMap x = x ∧
          ∃ y, G'.depth y = m + r + 3 + 1 ∧ G'.adj x y ≠ 0).card := by
  have hm := Nat.even_iff.1 h.even
  obtain ⟨i, hi⟩ : ∃ i, m + r = 2 * i + 1 := ⟨(m + r) / 2, by omega⟩
  have hlen : t.length = 4 := by
    simp only [weedBTails, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  have hb := h.isLevelList_left r (by simp [length_chainState])
  obtain ⟨g₀, -, p₀, -⟩ := h.rows_tail (i := 0) (by omega)
  obtain ⟨g₁, g₁', p₁, -⟩ := h.rows_tail (i := 1) (by omega)
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 2) (by omega)
  obtain ⟨g₃, g₃', p₃, p₃'⟩ := h.rows_tail (i := 3) (by omega)
  obtain ⟨q, q'⟩ := h.twinList_tail (i := 2) (by omega) (Nat.even_iff.2 (by omega))
  have q₁' := (h.rows_tail (i := 1) (by omega)).2.2.2
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl,
    show r + 2 + 1 = r + 3 from rfl, show r + 3 + 1 = r + 4 from rfl]
    at g₀ g₁ g₁' g₂ g₂' g₃ g₃' p₀ p₁ p₂ p₂' p₃ p₃' q q' q₁'
  rw [hz] at hb p₀
  simp only [weedBTails, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ, LevelUnits.leftRows,
      LevelUnits.rightRows, LevelUnits.leftUnits, LevelUnits.rightUnits, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, unitRows, List.cons_append, List.nil_append,
      List.append_nil] at p₀ p₁ p₂ p₂' p₃ p₃' q q' q₁'
    obtain ⟨P, Q, hPQ⟩ := List.length_eq_two.1
      (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
    obtain ⟨A, B, hAB⟩ := List.length_eq_two.1
      (show (kv (r + 2)).length = 2 by simpa using congrArg List.length p₁)
    obtain ⟨A', B', hAB'⟩ := List.length_eq_two.1
      (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length q₁')
    obtain ⟨C₁, C₂, C₃, C₄, hC⟩ : ∃ C₁ C₂ C₃ C₄, kv (r + 3) = [C₁, C₂, C₃, C₄] := by
      have hl : (kv (r + 3)).length = 4 := by simpa using congrArg List.length p₂
      match kv (r + 3), hl with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    obtain ⟨X₁, X₂, hX⟩ := List.length_eq_two.1
      (show (kv' (r + 3)).length = 2 by simpa using congrArg List.length p₂')
    obtain ⟨E₁, E₂, hE⟩ := List.length_eq_two.1
      (show (kv (r + 4)).length = 2 by simpa using congrArg List.length p₃)
    obtain ⟨Y₁, Y₂, hY⟩ := List.length_eq_two.1
      (show (kv' (r + 4)).length = 2 by simpa using congrArg List.length p₃')
    rw [hPQ] at g₀ p₀ p₁
    rw [hAB] at g₁ p₁ p₂
    rw [hAB'] at g₁' p₂'
    rw [hC] at g₂ p₂ p₃ q
    rw [hX] at g₂' p₂' p₃' q'
    rw [hE] at g₃ p₃
    rw [hY] at g₃' p₃'
    simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at q q'
    rw [show m + r = 2 * i + 1 from hi] at hb
    rw [show m + (r + 1) = 2 * (i + 1) by omega] at g₀
    rw [show m + (r + 2) = 2 * (i + 1) + 1 by omega] at g₁ g₁'
    rw [show m + (r + 3) = 2 * (i + 1) + 2 by omega] at g₂ g₂'
    rw [show m + (r + 4) = 2 * (i + 1) + 3 by omega] at g₃ g₃'
    rw [show m + r + 3 = 2 * (i + 1) + 2 by omega]
    exact exists_stable_fixed_card_ne_of_weedB hG hG' hd D hleft hacr hb g₀ g₁ g₂ g₃ g₁' g₂' g₃'
      p₀ p₁ p₂ p₃ p₂' p₃' (by tauto)

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **Soundness of the test** at every translate and every modulus above `2`. -/
theorem false_of_weedBDead (hst : L.IsStandard) (hd : 2 < L.modulus) {m r : ℕ}
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (hn : ¬ L.wgraph.IsChain (m + r + 2)) {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s) (hdead : weedBDead r s = true) :
    False := by
  classical
  simp only [weedBDead, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.any_eq_true,
    Bool.or_eq_true] at hdead
  obtain ⟨⟨hr, hr2⟩, t, ht, hs⟩ := hdead
  have hm := Nat.even_iff.1 h.even
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  have hk : Even (m + r + 3) := Nat.even_iff.2 (by omega)
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    obtain ⟨a, e, hs₁, hs₁', hu, hu', hne⟩ := exists_stable_fixed_card_ne_of_mem_weedBTails hG hG'
      hd (fun n v => wt_depthMatching_left hst n v) (fun _ hn v => wt_depthMatching_across hst hn v)
      hr2 ht hkv
      (levelList_eq_chain hc (Nat.lt_succ_self _) (hkv.isLevelList_left r
        (by simp [length_chainState])))
    exact false_of_stable_fixed_card_ne hst hd (n := m + r + 1) (by omega) (by omega) hk ⟨c, hc⟩
      hn hs₁ hs₁' hu hu' hne
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨a, e, hs₁, hs₁', hu, hu', hne⟩ := exists_stable_fixed_card_ne_of_mem_weedBTails hG' hG
      hd (D := (depthMatching L hst).exchange) (fun n v => wt_depthMatching_right hst n v)
      (fun n hn v => by
        have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm)
      hr2 ht hkv
      (levelList_eq_chain hc' (Nat.lt_succ_self _) (hkv.isLevelList_left r
        (by simp [length_chainState])))
    exact false_of_stable_fixed_card_ne hst hd (n := m + r + 1) (by omega) (by omega) hk ⟨c, hc⟩
      hn hs₁' hs₁ hu' hu hne.symm

end SmallIndexSubfactors
