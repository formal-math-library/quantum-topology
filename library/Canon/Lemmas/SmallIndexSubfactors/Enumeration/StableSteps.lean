import Canon.Lemmas.SmallIndexSubfactors.Duality.DoubleDual
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.StableGraph

/-!
# The drop along stable steps of a state

A step between two depths of a state is stable when every stored row has one edge, a simple one,
and no two rows share it. Above the first branch point of a standard λ-lattice of modulus `√5`
whose two graphs are both stable at a step, the weights drop along that step of the first graph at
least by the factor `(√5 - 1) / 2`, and so do those of the second, the dual of the dual
being the lattice again.

## Main results

* `SmallIndexSubfactors.Enumeration.isStableDepth_of_isStableStep`: stable rows give a stable
  depth.
* `SmallIndexSubfactors.Enumeration.two_mul_wt_le_of_mem_stableSteps_left`,
  `SmallIndexSubfactors.Enumeration.two_mul_wt_le_of_mem_stableSteps_right`: the drop.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

/-- The test that the rows of a depth to the `k` vertices below make a stable step. -/
def isStableStep (k : ℕ) (rows : List (List ℕ)) : Bool :=
  rows.all (fun ρ => ρ.sum == 1) &&
    (List.range k).all fun i => Nat.ble (rows.map fun ρ => ρ.getD i 0).sum 1

/-- The steps above depth `r` of a state that are stable in both graphs. -/
def stableSteps (r : ℕ) (s : List LevelUnits) : List ℕ :=
  (List.range s.length).filter fun j => Nat.ble (r + 1) j &&
    isStableStep (s.getD (j - 1) (.even [] [])).leftRows.length
      (s.getD j (.even [] [])).leftRows &&
    isStableStep (s.getD (j - 1) (.even [] [])).rightRows.length
      (s.getD j (.even [] [])).rightRows

variable {V : Type*} {G : WGraph V}

/-- In a list without repetition of natural weights with sum at most one, two members of nonzero
weight are equal and have weight one. -/
theorem eq_of_sum_map_le_one {α : Type*} {l : List α} (hl : l.Nodup) {f : α → ℕ}
    (hsum : (l.map f).sum ≤ 1) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hfx : f x ≠ 0)
    (hfy : f y ≠ 0) : x = y ∧ f x = 1 := by
  classical
  rw [← List.sum_toFinset _ hl] at hsum
  have hx' := List.mem_toFinset.2 hx
  have hy' := List.mem_toFinset.2 hy
  refine ⟨by_contra fun hne => ?_, ?_⟩
  · have : f x + f y ≤ l.toFinset.sum f :=
      Finset.add_le_sum (fun i _ => Nat.zero_le (f i)) hx' hy' hne
    omega
  · have : f x ≤ l.toFinset.sum f := Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) hx'
    omega

/-- Stable rows give a stable depth. -/
theorem isStableDepth_of_isStableStep {n : ℕ} {prev next : List V} (hp : IsLevelList G n prev)
    (hn : IsLevelList G (n + 1) next)
    (h : isStableStep prev.length (next.map (levelRow G prev)) = true) : IsStableDepth G n := by
  simp only [isStableStep, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range,
    Nat.ble_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    List.map_map] at h
  obtain ⟨hrow, hcol⟩ := h
  intro v v' w w' hv hv' hw hw' hvw hv'w'
  have hvm := (hp.2 v).2 hv
  have hv'm := (hp.2 v').2 hv'
  have hwm := (hn.2 w).2 hw
  have hw'm := (hn.2 w').2 hw'
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.1 hvm
  have hc : (next.map fun z => G.adj v z).sum ≤ 1 := by
    refine le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun z _ => ?_)) (hcol i hi)
    simp [Function.comp_apply, levelRow, hi, hiv]
  refine ⟨⟨fun he => ?_, fun he => ?_⟩, (eq_of_sum_map_le_one hn.1 hc hwm hwm hvw hvw).2⟩
  · subst he
    exact (eq_of_sum_map_le_one hn.1 hc hwm hw'm hvw hv'w').1
  · subst he
    exact (eq_of_sum_map_le_one hp.1 (hrow w hwm).le hvm hv'm hvw hv'w').1

/-- An isomorphism of weighted graphs carries stable depths over. -/
theorem isStableDepth_of_equiv {V' : Type*} {G' : WGraph V'} (σ : V ≃ V')
    (hσ : ∀ v, G'.depth (σ v) = G.depth v ∧ ∀ w, G'.adj (σ v) (σ w) = G.adj v w) {n : ℕ}
    (h : IsStableDepth G n) : IsStableDepth G' n := by
  intro v v' w w'
  obtain ⟨v, rfl⟩ := σ.surjective v
  obtain ⟨v', rfl⟩ := σ.surjective v'
  obtain ⟨w, rfl⟩ := σ.surjective w
  obtain ⟨w', rfl⟩ := σ.surjective w'
  simp only [(hσ v).1, (hσ v').1, (hσ w).1, (hσ w').1, (hσ v).2, (hσ v').2, σ.injective.eq_iff]
  exact h v v' w w'

/-- The tests of a stable step of a state give stable depths of both graphs. -/
theorem isStableDepth_of_mem_stableSteps {V' : Type*} {G' : WGraph V'} {D : DepthMatching G G'}
    {m r : ℕ} {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits}
    (h : IsTruncationFrom D m lv lv' s) {j : ℕ} (hj : j ∈ stableSteps r s) :
    r + 1 ≤ j ∧ j < s.length ∧ IsStableDepth G (m + j) ∧ IsStableDepth G' (m + j) := by
  obtain ⟨hjlt, hrj, hsl, hsr⟩ : j < s.length ∧ r + 1 ≤ j ∧ _ ∧ _ := by
    simpa [stableSteps, and_assoc] using hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hl, hl'⟩ := (h.describes i (by omega)).rows_eq
  obtain ⟨hu, hu'⟩ := (h.describes (i + 1) hjlt).rows_eq
  simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hjlt,
    List.getElem?_eq_getElem (show i < s.length by omega), Option.getD_some, hl, hl', hu, hu',
    List.length_map] at hsl hsr
  exact ⟨hrj, hjlt,
    isStableDepth_of_isStableStep (h.isLevelList_left _ hjlt.le) (h.isLevelList_left _ hjlt) hsl,
    isStableDepth_of_isStableStep (h.isLevelList_right _ hjlt.le) (h.isLevelList_right _ hjlt)
      hsr⟩

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- Above a first branch point, at a depth where the principal graphs of the lattice and of its
dual are stable, twice the weight of the upper end of an edge is at most `√5 - 1` times that of
the lower end. -/
theorem two_mul_wt_le_of_isStableDepth {L : LambdaLattice 𝔄} (hst : L.IsStandard)
    (hd : L.modulus = √5) {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k) {c : ℕ → L.PrincipalVertex}
    (hc : L.wgraph.IsChainOf n c) {l : List L.PrincipalVertex} (hl : IsLevelList L.wgraph n l)
    (hbr : 2 ≤ l.length) (hs : IsStableDepth L.wgraph k) (hs' : IsStableDepth L.dual.wgraph k)
    {v w : L.PrincipalVertex} (hv : L.wgraph.depth v = k) (hw : L.wgraph.depth w = k + 1)
    (hadj : L.wgraph.adj v w ≠ 0) : 2 * L.wgraph.wt w ≤ (√5 - 1) * L.wgraph.wt v := by
  match l, hbr with
  | P :: Q :: t, _ =>
    have hne : P ≠ Q := fun he => (List.nodup_cons.1 hl.1).1 (by simp [he])
    have hbranch := not_forall_exists_of_ne L ((hl.2 P).1 (by simp)) ((hl.2 Q).1 (by simp)) hne
    have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hpos : (0 : ℝ) < √5 := by positivity
    have hlt : √5 < 5 := by nlinarith
    have hdrop := hasDropAt_of_isStableAt L hst hn hnk hc hbranch
      (isStableAt_of_isStableDepth L (by omega) hs hs') (r₁ := (5 - √5) / 10)
      (r₂ := (5 + √5) / 10) (by linarith) (by linarith) (by ring)
      (by rw [hd]; field_simp; nlinarith)
    have hle := hdrop v w hv hw hadj
    rw [hd, show √5 * ((5 - √5) / 10) = (√5 - 1) / 2 by ring_nf; linarith] at hle
    linarith

variable {L : LambdaLattice 𝔄} {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {s : List LevelUnits} {j : ℕ}

/-- **The drop along a stable step.** At a step of a state above the first branch point that is
stable in both graphs, twice the weight of the upper end of an edge of the first graph is at most
`√5 - 1` times that of the lower end. -/
theorem two_mul_wt_le_of_mem_stableSteps_left (hst : L.IsStandard) (hd : L.modulus = √5)
    (hr : 1 ≤ r) {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (h : IsTruncationFrom D m lv lv' s) (hbr : 2 ≤ (lv (r + 1)).length)
    (hj : j ∈ stableSteps r s) {v w : L.PrincipalVertex} (hv : v ∈ lv j) (hw : w ∈ lv (j + 1))
    (hadj : L.wgraph.adj v w ≠ 0) : 2 * L.wgraph.wt w ≤ (√5 - 1) * L.wgraph.wt v := by
  obtain ⟨hrj, hjlt, hs, hs'⟩ := isStableDepth_of_mem_stableSteps h hj
  exact two_mul_wt_le_of_isStableDepth hst hd (by omega) (by omega) hc
    (l := lv (r + 1)) (by rw [Nat.add_assoc]; exact h.isLevelList_left _ (by omega)) hbr hs hs'
    (((h.isLevelList_left j hjlt.le).2 v).1 hv)
    (by rw [((h.isLevelList_left _ hjlt).2 w).1 hw]; omega) hadj

/-- The drop along a stable step of the second graph. -/
theorem two_mul_wt_le_of_mem_stableSteps_right (hst : L.IsStandard) (hd : L.modulus = √5)
    (hr : 1 ≤ r) {c : ℕ → L.dual.PrincipalVertex} (hc : L.dual.wgraph.IsChainOf (m + r + 1) c)
    (h : IsTruncationFrom D m lv lv' s) (hbr : 2 ≤ (lv' (r + 1)).length)
    (hj : j ∈ stableSteps r s) {v w : L.dual.PrincipalVertex} (hv : v ∈ lv' j)
    (hw : w ∈ lv' (j + 1)) (hadj : L.dual.wgraph.adj v w ≠ 0) :
    2 * L.dual.wgraph.wt w ≤ (√5 - 1) * L.dual.wgraph.wt v := by
  obtain ⟨hrj, hjlt, hs, hs'⟩ := isStableDepth_of_mem_stableSteps h hj
  obtain ⟨σ, -, hσ⟩ := exists_wgraph_dual_dual_equiv L
  exact two_mul_wt_le_of_isStableDepth (L.dual_isStandard hst) ((L.dual_modulus).trans hd)
    (by omega) (by omega) hc (l := lv' (r + 1))
    (by rw [Nat.add_assoc]; exact h.isLevelList_right _ (by omega)) hbr hs'
    (isStableDepth_of_equiv σ (fun u => ⟨(hσ u).1, (hσ u).2.2⟩) hs)
    (((h.isLevelList_right j hjlt.le).2 v).1 hv)
    (by rw [((h.isLevelList_right _ hjlt).2 w).1 hw]; omega) hadj

end SmallIndexSubfactors.Enumeration
