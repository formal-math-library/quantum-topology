import Canon.Lemmas.SmallIndexSubfactors.Enumeration.StableSteps
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.StateWeights
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.TripleBranch

/-!
# The forms of the branch point

Besides the eigen equations a state carries two kinds of facts about the weights at modulus
`√5`: the drop along stable steps and the inequality at a triple point with a univalent branch.
`branchForms` lists them as linear forms, in this order: the drops of the first graph, those of
the second, the two sides of the inequality for the first graph, then for the second.

## Main results

* `SmallIndexSubfactors.Enumeration.eval_branchForms_nonneg`: all these forms are nonnegative.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap SmallIndexSubfactors.Vines

/-- The drops along the stable steps of one graph, whose rows are read by `rows`; none unless the
branch level has two vertices. -/
def dropForms (side : Bool) (rows : LevelUnits → List (List ℕ)) (r : ℕ) (s : List LevelUnits) :
    List LinForm :=
  if Nat.ble 2 (rows (s.getD r (.even [] []))).length then
    (stableSteps r s).flatMap fun j =>
      (rows (s.getD j (.even [] []))).zipIdx.flatMap fun x =>
        ((List.range x.1.length).filter fun i => x.1.getD i 0 != 0).map fun i =>
          ⟨[((side, j, i), Zsqrtd.sqrtd - 1), ((side, j + 1, x.2), -2)], 0, 0, 0⟩
  else []

/-- The two forms saying that the branches of one graph differ by at most one. -/
def gapForms (side : Bool) (r : ℕ) : List LinForm :=
  [⟨[((side, r + 1, 1), 1), ((side, r + 1, 0), -1)], 0, 0, 1⟩,
    ⟨[((side, r + 1, 0), 1), ((side, r + 1, 1), -1)], 0, 0, 1⟩]

/-- The facts of the branch point of a state with `r` chain edges. -/
def branchForms (r : ℕ) (s : List LevelUnits) : List LinForm :=
  dropForms false LevelUnits.leftRows r s ++ dropForms true LevelUnits.rightRows r s ++
    (if triplePointLeft r s then gapForms false r else []) ++
      (if triplePointRight r s then gapForms true r else [])

/-- The drop forms of one graph are nonnegative, given the drop. -/
theorem eval_dropForms_nonneg {V : Type*} {G : WGraph V} {side : Bool}
    {rows : LevelUnits → List (List ℕ)} {r : ℕ} {s : List LevelUnits} {lv : ℕ → List V}
    {w : WeightLabel → ℝ} {a b : ℝ} (hw : ∀ x, w (side, x) = G.wt (vertexAt G lv x))
    (hrows : ∀ j (hj : j < s.length), rows s[j] = (lv (j + 1)).map (levelRow G (lv j)))
    (hdrop : 2 ≤ (lv (r + 1)).length → ∀ j ∈ stableSteps r s, ∀ u ∈ lv j, ∀ v ∈ lv (j + 1),
      G.adj u v ≠ 0 → 2 * G.wt v ≤ (√5 - 1) * G.wt u)
    {f : LinForm} (hf : f ∈ dropForms side rows r s) : 0 ≤ f.eval w a b := by
  unfold dropForms at hf
  split_ifs at hf with hbr
  · rw [Nat.ble_eq] at hbr
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne] at hf
    obtain ⟨j, hj, ⟨ρ, q⟩, hx, i, ⟨hi, hne⟩, rfl⟩ := hf
    obtain ⟨hjlt, hrj, -⟩ : j < s.length ∧ r + 1 ≤ j ∧ _ := by
      simpa [stableSteps, and_assoc] using hj
    rw [List.getD_eq_getElem _ _ hjlt, hrows j hjlt, List.mem_zipIdx_iff_getElem?,
      List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [List.getD_eq_getElem _ _ (show r < s.length by omega), hrows r (by omega),
      List.length_map] at hbr
    simp only [levelRow, List.length_map] at hi
    simp only [levelRow, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at hne
    have := hdrop hbr j hj _ (List.getElem_mem hi) v (List.mem_of_getElem? hv) hne
    simp only [LinForm.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw,
      vertexAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hv, Option.getD_some,
      map_sub, map_neg, map_one, map_zero, map_ofNat, value_sqrtd]
    linarith
  · exact absurd hf List.not_mem_nil

/-- The gap forms are nonnegative, given the bound. -/
theorem eval_gapForms_nonneg {V : Type*} {G : WGraph V} {side : Bool} {r : ℕ} {lv : ℕ → List V}
    {w : WeightLabel → ℝ} {a b : ℝ} (hw : ∀ x, w (side, x) = G.wt (vertexAt G lv x)) {P Q : V}
    (hl : lv (r + 1) = [P, Q]) (hPQ : |G.wt P - G.wt Q| ≤ 1) {f : LinForm}
    (hf : f ∈ gapForms side r) : 0 ≤ f.eval w a b := by
  obtain ⟨h1, h2⟩ := abs_le.1 hPQ
  simp only [gapForms, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    simp only [LinForm.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw,
      vertexAt, hl, List.getD_cons_zero, List.getD_cons_succ, map_neg, map_one, map_zero] <;>
    linarith

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **The forms of the branch point are nonnegative** at the weights of a truncation. -/
theorem eval_branchForms_nonneg {L : LambdaLattice 𝔄} (hst : L.IsStandard) (hd : L.modulus = √5)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} (hr : 1 ≤ r)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom D m lv lv' s) {a b : ℝ} {f : LinForm}
    (hf : f ∈ branchForms r s) :
    0 ≤ f.eval (stateWeight L.wgraph L.dual.wgraph lv lv') a b := by
  simp only [branchForms, List.mem_append] at hf
  rcases hf with ((hf | hf) | hf) | hf
  · exact eval_dropForms_nonneg (G := L.wgraph) (fun _ => rfl)
      (fun j hj => (h.describes j hj).rows_eq.1)
      (fun hbr j hj u hu v hv => two_mul_wt_le_of_mem_stableSteps_left hst hd hr hc h hbr hj hu hv)
      hf
  · exact eval_dropForms_nonneg (G := L.dual.wgraph) (fun _ => rfl)
      (fun j hj => (h.describes j hj).rows_eq.2)
      (fun hbr j hj u hu v hv =>
        two_mul_wt_le_of_mem_stableSteps_right hst hd hr hc' h hbr hj hu hv) hf
  · split_ifs at hf with ht
    · obtain ⟨P, Q, hl, hPQ⟩ := abs_wt_sub_wt_le_one_left hst hr hc hc' h ht
      exact eval_gapForms_nonneg (G := L.wgraph) (fun _ => rfl) hl hPQ hf
    · exact absurd hf List.not_mem_nil
  · split_ifs at hf with ht
    · obtain ⟨P, Q, hl, hPQ⟩ := abs_wt_sub_wt_le_one_right hst hr hc hc' h ht
      exact eval_gapForms_nonneg (G := L.dual.wgraph) (fun _ => rfl) hl hPQ hf
    · exact absurd hf List.not_mem_nil

end SmallIndexSubfactors.Enumeration
