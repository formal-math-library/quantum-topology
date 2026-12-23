import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.StateWeights
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf
import Canon.Lemmas.Subfactor.Gap.Graded

/-!
# The linear facts about the weights of a truncation

At modulus `√5` the weights of a truncation behind a chain of `r` edges satisfy the eigen
equations below the last depth and an inequality at the last one, they are at least one, duality
preserves them, and at the depths `r` and `r - 1` they are the two parameters. `weightForms` lists
these facts as linear forms, in this order: the two parameters in the first graph and in the
second; for the first graph the equations, each followed by its opposite, then the bounds by one;
the same for the second graph; then duality, depth by depth.

## Main results

* `SmallIndexSubfactors.Enumeration.eval_weightForms_nonneg`: all these forms are nonnegative.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap GapArithmetic SmallIndexSubfactors.Vines

/-- The left hand side minus the right hand side of the eigen equation at a vertex of depth
`j + 1` and position `p`: `ρ` is its row, `above` holds the rows of the depth above. -/
def eigenForm (side : Bool) (j p : ℕ) (ρ : List ℕ) (above : List (List ℕ)) : LinForm :=
  ⟨((List.range ρ.length).map fun i => ((side, j, i), (ρ.getD i 0 : Zsqrtd ((5 : ℕ) : ℤ)))) ++
    ((List.range above.length).map fun q =>
      ((side, j + 2, q), ((above.getD q []).getD p 0 : Zsqrtd ((5 : ℕ) : ℤ)))) ++
    [((side, j + 1, p), -Zsqrtd.sqrtd)], 0, 0, 0⟩

/-- The equations of one graph from the depth `r` on; at the last depth only the inequality. -/
def eigenForms (side : Bool) (rows : LevelUnits → List (List ℕ)) (r : ℕ) (s : List LevelUnits) :
    List LinForm :=
  ((List.range s.length).filter fun j => Nat.ble r (j + 1)).flatMap fun j =>
    (rows (s.getD j (.even [] []))).zipIdx.flatMap fun x =>
      let above := if j + 1 < s.length then rows (s.getD (j + 1) (.even [] [])) else []
      (if j + 1 < s.length then [eigenForm side j x.2 x.1 above] else []) ++
        [(eigenForm side j x.2 x.1 above).neg]

/-- The weights above the branch are at least one. -/
def lowerForms (side : Bool) (rows : LevelUnits → List (List ℕ)) (r : ℕ) (s : List LevelUnits) :
    List LinForm :=
  ((List.range s.length).filter fun j => Nat.ble r j).flatMap fun j =>
    (List.range (rows (s.getD j (.even [] []))).length).map fun p =>
      ⟨[((side, j + 1, p), 1)], 0, 0, -1⟩

/-- The equality of two weights. -/
def equalForm (a b : WeightLabel) : LinForm := ⟨[(a, 1), (b, -1)], 0, 0, 0⟩

/-- Duality preserves the weights. -/
def dualityForms (r : ℕ) (s : List LevelUnits) : List LinForm :=
  ((List.range s.length).filter fun j => Nat.ble r j).flatMap fun j =>
    match s.getD j (.even [] []) with
    | .odd u => (List.range u.length).flatMap fun p =>
        [equalForm (false, j + 1, p) (true, j + 1, p),
          equalForm (true, j + 1, p) (false, j + 1, p)]
    | .even l l' =>
        ((List.range (l.flatMap unitRows).length).map fun p =>
          equalForm (false, j + 1, p) (false, j + 1, partner l p)) ++
        (List.range (l'.flatMap unitRows).length).map fun p =>
          equalForm (true, j + 1, p) (true, j + 1, partner l' p)

/-- The two parameters are the weights of the last two depths of the chain. -/
def chainForms (side : Bool) (r : ℕ) (s : List LevelUnits) : List LinForm :=
  if Nat.ble 1 r && Nat.ble r s.length then
    let f : LinForm := ⟨[((side, r, 0), 1)], -1, 0, 0⟩
    let g : LinForm := ⟨[((side, r - 1, 0), 1)], 0, -1, 0⟩
    [f, f.neg, g, g.neg]
  else []

/-- The facts about the weights of a state with `r` chain edges. -/
def weightForms (r : ℕ) (s : List LevelUnits) : List LinForm :=
  chainForms false r s ++ chainForms true r s ++
    eigenForms false LevelUnits.leftRows r s ++ lowerForms false LevelUnits.leftRows r s ++
    eigenForms true LevelUnits.rightRows r s ++ lowerForms true LevelUnits.rightRows r s ++
    dualityForms r s

/-- Summing over the positions of a list is summing over the list. -/
theorem sum_map_range_getD {α : Type*} (l : List α) (a : α) (F : α → ℝ) :
    ((List.range l.length).map fun i => F (l.getD i a)).sum = (l.map F).sum := by
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  simp only [List.length_map] at h2
  simp [List.getElem?_eq_getElem h2]

section Graph

variable {V : Type*} {G : WGraph V} {side : Bool} {rows : LevelUnits → List (List ℕ)}
  {s : List LevelUnits} {m r : ℕ} {lv : ℕ → List V} {w : WeightLabel → ℝ} {a b : ℝ}

/-- The value of the eigen form at a vertex. -/
theorem eval_eigenForm (hw : ∀ x, w (side, x) = G.wt (vertexAt G lv x)) {j p : ℕ}
    (hp : p < (lv (j + 1)).length) (above : List V) (ha : above = [] ∨ above = lv (j + 2)) :
    (eigenForm side j p (levelRow G (lv j) (lv (j + 1))[p])
        (above.map (levelRow G (lv (j + 1))))).eval w a b =
      ((lv j).map fun y => (G.adj y (lv (j + 1))[p] : ℝ) * G.wt y).sum +
        (above.map fun y => (G.adj (lv (j + 1))[p] y : ℝ) * G.wt y).sum -
          √5 * G.wt (lv (j + 1))[p] := by
  have hbelow : ((List.range (lv j).length).map fun i =>
      ((((levelRow G (lv j) (lv (j + 1))[p]).getD i 0 : ℕ) : ℝ) * w (side, j, i))).sum =
      ((lv j).map fun y => (G.adj y (lv (j + 1))[p] : ℝ) * G.wt y).sum := by
    rw [← sum_map_range_getD (lv j) G.base]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    rw [List.mem_range] at hi
    simp [hw, vertexAt, levelRow, hi]
  have habove : ((List.range above.length).map fun q =>
      (((((above.map (levelRow G (lv (j + 1)))).getD q []).getD p 0 : ℕ) : ℝ) *
        w (side, j + 2, q))).sum =
      (above.map fun y => (G.adj (lv (j + 1))[p] y : ℝ) * G.wt y).sum := by
    rw [← sum_map_range_getD above G.base]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    rw [List.mem_range] at hq
    rcases ha with ha | ha
    · simp [ha] at hq
    · have hq' : q < (lv (j + 2)).length := ha ▸ hq
      simp [hw, vertexAt, levelRow, hq', hp, ha]
  have hlen : (levelRow G (lv j) (lv (j + 1))[p]).length = (lv j).length := List.length_map _
  simp only [eigenForm, LinForm.eval, List.map_append, List.sum_append, List.map_map,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_def, map_natCast,
    map_neg, value_sqrtd, map_zero, zero_mul, add_zero, hlen, List.length_map, hbelow, habove]
  rw [hw, vertexAt, List.getD_eq_getElem _ _ hp]
  ring

/-- The equations of one graph are nonnegative. -/
theorem eval_eigenForms_nonneg (hG : G.IsGraded √5)
    (hlv : ∀ i, i ≤ s.length → IsLevelList G (m + i) (lv i))
    (hrows : ∀ j (hj : j < s.length), rows s[j] = (lv (j + 1)).map (levelRow G (lv j)))
    (hw : ∀ x, w (side, x) = G.wt (vertexAt G lv x)) {f : LinForm}
    (hf : f ∈ eigenForms side rows r s) : 0 ≤ f.eval w a b := by
  simp only [eigenForms, List.mem_flatMap, List.mem_filter, List.mem_range] at hf
  obtain ⟨j, ⟨hj, -⟩, ⟨ρ, p⟩, hx, hf⟩ := hf
  rw [List.getD_eq_getElem _ _ hj, hrows j hj, List.mem_zipIdx_iff_getElem?, List.getElem?_map,
    Option.map_eq_some_iff] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  dsimp only at hv hf
  obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  have hdepth : G.depth (lv (j + 1))[p] = m + j + 1 :=
    ((hlv (j + 1) hj).2 _).1 (List.getElem_mem hp)
  by_cases htop : j + 1 < s.length
  · have he := eval_eigenForm (a := a) (b := b) hw hp (lv (j + 2)) (Or.inr rfl)
    rw [sum_map_add_sum_map_eq hG (hlv j hj.le) (hlv (j + 2) htop) hdepth, sub_self] at he
    simp only [if_pos htop, List.getD_eq_getElem _ _ htop, hrows _ htop, List.mem_append,
      List.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact le_of_eq he.symm
    · rw [LinForm.eval_neg, he, neg_zero]
  · have he := eval_eigenForm (a := a) (b := b) hw hp [] (Or.inl rfl)
    have hsum := sum_map_add_up_eq hG (hlv j hj.le) hdepth
    simp only [if_neg htop, List.nil_append, List.mem_singleton] at hf
    subst hf
    simp only [List.map_nil, List.sum_nil, add_zero] at he
    rw [LinForm.eval_neg, he]
    linarith [hG.up_nonneg (lv (j + 1))[p]]

/-- The bounds by one of one graph are nonnegative. -/
theorem eval_lowerForms_nonneg {d : ℝ} (hG : G.IsGraded d)
    (hw : ∀ x, w (side, x) = G.wt (vertexAt G lv x)) {f : LinForm}
    (hf : f ∈ lowerForms side rows r s) : 0 ≤ f.eval w a b := by
  simp only [lowerForms, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨j, -, p, -, rfl⟩ := hf
  simp only [LinForm.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_one,
    map_neg, map_zero, hw]
  linarith [hG.one_le_wt (vertexAt G lv (j + 1, p))]

/-- The ties of the two parameters to the chain are nonnegative. -/
theorem eval_chainForms_nonneg (hG : G.IsGraded √5) {c : ℕ → V}
    (hc : G.IsChainOf (m + r + 1) c)
    (hlv : ∀ i, i ≤ s.length → IsLevelList G (m + i) (lv i))
    (hw : ∀ x, w (side, x) = G.wt (vertexAt G lv x)) {f : LinForm}
    (hf : f ∈ chainForms side r s) :
    0 ≤ f.eval w (cheb (√5) (m + r)) (cheb (√5) (m + r - 1)) := by
  unfold chainForms at hf
  split_ifs at hf with h
  · simp only [Bool.and_eq_true, Nat.ble_eq] at h
    have h1 : w (side, r, 0) = cheb (√5) (m + r) := by
      rw [hw, vertexAt, levelList_eq_chain hc (by omega) (hlv r h.2), List.getD_cons_zero,
        hG.wt_chain_eq_cheb hc _ (by omega)]
    have h2 : w (side, r - 1, 0) = cheb (√5) (m + r - 1) := by
      rw [hw, vertexAt, levelList_eq_chain hc (by omega) (hlv (r - 1) (by omega)),
        List.getD_cons_zero, hG.wt_chain_eq_cheb hc _ (by omega), Nat.add_sub_assoc h.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (try rw [LinForm.eval_neg]) <;>
      simp only [LinForm.eval, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, map_one, map_neg, map_zero, h1, h2] <;>
      exact le_of_eq (by ring)
  · exact absurd hf List.not_mem_nil

end Graph

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'}

/-- Two equal weights give a nonnegative form. -/
theorem eval_equalForm {w : WeightLabel → ℝ} {a b : ℝ} {x y : WeightLabel} (h : w x = w y) :
    0 ≤ (equalForm x y).eval w a b := by
  simp [equalForm, LinForm.eval, h]

/-- Duality gives nonnegative forms, given that the matching preserves the weights. -/
theorem eval_dualityForms_nonneg {D : DepthMatching G G'}
    (hleft : ∀ n v, G.wt (D.left n v).1 = G.wt v.1)
    (hright : ∀ n v, G'.wt (D.right n v).1 = G'.wt v.1)
    (hacross : ∀ n (hn : Odd n) v, G'.wt (D.across n hn v).1 = G.wt v.1) {m r : ℕ}
    {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits}
    (h : IsTruncationFrom D m lv lv' s) {a b : ℝ} {f : LinForm} (hf : f ∈ dualityForms r s) :
    0 ≤ f.eval (stateWeight G G' lv lv') a b := by
  classical
  simp only [dualityForms, List.mem_flatMap, List.mem_filter, List.mem_range] at hf
  obtain ⟨j, ⟨hj, -⟩, hf⟩ := hf
  have hdesc := h.describes j hj
  rw [List.getD_eq_getElem _ _ hj] at hf
  cases hu : s[j] with
  | odd u =>
    rw [hu] at hdesc hf
    obtain ⟨hn, ws, hnext, hnext', rfl⟩ := hdesc
    simp only [List.length_map, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    obtain ⟨p, hp, hf⟩ := hf
    have he : stateWeight G G' lv lv' (true, j + 1, p) =
        stateWeight G G' lv lv' (false, j + 1, p) := by
      simpa [stateWeight, vertexAt, hnext, hnext', hp] using hacross _ hn ws[p]
    rcases hf with rfl | rfl
    · exact eval_equalForm he.symm
    · exact eval_equalForm he
  | even l l' =>
    rw [hu] at hdesc hf
    obtain ⟨-, os, os', hnext, hnext', rfl, rfl⟩ := hdesc
    simp only [flatMap_unitRows_map_orbitUnit, List.length_map, List.mem_append, List.mem_map,
      List.mem_range] at hf
    rcases hf with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp' : p < (lv (j + 1)).length := by rw [hnext, List.length_map]; exact hp
      have hv := getD_partner (D.left_left _)
        (fun v => levelRow G (lv j) v.1) os hnext hp' (os.flatMap (orbitList (D.left _)))[p]
        (by rw [List.getD_eq_getElem _ _ hp']; simp only [hnext, List.getElem_map])
      refine eval_equalForm ?_
      simp only [stateWeight, vertexAt]
      rw [← hv, hleft, List.getD_eq_getElem _ _ hp']
      simp only [hnext, List.getElem_map]
    · have hp' : p < (lv' (j + 1)).length := by rw [hnext', List.length_map]; exact hp
      have hv := getD_partner (D.right_right _)
        (fun v => levelRow G' (lv' j) v.1) os' hnext' hp' (os'.flatMap (orbitList (D.right _)))[p]
        (by rw [List.getD_eq_getElem _ _ hp']; simp only [hnext', List.getElem_map])
      refine eval_equalForm ?_
      simp only [stateWeight, vertexAt]
      rw [← hv, hright, List.getD_eq_getElem _ _ hp']
      simp only [hnext', List.getElem_map]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **The facts about the weights hold at every truncation.** -/
theorem eval_weightForms_nonneg {L : LambdaLattice 𝔄} (hst : L.IsStandard) (hd : L.modulus = √5)
    {m r : ℕ} {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s) {f : LinForm}
    (hf : f ∈ weightForms r s) :
    0 ≤ f.eval (stateWeight L.wgraph L.dual.wgraph lv lv') (cheb (√5) (m + r))
      (cheb (√5) (m + r - 1)) := by
  have hG : L.wgraph.IsGraded √5 := hd ▸ L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded √5 :=
    hd ▸ L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  simp only [weightForms, List.mem_append] at hf
  rcases hf with (((((hf | hf) | hf) | hf) | hf) | hf) | hf
  · exact eval_chainForms_nonneg hG hc h.isLevelList_left (fun _ => rfl) hf
  · exact eval_chainForms_nonneg hG' hc' h.isLevelList_right (fun _ => rfl) hf
  · exact eval_eigenForms_nonneg hG h.isLevelList_left
      (fun j hj => (h.describes j hj).rows_eq.1) (fun _ => rfl) hf
  · exact eval_lowerForms_nonneg hG (fun _ => rfl) hf
  · exact eval_eigenForms_nonneg hG' h.isLevelList_right
      (fun j hj => (h.describes j hj).rows_eq.2) (fun _ => rfl) hf
  · exact eval_lowerForms_nonneg hG' (fun _ => rfl) hf
  · exact eval_dualityForms_nonneg (wt_depthMatching_left hst) (wt_depthMatching_right hst)
      (fun _ => wt_depthMatching_across hst) h hf

end SmallIndexSubfactors.Enumeration
