import Canon.Lemmas.RibbonDiagram.Sweep.FaceRegion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# The winding number of a flow around the regions

Every flow on the link diagram of a finished picture has a potential that is a function of the
regions.  Hence the two sides of an arc are different regions.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-! ### The effect of one event -/

/-- The picture after a crossing. -/
private theorem draw_cross_snd (p : ℕ) (o : Bool) (x : List (LinkStrand C) × LinkState C)
    (hx : p + 1 < x.1.length) :
    ((cross p o).draw x).2 = (x.2.fresh + 2,
      x.2.crossings ++ [(x.1[p], x.1[p + 1], x.2.fresh, x.2.fresh + 1, o)], x.2.name,
      x.2.circles, x.2.ok) := by
  rw [SweepEvent.draw, List.drop_eq_getElem_cons (by omega : p < x.1.length),
    List.drop_eq_getElem_cons hx]
  rfl

/-- The picture after a curl. -/
private theorem draw_curl_snd (p : ℕ) (o : Bool) (x : List (LinkStrand C) × LinkState C)
    (hx : p < x.1.length) :
    ((curl p o).draw x).2 = (x.2.fresh + 2,
      x.2.crossings ++ [(x.1[p], (x.2.fresh, (x.1[p]).2), x.2.fresh, x.2.fresh + 1, o)],
      x.2.name, x.2.circles, x.2.ok) := by
  rw [SweepEvent.draw, List.drop_eq_getElem_cons hx]
  rfl

/-- A cap numbers no arc. -/
private theorem draw_cap_fresh (p : ℕ) (x : List (LinkStrand C) × LinkState C) :
    ((SweepEvent.cap p).draw x).2.fresh = x.2.fresh := by
  rw [SweepEvent.draw]
  split
  · split_ifs <;> rfl
  · rfl

/-- After a cap the arcs of its two strands are known under one number. -/
private theorem draw_cap_name (p : ℕ) (x : List (LinkStrand C) × LinkState C)
    (hx : p + 1 < x.1.length) :
    ((SweepEvent.cap p).draw x).2.name (x.1[p]).1 =
      ((SweepEvent.cap p).draw x).2.name (x.1[p + 1]).1 := by
  rw [SweepEvent.draw, List.drop_eq_getElem_cons (by omega : p < x.1.length),
    List.drop_eq_getElem_cons hx]
  dsimp only
  by_cases hn : x.2.name (x.1[p]).1 = x.2.name (x.1[p + 1]).1
  · rw [if_pos hn]
    exact hn
  · rw [if_neg hn]
    change (if x.2.name (x.1[p]).1 = x.2.name (x.1[p + 1]).1 then x.2.name (x.1[p]).1
      else x.2.name (x.1[p]).1) = if x.2.name (x.1[p + 1]).1 = x.2.name (x.1[p + 1]).1 then
        x.2.name (x.1[p]).1 else x.2.name (x.1[p + 1]).1
    rw [if_neg hn, if_pos rfl]

/-- The regions after a cup. -/
private theorem regionStep_cup (p : ℕ) (V : C) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) (hp : p < r.row.length) :
    ((SweepEvent.cup p V).regionStep x r).side =
        Function.update r.side x.2.fresh (r.row[p], r.fresh) ∧
      ((SweepEvent.cup p V).regionStep x r).name = r.name ∧
      ((SweepEvent.cup p V).regionStep x r).fresh = r.fresh + 1 := by
  rw [regionStep, List.drop_eq_getElem_cons hp]
  exact ⟨rfl, rfl, rfl⟩

/-- The regions after a crossing. -/
private theorem regionStep_cross (p : ℕ) (o : Bool) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) (hp : p + 2 < r.row.length) (hx : p + 1 < x.1.length) :
    ((cross p o).regionStep x r).side = Function.update
        (Function.update r.side x.2.fresh
          (if (x.1[p]).2.2 then (r.fresh, r.row[p + 2]) else (r.row[p + 2], r.fresh)))
        (x.2.fresh + 1)
        (if (x.1[p + 1]).2.2 then (r.row[p], r.fresh) else (r.fresh, r.row[p])) ∧
      ((cross p o).regionStep x r).name = r.name ∧
      ((cross p o).regionStep x r).fresh = r.fresh + 1 := by
  rw [regionStep, List.drop_eq_getElem_cons (by omega : p < r.row.length),
    List.drop_eq_getElem_cons (by omega : p + 1 < r.row.length),
    List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons (by omega : p < x.1.length),
    List.drop_eq_getElem_cons hx]
  exact ⟨rfl, rfl, rfl⟩

/-- The regions after a curl. -/
private theorem regionStep_curl (p : ℕ) (o : Bool) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) (hp : p + 1 < r.row.length) (hx : p < x.1.length) :
    ((curl p o).regionStep x r).side = Function.update
        (Function.update r.side x.2.fresh
          (if (x.1[p]).2.2 then (r.row[p + 1], r.fresh) else (r.fresh, r.row[p + 1])))
        (x.2.fresh + 1)
        (if (x.1[p]).2.2 then (r.row[p], r.row[p + 1]) else (r.row[p + 1], r.row[p])) ∧
      ((curl p o).regionStep x r).name = r.name ∧
      ((curl p o).regionStep x r).fresh = r.fresh + 1 := by
  rw [regionStep, List.drop_eq_getElem_cons (by omega : p < r.row.length),
    List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hx]
  exact ⟨rfl, rfl, rfl⟩

/-- A cap numbers no region and touches no side of an arc. -/
private theorem regionStep_cap (p : ℕ) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) :
    ((SweepEvent.cap p).regionStep x r).side = r.side ∧
      ((SweepEvent.cap p).regionStep x r).fresh = r.fresh := by
  rw [regionStep]
  split
  · split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- A function of the regions that agrees on the two regions joined by a cap is a function of
the regions after the cap. -/
private theorem regionStep_cap_name (p : ℕ) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) (hp : p + 2 < r.row.length) {w : ℕ → ℚ}
    (hw : ∀ a b, r.name a = r.name b → w a = w b) (hyz : w r.row[p] = w r.row[p + 2])
    (a b : ℕ) (hab : ((SweepEvent.cap p).regionStep x r).name a =
      ((SweepEvent.cap p).regionStep x r).name b) : w a = w b := by
  rw [regionStep, List.drop_eq_getElem_cons (by omega : p < r.row.length),
    List.drop_eq_getElem_cons (by omega : p + 1 < r.row.length),
    List.drop_eq_getElem_cons hp] at hab
  dsimp only at hab
  by_cases hn : r.name r.row[p] = r.name r.row[p + 2]
  · rw [if_pos hn] at hab
    exact hw a b hab
  · rw [if_neg hn] at hab
    change (if r.name a = r.name r.row[p + 2] then r.name r.row[p] else r.name a) =
      if r.name b = r.name r.row[p + 2] then r.name r.row[p] else r.name b at hab
    by_cases ha : r.name a = r.name r.row[p + 2] <;> by_cases hb : r.name b = r.name r.row[p + 2]
    · exact hw a b (ha.trans hb.symm)
    · rw [if_pos ha, if_neg hb] at hab
      rw [hw a _ ha, ← hyz, hw _ b hab]
    · rw [if_neg ha, if_pos hb] at hab
      rw [hw a _ hab, hyz, hw b _ hb]
    · rw [if_neg ha, if_neg hb] at hab
      exact hw a b hab

/-! ### Potentials of flows on the arcs -/

/-- The regions on the two sides of a numbered arc are numbered. -/
theorem Reach.side_lt {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) {a : ℕ} (ha : a < x.2.fresh) :
    (r.side a).1 < r.fresh ∧ (r.side a).2 < r.fresh := by
  induction h generalizing a with
  | init => exact absurd ha (Nat.not_lt_zero a)
  | @step x r e hx hfit ih =>
    have hlen := hx.length_row
    have hwf := hx.wf
    cases e with
    | cup p V =>
      have hp : p < r.row.length := by
        have : p ≤ x.1.length := hfit
        omega
      obtain ⟨hs, -, hf⟩ := regionStep_cup p V x r hp
      have ha' : a < x.2.fresh + 1 := ha
      have hy := hwf.row_lt _ (List.getElem_mem hp)
      rw [hs, hf]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with hlt | rfl
      · rw [Function.update_of_ne hlt.ne]
        exact ⟨(ih hlt).1.trans (Nat.lt_succ_self _), (ih hlt).2.trans (Nat.lt_succ_self _)⟩
      · rw [Function.update_self]
        exact ⟨hy.trans (Nat.lt_succ_self _), Nat.lt_succ_self _⟩
    | cross p o =>
      have hx1 : p + 1 < x.1.length := hfit
      have hp : p + 2 < r.row.length := by omega
      obtain ⟨hs, -, hf⟩ := regionStep_cross p o x r hp hx1
      have ha' : a < x.2.fresh + 2 := by
        have h2 := ha
        rw [draw_cross_snd p o x hx1] at h2
        exact h2
      have hy := hwf.row_lt _ (List.getElem_mem (by omega : p < r.row.length))
      have hz := hwf.row_lt _ (List.getElem_mem hp)
      rw [hs, hf]
      by_cases h1 : a = x.2.fresh + 1
      · rw [h1, Function.update_self]
        split_ifs
        · exact ⟨hy.trans (Nat.lt_succ_self _), Nat.lt_succ_self _⟩
        · exact ⟨Nat.lt_succ_self _, hy.trans (Nat.lt_succ_self _)⟩
      · rw [Function.update_of_ne h1]
        by_cases h0 : a = x.2.fresh
        · rw [h0, Function.update_self]
          split_ifs
          · exact ⟨Nat.lt_succ_self _, hz.trans (Nat.lt_succ_self _)⟩
          · exact ⟨hz.trans (Nat.lt_succ_self _), Nat.lt_succ_self _⟩
        · rw [Function.update_of_ne h0]
          have hlt : a < x.2.fresh := by omega
          exact ⟨(ih hlt).1.trans (Nat.lt_succ_self _), (ih hlt).2.trans (Nat.lt_succ_self _)⟩
    | curl p o =>
      have hx1 : p < x.1.length := hfit
      have hp : p + 1 < r.row.length := by omega
      obtain ⟨hs, -, hf⟩ := regionStep_curl p o x r hp hx1
      have ha' : a < x.2.fresh + 2 := by
        have h2 := ha
        rw [draw_curl_snd p o x hx1] at h2
        exact h2
      have hy := hwf.row_lt _ (List.getElem_mem (by omega : p < r.row.length))
      have hz := hwf.row_lt _ (List.getElem_mem hp)
      rw [hs, hf]
      by_cases h1 : a = x.2.fresh + 1
      · rw [h1, Function.update_self]
        split_ifs
        · exact ⟨hy.trans (Nat.lt_succ_self _), hz.trans (Nat.lt_succ_self _)⟩
        · exact ⟨hz.trans (Nat.lt_succ_self _), hy.trans (Nat.lt_succ_self _)⟩
      · rw [Function.update_of_ne h1]
        by_cases h0 : a = x.2.fresh
        · rw [h0, Function.update_self]
          split_ifs
          · exact ⟨hz.trans (Nat.lt_succ_self _), Nat.lt_succ_self _⟩
          · exact ⟨Nat.lt_succ_self _, hz.trans (Nat.lt_succ_self _)⟩
        · rw [Function.update_of_ne h0]
          have hlt : a < x.2.fresh := by omega
          exact ⟨(ih hlt).1.trans (Nat.lt_succ_self _), (ih hlt).2.trans (Nat.lt_succ_self _)⟩
    | cap p =>
      obtain ⟨hs, hf⟩ := regionStep_cap p x r
      rw [draw_cap_fresh] at ha
      rw [hs, hf]
      exact ih ha

/-- A function of the regions stays one when its value at the next new region is changed. -/
theorem RegionState.WF.update_fresh {r : RegionState} (hwf : r.WF) {w : ℕ → ℚ}
    (hw : ∀ a b, r.name a = r.name b → w a = w b) (v : ℚ) (a b : ℕ)
    (hab : r.name a = r.name b) :
    Function.update w r.fresh v a = Function.update w r.fresh v b := by
  have key : ∀ c, r.name c = r.fresh → c = r.fresh := fun c hc => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hc (hwf.name_lt c hlt).ne
    · exact hne ((hwf.name_ge c hgt.le).symm.trans hc)
  by_cases ha : a = r.fresh
  · rw [ha, key b (by rw [← hab, ha]; exact hwf.name_ge _ le_rfl)]
  · have hb : b ≠ r.fresh := fun hb =>
      ha (key a (by rw [hab, hb]; exact hwf.name_ge _ le_rfl))
    rw [Function.update_of_ne ha, Function.update_of_ne hb]
    exact hw a b hab

/-- A potential of a flow on the arcs changes across an open strand by the flow on its arc,
counted with the direction of the strand. -/
theorem Reach.potential_row {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) {Z w : ℕ → ℚ}
    (hZ : ∀ a < x.2.fresh, w (r.side a).2 - w (r.side a).1 = Z a)
    (hw : ∀ a b, r.name a = r.name b → w a = w b) {j : ℕ} (hj : j < x.1.length) :
    w (r.row.getD (j + 1) 0) - w (r.row.getD j 0) =
      if (x.1[j]).2.2 then Z (x.1[j]).1 else -Z (x.1[j]).1 := by
  have hs := h.side_row hj
  have h2 := hZ _ (h.strand_lt (List.getElem_mem hj))
  by_cases hup : (x.1[j]).2.2 = true
  · rw [if_pos hup] at hs ⊢
    rw [← hw _ _ (congrArg Prod.fst hs), ← hw _ _ (congrArg Prod.snd hs)]
    exact h2
  · rw [if_neg hup] at hs ⊢
    rw [← hw _ _ (congrArg Prod.fst hs), ← hw _ _ (congrArg Prod.snd hs)]
    linarith

/-- A flow on the numbered arcs that obeys the law of Kirchhoff at every crossing, and is the
same on arcs joined by caps, has a potential: a function of the regions whose difference across
every arc, from the left of the strand to its right, is the flow on the arc. -/
theorem Reach.exists_arc_potential {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (Z : ℕ → ℚ)
    (hK : ∀ k ∈ x.2.crossings,
      (if k.1.2.2 then Z k.2.2.1 - Z k.1.1 else Z k.1.1 - Z k.2.2.1) +
        (if k.2.1.2.2 then Z k.2.2.2.1 - Z k.2.1.1 else Z k.2.1.1 - Z k.2.2.2.1) = 0)
    (hN : ∀ a b, x.2.name a = x.2.name b → Z a = Z b) :
    ∃ w : ℕ → ℚ, (∀ a < x.2.fresh, w (r.side a).2 - w (r.side a).1 = Z a) ∧
      ∀ a b, r.name a = r.name b → w a = w b := by
  induction h with
  | init => exact ⟨fun _ => 0, fun a ha => absurd ha (Nat.not_lt_zero a), fun _ _ _ => rfl⟩
  | @step x r e hx hfit ih =>
    obtain ⟨w, hZ, hw⟩ := ih (fun k hk => hK k ((crossings_drawAll_prefix [e] x).subset hk))
      (fun a b hab => hN a b (name_drawAll_eq [e] x hab))
    have hlen := hx.length_row
    have hwf := hx.wf
    have hrow : ∀ j (hj : j < x.1.length), w (r.row.getD (j + 1) 0) - w (r.row.getD j 0) =
        if (x.1[j]).2.2 then Z (x.1[j]).1 else -Z (x.1[j]).1 :=
      fun j hj => hx.potential_row hZ hw hj
    have hg : ∀ i (hi : i < r.row.length), r.row.getD i 0 = r.row[i] := fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    cases e with
    | cup p V =>
      have hp : p < r.row.length := by
        have : p ≤ x.1.length := hfit
        omega
      obtain ⟨hs, hn, -⟩ := regionStep_cup p V x r hp
      have hy := hwf.row_lt _ (List.getElem_mem hp)
      rw [hs, hn]
      refine ⟨Function.update w r.fresh (w r.row[p] + Z x.2.fresh), fun a ha => ?_,
        hwf.update_fresh hw _⟩
      have ha' : a < x.2.fresh + 1 := ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with hlt | rfl
      · rw [Function.update_of_ne hlt.ne, Function.update_of_ne (hx.side_lt hlt).1.ne,
          Function.update_of_ne (hx.side_lt hlt).2.ne]
        exact hZ a hlt
      · rw [Function.update_self]
        change Function.update w r.fresh _ r.fresh - Function.update w r.fresh _ r.row[p] = _
        rw [Function.update_self, Function.update_of_ne hy.ne]
        ring
    | cross p o =>
      have hx1 : p + 1 < x.1.length := hfit
      have hp : p + 2 < r.row.length := by omega
      obtain ⟨hs, hn, -⟩ := regionStep_cross p o x r hp hx1
      have hd := draw_cross_snd p o x hx1
      have hy := hwf.row_lt _ (List.getElem_mem (by omega : p < r.row.length))
      have hz := hwf.row_lt _ (List.getElem_mem hp)
      have hk := hK (x.1[p], x.1[p + 1], x.2.fresh, x.2.fresh + 1, o) (by
        rw [hd]
        exact List.mem_append_right _ (List.mem_singleton_self _))
      have h1 := hrow p (by omega)
      have h2 := hrow (p + 1) hx1
      rw [hg _ (by omega : p < r.row.length),
        hg _ (by omega : p + 1 < r.row.length)] at h1
      rw [hg _ (by omega : p + 1 < r.row.length),
        hg _ hp] at h2
      dsimp only at hk
      rw [hs, hn]
      refine ⟨Function.update w r.fresh
        (w r.row[p] + if (x.1[p + 1]).2.2 then Z (x.2.fresh + 1) else -Z (x.2.fresh + 1)),
        fun a ha => ?_, hwf.update_fresh hw _⟩
      have ha' : a < x.2.fresh + 2 := by
        have h2 := ha
        rw [hd] at h2
        exact h2
      by_cases e1 : a = x.2.fresh + 1
      · rw [e1, Function.update_self]
        by_cases hb : (x.1[p + 1]).2.2 = true
        · rw [if_pos hb, if_pos hb]
          change Function.update w r.fresh _ r.fresh - Function.update w r.fresh _ r.row[p] = _
          rw [Function.update_self, Function.update_of_ne hy.ne]
          ring
        · rw [if_neg hb, if_neg hb]
          change Function.update w r.fresh _ r.row[p] - Function.update w r.fresh _ r.fresh = _
          rw [Function.update_self, Function.update_of_ne hy.ne]
          ring
      · rw [Function.update_of_ne e1]
        by_cases e0 : a = x.2.fresh
        · rw [e0, Function.update_self]
          by_cases ha2 : (x.1[p]).2.2 = true
          · rw [if_pos ha2] at h1 hk ⊢
            change Function.update w r.fresh _ r.row[p + 2] -
              Function.update w r.fresh _ r.fresh = _
            rw [Function.update_self, Function.update_of_ne hz.ne]
            split_ifs at h2 hk ⊢ <;> linarith
          · rw [if_neg ha2] at h1 hk ⊢
            change Function.update w r.fresh _ r.fresh -
              Function.update w r.fresh _ r.row[p + 2] = _
            rw [Function.update_self, Function.update_of_ne hz.ne]
            split_ifs at h2 hk ⊢ <;> linarith
        · have hlt : a < x.2.fresh := by omega
          rw [Function.update_of_ne e0, Function.update_of_ne (hx.side_lt hlt).1.ne,
            Function.update_of_ne (hx.side_lt hlt).2.ne]
          exact hZ a hlt
    | curl p o =>
      have hx1 : p < x.1.length := hfit
      have hp : p + 1 < r.row.length := by omega
      obtain ⟨hs, hn, -⟩ := regionStep_curl p o x r hp hx1
      have hd := draw_curl_snd p o x hx1
      have hy := hwf.row_lt _ (List.getElem_mem (by omega : p < r.row.length))
      have hz := hwf.row_lt _ (List.getElem_mem hp)
      have hk := hK (x.1[p], (x.2.fresh, (x.1[p]).2), x.2.fresh, x.2.fresh + 1, o) (by
        rw [hd]
        exact List.mem_append_right _ (List.mem_singleton_self _))
      have h1 := hrow p hx1
      rw [hg _ (by omega : p < r.row.length),
        hg _ hp] at h1
      dsimp only at hk
      rw [hs, hn]
      refine ⟨Function.update w r.fresh
        (w r.row[p + 1] + if (x.1[p]).2.2 then Z x.2.fresh else -Z x.2.fresh),
        fun a ha => ?_, hwf.update_fresh hw _⟩
      have ha' : a < x.2.fresh + 2 := by
        have h2 := ha
        rw [hd] at h2
        exact h2
      by_cases e1 : a = x.2.fresh + 1
      · rw [e1, Function.update_self]
        by_cases ha2 : (x.1[p]).2.2 = true
        · rw [if_pos ha2] at h1
          simp only [if_pos ha2] at hk ⊢
          rw [Function.update_of_ne hy.ne, Function.update_of_ne hz.ne]
          linarith
        · rw [if_neg ha2] at h1
          simp only [if_neg ha2] at hk ⊢
          rw [Function.update_of_ne hy.ne, Function.update_of_ne hz.ne]
          linarith
      · rw [Function.update_of_ne e1]
        by_cases e0 : a = x.2.fresh
        · rw [e0, Function.update_self]
          by_cases ha2 : (x.1[p]).2.2 = true
          · rw [if_pos ha2, if_pos ha2]
            change Function.update w r.fresh _ r.fresh -
              Function.update w r.fresh _ r.row[p + 1] = _
            rw [Function.update_self, Function.update_of_ne hz.ne]
            ring
          · rw [if_neg ha2, if_neg ha2]
            change Function.update w r.fresh _ r.row[p + 1] -
              Function.update w r.fresh _ r.fresh = _
            rw [Function.update_self, Function.update_of_ne hz.ne]
            ring
        · have hlt : a < x.2.fresh := by omega
          rw [Function.update_of_ne e0, Function.update_of_ne (hx.side_lt hlt).1.ne,
            Function.update_of_ne (hx.side_lt hlt).2.ne]
          exact hZ a hlt
    | cap p =>
      obtain ⟨a, b, ha, hb, hau, hbu⟩ := hfit
      obtain ⟨hx1, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      obtain ⟨hx0, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      have hp : p + 2 < r.row.length := by omega
      obtain ⟨hs, -⟩ := regionStep_cap p x r
      have h1 := hrow p hx0
      have h2 := hrow (p + 1) hx1
      rw [hg _ (by omega : p < r.row.length),
        hg _ (by omega : p + 1 < r.row.length), if_neg (by simp [hau])] at h1
      rw [hg _ (by omega : p + 1 < r.row.length),
        hg _ hp, if_pos hbu] at h2
      have hab := hN _ _ (draw_cap_name p x hx1)
      rw [hs, draw_cap_fresh]
      exact ⟨w, hZ, regionStep_cap_name p x r hp hw (by linarith)⟩

/-- Every flow on the link diagram of a finished picture has a potential that is a function of
the regions: the winding number of the flow around a region. -/
theorem Reach.exists_region_potential {s : LinkState C} {r : RegionState}
    (h : Reach ([], s) r) (z : Fin s.crossings.length × ZMod 4 → ℚ)
    (hz : ∀ d, z (s.edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ u : ℕ → ℚ, ∀ d, z d = u (r.kappa d) - u (r.kappa (s.edge d)) := by
  classical
  have hP : Paired s 0 := h.paired
  -- the flow on the arc known under the number `n`, in the direction of its strand
  let F : ℕ → ℚ := fun n =>
    if hn : ∃ d, s.arcAt d = n then (if s.out hn.choose then z hn.choose else -z hn.choose)
    else 0
  have hF : ∀ d, F (s.arcAt d) = if s.out d then z d else -z d := fun d => by
    have hn : ∃ e, s.arcAt e = s.arcAt d := ⟨d, rfl⟩
    have hch := hn.choose_spec
    simp only [F, dif_pos hn]
    by_cases ho : s.out hn.choose = s.out d
    · rw [dart_eq_of_paired hP hch ho]
    · obtain ⟨-, h2, h3⟩ := edge_spec hP d
      have he : hn.choose = s.edge d := dart_eq_of_paired hP (hch.trans h2.symm) (by
        rw [h3]
        cases h4 : s.out hn.choose <;> cases h5 : s.out d <;> simp_all)
      rw [he, h3, hz]
      cases s.out d <;> simp
  have hrow : ∀ d : Fin s.crossings.length × ZMod 4,
      F (s.name (s.rawArc d)) = if s.out d then z d else -z d := hF
  obtain ⟨w, hZ, hw⟩ := h.exists_arc_potential (fun a => F (s.name a)) (fun k hk => by
    obtain ⟨c, rfl⟩ := List.mem_iff_get.mp hk
    have h0 := hrow (c, 0)
    have h1 := hrow (c, 1)
    have h2 := hrow (c, 2)
    have h3 := hrow (c, 3)
    have hsum : z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0 :=
      (Fin.sum_univ_four fun i : ZMod 4 => z (c, i)).symm.trans (hc c)
    change F (s.name (s.crossings.get c).1.1) = _ at h0
    change F (s.name (s.crossings.get c).2.1.1) = _ at h1
    change F (s.name (s.crossings.get c).2.2.1) = _ at h2
    change F (s.name (s.crossings.get c).2.2.2.1) = _ at h3
    have o0 : s.out (c, 0) = !(s.crossings.get c).1.2.2 := rfl
    have o1 : s.out (c, 1) = !(s.crossings.get c).2.1.2.2 := rfl
    have o2 : s.out (c, 2) = (s.crossings.get c).1.2.2 := rfl
    have o3 : s.out (c, 3) = (s.crossings.get c).2.1.2.2 := rfl
    rw [o0] at h0
    rw [o1] at h1
    rw [o2] at h2
    rw [o3] at h3
    change (if (s.crossings.get c).1.2.2 then
        F (s.name (s.crossings.get c).2.2.1) - F (s.name (s.crossings.get c).1.1)
      else F (s.name (s.crossings.get c).1.1) - F (s.name (s.crossings.get c).2.2.1)) +
      (if (s.crossings.get c).2.1.2.2 then
        F (s.name (s.crossings.get c).2.2.2.1) - F (s.name (s.crossings.get c).2.1.1)
      else F (s.name (s.crossings.get c).2.1.1) - F (s.name (s.crossings.get c).2.2.2.1)) = 0
    rw [h0, h1, h2, h3]
    cases (s.crossings.get c).1.2.2 <;> cases (s.crossings.get c).2.1.2.2 <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] <;>
      linarith) (fun a b hab => congrArg F hab)
  have hwf := h.wf
  have hname : ∀ a, w (r.name a) = w a := fun a => hw _ _ (hwf.name_name a)
  refine ⟨w, fun d => ?_⟩
  obtain ⟨h1, h2⟩ := h.side_dart d
  have hI := hZ _ (h.rawArc_lt d)
  have hd := hrow d
  change w (r.side (s.rawArc d)).2 - w (r.side (s.rawArc d)).1 = F (s.name (s.rawArc d)) at hI
  change r.kappa d = r.name (if s.out d then (r.side (s.rawArc d)).2
    else (r.side (s.rawArc d)).1) at h1
  change r.kappa (d.1, d.2 + 1) = r.name (if s.out d then (r.side (s.rawArc d)).1
    else (r.side (s.rawArc d)).2) at h2
  rw [h.kappa_edge d, h1, h2, hname, hname]
  cases ho : s.out d
  · rw [ho] at hd
    simp only [Bool.false_eq_true, if_false] at hd ⊢
    linarith
  · rw [ho] at hd
    simp only [if_true] at hd ⊢
    linarith

end RibbonDiagramB
