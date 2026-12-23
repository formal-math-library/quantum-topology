/-
The change of the edge numbers under the slide of any run at a vertex of a pants pattern.
-/
import Canon.Lemmas.Surface.PantsPattern.CornerSlide

/-!
# The slide of a run at a vertex of a pants pattern, on the edges

Ten edge ends meet at the vertex on a curve of a pants pattern: the two ends of the loop on
the curve, with the indices `0` and `5` in the order of the corner permutation, the four arcs
of one pair of pants at its port, with the indices `1, …, 4`, and the four arcs of the other
one, with the indices `6, …, 9`.  The slide of the run of the length `m` which starts at the
corner with the index `a` shifts the edge ends with the indices `a, …, a + m` by `-1` and the
others by `1` (`Surface.PantsPattern.endShift`).  This file adds the shifts of the two ends of
every edge: the number of points on an edge changes by `Surface.PantsPattern.runShift`.

## Main definitions and statements

* `Surface.PantsPattern.endShift`: the shift of an edge end at the vertex.
* `Surface.PantsPattern.arcEnd`: the index of the end of an arc of a pair of pants at a port.
* `Surface.PantsPattern.runShift`: the change of the number of points on an edge.
* `Surface.PantsPattern.slideShift_add_partner`: the shifts of the two ends of a side add up
  to the change on its edge, for every run at the vertex.
-/

open Sum

namespace Surface

open IdealRealization

namespace PantsPattern

variable {P Γ : Type*} {Q : PantsPattern P Γ} {p p' : P} {j j' : Fin 3}

/-- The shift of the edge end with the index `i` at a vertex of a pants pattern under the
slide of the run of the length `m` which starts at the corner with the index `a`: `-1` for the
indices `a, …, a + m`, which the run crosses, and `1` for the others. -/
def endShift (a : ZMod 10) (m : ℕ) (i : ZMod 10) : ℤ :=
  if (i - a).val ≤ m then -1 else 1

/-- The slide of a run at a vertex of a pants pattern shifts the edge end at which the side of
the corner with the index `i` starts by `endShift`. -/
theorem slideShift_vertexCorner_eq_endShift (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (a i : ZMod 10) (m : ℕ) :
    slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (Q.vertexCorner p j p' j' i) = endShift a m i :=
  slideShift_vertexCorner hc h a i m

/-- The place, among the four arcs of a pair of pants of the colour `c` at its port `j`, of an
arc with an end at this port, in the order in which they start at the four corners which
follow the first one: the arc from the port `j` of the colour `c`, the two arcs to the port
`j` of the colours `c` and `!c`, and the arc from the port `j` of the colour `!c`. -/
def arcEnd (c : Bool) (j : Fin 3) (x : Fin 3 × Bool) : Option (Fin 4) :=
  if x.1 = j then (if x.2 = c then some 0 else some 3)
  else if x.1 = j - 1 then (if x.2 = c then some 1 else some 2) else none

/-- Each of the last four corners at a port starts the arc with its place. -/
theorem exists_localSide_localCorner_succ_arcEnd :
    ∀ (c : Bool) (j : Fin 3) (i : Fin 4), ∃ x,
      localSide c (localCorner c j i.succ).1 (localCorner c j i.succ).2 = inr x ∧
        arcEnd c j x = some i := by
  decide

/-- An arc with a place among the arcs at the port `j` does not join the two other ports. -/
theorem fst_ne_of_arcEnd_eq_some :
    ∀ (c : Bool) (j : Fin 3) (x : Fin 3 × Bool) (i : Fin 4), arcEnd c j x = some i →
      x.1 ≠ j + 1 := by
  decide

open Classical in
/-- The change of the number of points on an edge of a pants pattern under the slide of the
run of the length `m` which starts at the corner with the index `a` of the vertex on the
common curve of the pair of pants `p`, at its port `j`, and the pair of pants `p'`, at its
port `j'`: the shifts of the two ends of the loop on this curve, the shift of the end at this
vertex of each of the four arcs of `p` and of the four arcs of `p'` at the vertex, and no
change on the other edges. -/
noncomputable def runShift (Q : PantsPattern P Γ) (p : P) (j : Fin 3) (p' : P) (j' : Fin 3)
    (a : ZMod 10) (m : ℕ) : Γ ⊕ P × Fin 3 × Bool → ℤ
  | .inl c => if c = Q.curve p j then endShift a m 0 + endShift a m 5 else 0
  | .inr (q, x) =>
      if q = p then (arcEnd (Q.colour p) j x).elim 0 fun i => endShift a m ((i : ℕ) + 1)
      else if q = p' then (arcEnd (Q.colour p') j' x).elim 0 fun i => endShift a m ((i : ℕ) + 6)
      else 0

variable (Q) in
/-- The change of the number of points on the loop at the vertex of a run. -/
theorem runShift_inl_curve (p : P) (j : Fin 3) (p' : P) (j' : Fin 3) (a : ZMod 10) (m : ℕ) :
    Q.runShift p j p' j' a m (inl (Q.curve p j)) = endShift a m 0 + endShift a m 5 := by
  simp [runShift]

variable (Q) in
/-- The change of the number of points on the arc which starts at one of the last four corners
of the first pair of pants at the vertex of a run. -/
theorem runShift_side_portCorner_succ (p : P) (j : Fin 3) (p' : P) (j' : Fin 3) (a : ZMod 10)
    (m : ℕ) (i : Fin 4) :
    Q.runShift p j p' j' a m (Q.side (Q.portCorner p j i.succ).1 (Q.portCorner p j i.succ).2) =
      endShift a m ((i : ℕ) + 1) := by
  obtain ⟨x, hx, hi⟩ := exists_localSide_localCorner_succ_arcEnd (Q.colour p) j i
  rw [side_eq]
  change Q.runShift p j p' j' a m (Sum.map (Q.curve p) (Prod.mk p)
    (localSide (Q.colour p) (localCorner (Q.colour p) j i.succ).1
      (localCorner (Q.colour p) j i.succ).2)) = _
  rw [hx, Sum.map_inr]
  simp [runShift, hi]

/-- The change of the number of points on the arc which starts at one of the last four corners
of the second pair of pants at the vertex of a run. -/
theorem runShift_side_portCorner_succ' (hc : Q.colour p' = !Q.colour p) (a : ZMod 10) (m : ℕ)
    (i : Fin 4) :
    Q.runShift p j p' j' a m
        (Q.side (Q.portCorner p' j' i.succ).1 (Q.portCorner p' j' i.succ).2) =
      endShift a m ((i : ℕ) + 6) := by
  have hpp : p' ≠ p := by
    rintro rfl
    cases hp : Q.colour p' <;> simp [hp] at hc
  obtain ⟨x, hx, hi⟩ := exists_localSide_localCorner_succ_arcEnd (Q.colour p') j' i
  rw [side_eq]
  change Q.runShift p j p' j' a m (Sum.map (Q.curve p') (Prod.mk p')
    (localSide (Q.colour p') (localCorner (Q.colour p') j' i.succ).1
      (localCorner (Q.colour p') j' i.succ).2)) = _
  rw [hx, Sum.map_inr]
  simp [runShift, hi, hpp]

/-- The slide of a run on the ten edge ends at its vertex. -/
theorem slideShift_add_partner_vertexCorner (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (a : ZMod 10) (m : ℕ) (i : ZMod 10) :
    slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (Q.vertexCorner p j p' j' i) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m
        (partner Q.side (Q.vertexCorner p j p' j' i).1 (Q.vertexCorner p j p' j' i).2) =
      Q.runShift p j p' j' a m
        (Q.side (Q.vertexCorner p j p' j' i).1 (Q.vertexCorner p j p' j' i).2) := by
  -- an arc at the vertex has its other end at another vertex
  have arc : ∀ (q : (P × (Bool ⊕ Fin 3)) × Fin 3), Q.vert q.1 (q.2 + 1) ≠ Q.curve p j →
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (partner Q.side q.1 q.2) = 0 := by
    intro q hv
    rw [Q.partner_eq_cornerPerm]
    refine slideShift_eq_zero_of_vert_ne ?_ m
    rw [vert_vertexCorner h, Q.vert_cornerPerm]
    exact fun e => hv e.symm
  have loop : partner Q.side (p, inr j) 1 = Q.vertexCorner p j p' j' 5 := by
    rw [Q.partner_eq_cornerPerm]
    exact cornerPerm_vertexCorner hc h 4
  have loop' : partner Q.side (p', inr j') 1 = Q.vertexCorner p j p' j' 0 := by
    rw [Q.partner_eq_cornerPerm]
    exact cornerPerm_vertexCorner hc h 9
  -- the four arcs of the first pair of pants
  have keyA : ∀ i₀ : Fin 4,
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
          (Q.vertexCorner p j p' j' a) m (Q.portCorner p j i₀.succ) +
        slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
          (Q.vertexCorner p j p' j' a) m
          (partner Q.side (Q.portCorner p j i₀.succ).1 (Q.portCorner p j i₀.succ).2) =
        Q.runShift p j p' j' a m
          (Q.side (Q.portCorner p j i₀.succ).1 (Q.portCorner p j i₀.succ).2) := by
    intro i₀
    rw [arc _ (Q.vert_portCorner_succ_add_one_ne p j i₀), add_zero,
      Q.runShift_side_portCorner_succ, ← Q.vertexCorner_natCast p j p' j' i₀.succ,
      slideShift_vertexCorner_eq_endShift hc h]
    fin_cases i₀ <;> rfl
  -- the four arcs of the second pair of pants
  have keyB : ∀ i₀ : Fin 4,
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
          (Q.vertexCorner p j p' j' a) m (Q.portCorner p' j' i₀.succ) +
        slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
          (Q.vertexCorner p j p' j' a) m
          (partner Q.side (Q.portCorner p' j' i₀.succ).1 (Q.portCorner p' j' i₀.succ).2) =
        Q.runShift p j p' j' a m
          (Q.side (Q.portCorner p' j' i₀.succ).1 (Q.portCorner p' j' i₀.succ).2) := by
    intro i₀
    have e : Q.portCorner p' j' i₀.succ =
        Q.vertexCorner p j p' j' (((i₀.succ : Fin 5) : ℕ) + 5) := by
      rw [vertexCorner_add_five, vertexCorner_natCast]
    rw [arc _ (h ▸ Q.vert_portCorner_succ_add_one_ne p' j' i₀), add_zero,
      runShift_side_portCorner_succ' hc, e, slideShift_vertexCorner_eq_endShift hc h]
    fin_cases i₀ <;> rfl
  -- the two ends of the loop
  have keyC : slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (Q.vertexCorner p j p' j' 0) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (partner Q.side (p, inr j) 1) =
      Q.runShift p j p' j' a m (Q.side (Q.portCorner p j 0).1 (Q.portCorner p j 0).2) := by
    rw [loop, slideShift_vertexCorner_eq_endShift hc h,
      slideShift_vertexCorner_eq_endShift hc h, Q.side_portCorner_zero, runShift_inl_curve]
  have keyC' : slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (Q.vertexCorner p j p' j' 5) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (partner Q.side (p', inr j') 1) =
      Q.runShift p j p' j' a m (Q.side (Q.portCorner p' j' 0).1 (Q.portCorner p' j' 0).2) := by
    rw [loop', slideShift_vertexCorner_eq_endShift hc h,
      slideShift_vertexCorner_eq_endShift hc h, Q.side_portCorner_zero, h, runShift_inl_curve,
      add_comm]
  fin_cases i
  · exact keyC
  · exact keyA 0
  · exact keyA 1
  · exact keyA 2
  · exact keyA 3
  · exact keyC'
  · exact keyB 0
  · exact keyB 1
  · exact keyB 2
  · exact keyB 3

/-- **The slide of a run at a vertex of a pants pattern, on the edges.**  The slide of the run
of the length `m` which starts at the corner with the index `a` of the vertex changes the
number of points on every edge by `runShift`: the sum of the shifts of the two ends of the
edge. -/
theorem slideShift_add_partner (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (a : ZMod 10) (m : ℕ) (f : P × (Bool ⊕ Fin 3))
    (l : Fin 3) :
    slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (f, l) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (partner Q.side f l) =
      Q.runShift p j p' j' a m (Q.side f l) := by
  by_cases h1 : Q.vert f l = Q.curve p j
  · obtain ⟨i, hi⟩ := exists_vertexCorner_eq_of_vert_eq hc h (q := (f, l)) h1
    have h3 := slideShift_add_partner_vertexCorner hc h a m i
    rw [hi] at h3
    exact h3
  · by_cases h2 : Q.vert (partner Q.side f l).1 (partner Q.side f l).2 = Q.curve p j
    · obtain ⟨i, hi⟩ := exists_vertexCorner_eq_of_vert_eq hc h h2
      have h3 := slideShift_add_partner_vertexCorner hc h a m i
      rw [hi, partner_partner Q.sideLeTwo_side Q.not_isBoundarySide_side,
        (partner_spec (Q.not_isBoundarySide_side f l)).2] at h3
      rw [add_comm]
      exact h3
    · rw [slideShift_eq_zero_of_vert_ne
          (by rw [vert_vertexCorner h]; exact fun e => h1 e.symm),
        slideShift_eq_zero_of_vert_ne
          (by rw [vert_vertexCorner h]; exact fun e => h2 e.symm), add_zero]
      rw [Q.partner_eq_cornerPerm, Q.vert_cornerPerm] at h2
      rcases hs : Q.side f l with c | ⟨q, x⟩
      · -- a loop on another curve
        have hcne : c ≠ Q.curve p j := by
          rintro rfl
          rw [side_eq] at hs
          rcases hls : localSide (Q.colour f.1) f.2 l with j₁ | y
          · rw [hls, Sum.map_inl, inl.injEq] at hs
            rw [vert_eq, (localPort_of_localSide_eq_inl _ _ _ _ hls).1] at h1
            exact h1 hs
          · rw [hls] at hs
            exact absurd hs (by simp)
        simp [runShift, hcne]
      · have hq : ∀ i, ¬ (q = p ∧ arcEnd (Q.colour p) j x = some i) := by
          rintro i ⟨rfl, hi⟩
          rcases vert_eq_or_of_side_eq_inr (l := x.1) (b := x.2) hs
            (fst_ne_of_arcEnd_eq_some _ _ _ _ hi) with h3 | h3
          · exact h1 h3
          · exact h2 h3
        have hq' : ∀ i, ¬ (q = p' ∧ arcEnd (Q.colour p') j' x = some i) := by
          rintro i ⟨rfl, hi⟩
          rcases vert_eq_or_of_side_eq_inr (l := x.1) (b := x.2) hs
            (fst_ne_of_arcEnd_eq_some _ _ _ _ hi) with h3 | h3
          · exact h1 (h3.trans h)
          · exact h2 (h3.trans h)
        by_cases e1 : q = p
        · rcases hae : arcEnd (Q.colour p) j x with _ | i
          · simp [runShift, e1, hae]
          · exact absurd ⟨e1, hae⟩ (hq i)
        · by_cases e2 : q = p'
          · rcases hae : arcEnd (Q.colour p') j' x with _ | i
            · subst e2
              simp [runShift, e1, hae]
            · exact absurd ⟨e2, hae⟩ (hq' i)
          · simp [runShift, e1, e2]

end PantsPattern

end Surface
