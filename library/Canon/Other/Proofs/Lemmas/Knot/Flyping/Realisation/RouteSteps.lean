import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Regions

/-!
# The steps of the routes

The route of a slot passes lattice points one step at a time. Each step along a drawn side
determines the route and its place on it, and the route of the other end of an edge is the same
route run backwards.

## Main definitions

* `Canon.UnorientedDiagram.Layout.routePoint`, `Canon.UnorientedDiagram.Layout.routeStep`: the
  points and directions of a route.
* `Canon.UnorientedDiagram.Layout.routeSpot`: the vertices over them.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.eq_of_routeStep`: a step is on one route, once.
* `Canon.UnorientedDiagram.Layout.IsValid.exists_routeStep_eq`: every drawn side is a step.
* `Canon.UnorientedDiagram.Layout.IsValid.eq_or_eq_edge_of_routePoint`: where routes meet.
-/

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram}

/-- The point reached from `v` by the first `i` of the listed steps. -/
def stepPoint (v : ℤ × ℤ) : List (Fin 4) → ℕ → ℤ × ℤ
  | [], _ => v
  | _ :: _, 0 => v
  | d :: l, i + 1 => stepPoint (v + axisVector d) l i

variable (P : D.Layout)

/-- The lattice point reached along the route of a slot after `i` steps. -/
def routePoint (x : Fin D.numCrossings × Fin 4) (i : ℕ) : ℤ × ℤ :=
  stepPoint (P.crossingPoint x.1) (P.routeDirections x) i

/-- The direction of a step of the route of a slot. -/
def routeStep (x : Fin D.numCrossings × Fin 4) (i : ℕ) : Fin 4 :=
  (P.routeDirections x).getD i 0

/-- The number of steps of the route of a slot. -/
abbrev routeLength (x : Fin D.numCrossings × Fin 4) : ℕ := (P.routeDirections x).length

variable {P}

/-- No steps reach no further. -/
@[simp] theorem stepPoint_zero (v : ℤ × ℤ) (l : List (Fin 4)) : stepPoint v l 0 = v := by
  cases l <;> rfl

/-- One more step moves by its direction. -/
theorem stepPoint_succ :
    ∀ (v : ℤ × ℤ) (l : List (Fin 4)) {i : ℕ}, i < l.length →
      stepPoint v l (i + 1) = stepPoint v l i + axisVector (l.getD i 0)
  | v, d :: l, 0, _ => by simp [stepPoint]
  | v, d :: l, i + 1, h => by
    simpa [stepPoint] using stepPoint_succ (v + axisVector d) l (Nat.lt_of_succ_lt_succ h)

namespace IsRoute

/-- The points and steps of a route. -/
theorem steps {v w : ℤ × ℤ} {l : List (Fin 4)} (h : P.IsRoute v l w) :
    stepPoint v l l.length = w ∧
      (∀ i < l.length, P.IsSide (stepPoint v l i) (l.getD i 0)) ∧
      (∀ i, 0 < i → i < l.length → (∀ c, stepPoint v l i ≠ P.crossingPoint c) ∧
        l.getD i 0 ≠ l.getD (i - 1) 0 + 2) := by
  induction h with
  | @single v d hs =>
    refine ⟨by simp [stepPoint], fun i hi => ?_, fun i h0 hi => ?_⟩
    · obtain rfl : i = 0 := by simp at hi; omega
      simpa using hs
    · simp at hi; omega
  | @cons v w d e l hs hc hne hl ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by simpa [stepPoint] using h1, fun i hi => ?_, fun i h0 hi => ?_⟩
    · rcases i with _ | i
      · simpa using hs
      · simpa [stepPoint] using h2 i (by simpa using hi)
    · rcases i with _ | _ | i
      · omega
      · exact ⟨by simpa [stepPoint] using hc, by simpa using hne⟩
      · simpa [stepPoint] using h3 (i + 1) (Nat.succ_pos i) (by simpa using hi)

end IsRoute

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- A route ends at the crossing of the other end of its edge. -/
theorem routePoint_length (x : Fin D.numCrossings × Fin 4) :
    P.routePoint x (P.routeLength x) = P.crossingPoint (D.edge x).1 :=
  (hP.isRoute_routeDirections x).steps.1

/-- The steps of a route run along drawn sides. -/
theorem isSide_routeStep {x : Fin D.numCrossings × Fin 4} {i : ℕ} (hi : i < P.routeLength x) :
    P.IsSide (P.routePoint x i) (P.routeStep x i) :=
  (hP.isRoute_routeDirections x).steps.2.1 i hi

/-- Between its ends a route passes no crossing and does not turn back. -/
theorem routePoint_ne {x : Fin D.numCrossings × Fin 4} {i : ℕ} (h0 : 0 < i)
    (hi : i < P.routeLength x) :
    (∀ c, P.routePoint x i ≠ P.crossingPoint c) ∧
      P.routeStep x i ≠ P.routeStep x (i - 1) + 2 :=
  (hP.isRoute_routeDirections x).steps.2.2 i h0 hi

omit hP in
/-- A route starts at its crossing. -/
theorem routePoint_zero (x : Fin D.numCrossings × Fin 4) :
    P.routePoint x 0 = P.crossingPoint x.1 := stepPoint_zero _ _

omit hP in
/-- One more step. -/
theorem routePoint_succ {x : Fin D.numCrossings × Fin 4} {i : ℕ} (hi : i < P.routeLength x) :
    P.routePoint x (i + 1) = P.routePoint x i + axisVector (P.routeStep x i) :=
  stepPoint_succ _ _ hi

/-- Every route has at least three steps. -/
theorem two_lt_routeLength (x : Fin D.numCrossings × Fin 4) : 2 < P.routeLength x := by
  have h1 := List.length_pos_iff.2 (hP.isRoute_halfDirections x).ne_nil
  have h2 := List.length_pos_iff.2 (hP.isRoute_halfDirections (D.edge x)).ne_nil
  have h3 : P.abscissa (D.edge x) ≠ P.abscissa x := fun h =>
    D.edge_ne x (hP.abscissa_inj (congrArg Int.cast h))
  simp only [routeLength, routeDirections, List.length_append, List.length_map,
    List.length_reverse, List.length_replicate]
  omega

/-- The first step is along the arm. -/
theorem routeStep_zero (x : Fin D.numCrossings × Fin 4) :
    P.routeStep x 0 = P.armDirection x := by
  have := hP.head?_routeDirections x
  rw [List.head?_eq_getElem?] at this
  simp [routeStep, List.getD_eq_getElem?_getD, this]

/-- The last step runs against the arm at the other end. -/
theorem routeStep_last (x : Fin D.numCrossings × Fin 4) :
    P.routeStep x (P.routeLength x - 1) = P.armDirection (D.edge x) + 2 := by
  have := hP.getLast?_routeDirections x
  rw [List.getLast?_eq_getElem?] at this
  simp [routeStep, routeLength, List.getD_eq_getElem?_getD, this]

omit hP in
/-- The arm tells the slot. -/
theorem armDirection_injective (c : Fin D.numCrossings) (s t : Fin 4)
    (h : P.armDirection (c, s) = P.armDirection (c, t)) : s = t := by
  simpa [armDirection] using h

/-- **A step is on one route, once.** -/
theorem eq_of_routeStep {x y : Fin D.numCrossings × Fin 4} {i j : ℕ} (hi : i < P.routeLength x)
    (hj : j < P.routeLength y) (hv : P.routePoint x i = P.routePoint y j)
    (hd : P.routeStep x i = P.routeStep y j) : x = y ∧ i = j := by
  induction i generalizing j with
  | zero =>
    rcases j with _ | j
    · rw [routePoint_zero, routePoint_zero] at hv
      have hc := hP.crossingPoint_injective hv
      rw [hP.routeStep_zero, hP.routeStep_zero] at hd
      obtain ⟨c, s⟩ := x
      obtain ⟨c', t⟩ := y
      obtain rfl : c = c' := hc
      exact ⟨Prod.ext rfl (armDirection_injective c s t hd), rfl⟩
    · exact absurd (hv.symm.trans (routePoint_zero x)) ((hP.routePoint_ne j.succ_pos hj).1 x.1)
  | succ i ih =>
    obtain ⟨hxc, hxt⟩ := hP.routePoint_ne i.succ_pos hi
    rcases j with _ | j
    · exact absurd (hv.trans (routePoint_zero y)) (hxc y.1)
    obtain ⟨-, hyt⟩ := hP.routePoint_ne j.succ_pos hj
    have hi' : i < P.routeLength x := by omega
    have hj' : j < P.routeLength y := by omega
    have h1 : P.IsSide (P.routePoint x (i + 1)) (P.routeStep x i + 2) := by
      rw [routePoint_succ hi', isSide_add]; exact hP.isSide_routeStep hi'
    have h2 : P.IsSide (P.routePoint x (i + 1)) (P.routeStep y j + 2) := by
      rw [hv, routePoint_succ hj', isSide_add]; exact hP.isSide_routeStep hj'
    have hback : P.routeStep x i = P.routeStep y j := by
      rcases hP.eq_or_eq_of_isSide hxc hxt (hP.isSide_routeStep hi) h1 h2 with e | e
      · exact absurd (hd.symm.trans e.symm) hyt
      · exact (add_right_cancel e).symm
    obtain ⟨rfl, rfl⟩ := ih hi' hj' (by
      rw [routePoint_succ hi', routePoint_succ hj', hback] at hv
      exact add_right_cancel hv) hback
    exact ⟨rfl, rfl⟩

/-- The route of the other end of an edge is the route run backwards. -/
theorem routeDirections_edge (x : Fin D.numCrossings × Fin 4) :
    P.routeDirections (D.edge x) = (P.routeDirections x).reverse.map (· + 2) := by
  have h : P.abscissa (D.edge x) ≠ P.abscissa x := fun h =>
    D.edge_ne x (hP.abscissa_inj (congrArg Int.cast h))
  simp only [routeDirections, D.edge_edge, List.reverse_append, List.map_append, List.append_assoc,
    List.reverse_reverse, List.reverse_replicate, List.map_replicate, List.map_map,
    List.map_reverse]
  have h2 : ((fun d : Fin 4 => d + 2) ∘ fun d => d + 2) = id := funext fun d => by
    simp only [Function.comp_apply, id_eq]; omega
  rw [h2, List.map_id, show (P.abscissa x - P.abscissa (D.edge x)).natAbs =
    (P.abscissa (D.edge x) - P.abscissa x).natAbs by omega]
  rcases h.lt_or_gt with h | h
  · rw [if_neg h.not_gt, if_pos h]; rfl
  · rw [if_pos h, if_neg h.not_gt]; rfl

/-- The edge has as many steps from either end. -/
theorem routeLength_edge (x : Fin D.numCrossings × Fin 4) :
    P.routeLength (D.edge x) = P.routeLength x := by
  simp [routeLength, hP.routeDirections_edge]

/-- A step backwards is a step of the other end. -/
theorem routeStep_edge (x : Fin D.numCrossings × Fin 4) {i : ℕ} (hi : i < P.routeLength x) :
    P.routeStep (D.edge x) i = P.routeStep x (P.routeLength x - 1 - i) + 2 := by
  have hk : P.routeLength x - 1 - i < P.routeLength x := by omega
  simp only [routeLength] at hi hk ⊢
  simp only [routeStep, hP.routeDirections_edge, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_reverse hi]
  simp [List.getElem?_eq_getElem hk]

/-- The points of the other end are the points in reverse. -/
theorem routePoint_edge (x : Fin D.numCrossings × Fin 4) {i : ℕ} (hi : i ≤ P.routeLength x) :
    P.routePoint (D.edge x) i = P.routePoint x (P.routeLength x - i) := by
  induction i with
  | zero => rw [routePoint_zero, Nat.sub_zero, hP.routePoint_length]
  | succ i ih =>
    have hi' : i < P.routeLength x := hi
    rw [routePoint_succ (by rw [hP.routeLength_edge]; exact hi'), ih hi'.le,
      hP.routeStep_edge x hi', show P.routeLength x - (i + 1) = P.routeLength x - 1 - i by omega,
      show P.routeLength x - i = P.routeLength x - 1 - i + 1 by omega,
      routePoint_succ (by omega), axisVector_add_two, add_neg_cancel_right]

/-- **Where routes meet.** Short of their ends two routes pass one point only at one place of one
route, at the start of two at one crossing, or on one edge from its two ends. -/
theorem eq_or_eq_edge_of_routePoint {x y : Fin D.numCrossings × Fin 4} {i j : ℕ}
    (hi : i < P.routeLength x) (hj : j < P.routeLength y)
    (hv : P.routePoint x i = P.routePoint y j) :
    (x = y ∧ i = j) ∨ (i = 0 ∧ j = 0 ∧ x.1 = y.1) ∨ y = D.edge x := by
  rcases i.eq_zero_or_pos with rfl | hi0
  · rcases j.eq_zero_or_pos with rfl | hj0
    · rw [routePoint_zero, routePoint_zero] at hv
      exact .inr (.inl ⟨rfl, rfl, hP.crossingPoint_injective hv⟩)
    · exact absurd (hv.symm.trans (routePoint_zero x)) ((hP.routePoint_ne hj0 hj).1 x.1)
  obtain ⟨hxc, hxt⟩ := hP.routePoint_ne hi0 hi
  have hi' : i - 1 < P.routeLength x := by omega
  have h1 : P.IsSide (P.routePoint x i) (P.routeStep x (i - 1) + 2) := by
    rw [show P.routePoint x i = P.routePoint x (i - 1 + 1) by rw [Nat.sub_add_cancel hi0],
      routePoint_succ hi', isSide_add]
    exact hP.isSide_routeStep hi'
  rcases hP.eq_or_eq_of_isSide hxc hxt (hP.isSide_routeStep hi) h1
      (hv ▸ hP.isSide_routeStep hj) with e | e
  · exact .inl (hP.eq_of_routeStep hi hj hv e.symm)
  · refine .inr (.inr ?_)
    have hlen := hP.routeLength_edge x
    refine (hP.eq_of_routeStep (x := D.edge x) (i := P.routeLength x - i) (by omega) hj
      ?_ ?_).1.symm
    · rw [hP.routePoint_edge x (Nat.sub_le _ _),
        show P.routeLength x - (P.routeLength x - i) = i by omega, hv]
    · rw [hP.routeStep_edge x (by omega),
        show P.routeLength x - 1 - (P.routeLength x - i) = i - 1 by omega, e]

/-- **Every drawn side is a step of a route.** -/
theorem exists_routeStep_eq {v : ℤ × ℤ} {d : Fin 4} (h : P.IsSide v d) :
    ∃ x i, i < P.routeLength x ∧ P.routePoint x i = v ∧ P.routeStep x i = d := by
  have hfwd : ∀ x i, i < P.routeLength x → ∀ v d, P.routePoint x i = v → P.routeStep x i = d →
      ∃ y j, j < P.routeLength y ∧ P.routePoint y j = v + axisVector d ∧
        P.routeStep y j = d + 2 := fun x i hi v d hv hd => by
    refine ⟨D.edge x, P.routeLength x - 1 - i, by rw [hP.routeLength_edge]; omega, ?_, ?_⟩
    · rw [hP.routePoint_edge x (by omega),
        show P.routeLength x - (P.routeLength x - 1 - i) = i + 1 by omega, routePoint_succ hi,
        hv, hd]
    · rw [hP.routeStep_edge x (by omega),
        show P.routeLength x - 1 - (P.routeLength x - 1 - i) = i by omega, hd]
  refine hP.side_induction
    (Q := fun v d => ∃ x i, i < P.routeLength x ∧ P.routePoint x i = v ∧ P.routeStep x i = d)
    (fun c q => ?_) (fun v d => ?_) (fun v d e hc hde hd he ⟨x, i, hi, hv, hs⟩ => ?_) h
  · refine ⟨(c, q + P.first c + 2), 0, (hP.two_lt_routeLength _).trans' two_pos,
      routePoint_zero _, ?_⟩
    rw [hP.routeStep_zero, armDirection]
    simp only
    omega
  · refine ⟨fun ⟨x, i, hi, hv, hs⟩ => ?_, fun ⟨x, i, hi, hv, hs⟩ => hfwd x i hi v d hv hs⟩
    have := hfwd x i hi _ _ hv hs
    rwa [axisVector_add_two, add_neg_cancel_right, show d + 2 + 2 = d by omega] at this
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := Nat.exists_eq_succ_of_ne_zero fun g => hc x.1 <| by
      rw [← hv, g, routePoint_zero]
    have hi' : i < P.routeLength x := by omega
    have hback : P.IsSide v (P.routeStep x i + 2) := by
      rw [← hv, routePoint_succ hi', isSide_add]
      exact hP.isSide_routeStep hi'
    rcases hP.eq_or_eq_of_isSide hc hde hd he hback with g | g
    · exact absurd (hs.trans g.symm) (hP.routePoint_ne i.succ_pos hi).2
    · have := hfwd x i hi' _ _ rfl rfl
      rwa [← routePoint_succ hi', hv, g] at this

end IsValid

variable (P)

/-- The vertex over the end of an edge at a slot: over the crossing for an upper strand. -/
def endSpot (x : Fin D.numCrossings × Fin 4) : Spot D :=
  if (x.2 : ℕ) % 2 = 1 then .over x.1 else .under x.1

/-- The vertices of the route of a slot in space. -/
def routeSpot (x : Fin D.numCrossings × Fin 4) (i : ℕ) : Spot D :=
  if i = 0 then endSpot x
  else if i < P.routeLength x then .point (P.routePoint x i) else endSpot (D.edge x)

variable {P} (hP : P.IsValid)
include hP

/-- The end of an edge is the vertex over the crossing seen along its arm. -/
theorem IsValid.spotAt_armDirection (x : Fin D.numCrossings × Fin 4) :
    P.spotAt (P.crossingPoint x.1) (P.armDirection x) = endSpot x := by
  have h : ∃ c, P.crossingPoint x.1 = P.crossingPoint c := ⟨x.1, rfl⟩
  rw [spotAt, dif_pos h, endSpot]
  have e : h.choose = x.1 := (hP.crossingPoint_injective h.choose_spec).symm
  rw [e, armDirection, show P.first x.1 + (x.2 - P.first x.1 + 2) + 2 = x.2 by omega]

/-- The vertices of the other end of an edge are the vertices in reverse. -/
theorem IsValid.routeSpot_edge {x : Fin D.numCrossings × Fin 4} {i : ℕ}
    (hi : i ≤ P.routeLength x) :
    P.routeSpot (D.edge x) (P.routeLength x - i) = P.routeSpot x i := by
  have hl := hP.two_lt_routeLength x
  simp only [routeSpot, hP.routeLength_edge, D.edge_edge]
  rcases i.eq_zero_or_pos with rfl | h0
  · rw [if_pos rfl, Nat.sub_zero, if_neg (by omega), if_neg (lt_irrefl _)]
  rcases hi.lt_or_eq with h | rfl
  · rw [if_neg h0.ne', if_pos h, if_neg (by omega), if_pos (by omega),
      hP.routePoint_edge x (Nat.sub_le _ _),
      show P.routeLength x - (P.routeLength x - i) = i by omega]
  · rw [if_neg h0.ne', if_neg (lt_irrefl _), Nat.sub_self, if_pos rfl]

/-- The vertices of a route are those over its sides, seen from either end. -/
theorem IsValid.routeSpot_eq_spotAt {x : Fin D.numCrossings × Fin 4} {i : ℕ}
    (hi : i < P.routeLength x) :
    P.routeSpot x i = P.spotAt (P.routePoint x i) (P.routeStep x i) ∧
      P.routeSpot x (i + 1) = P.spotAt (P.routePoint x (i + 1)) (P.routeStep x i + 2) := by
  have off : ∀ k, 0 < k → k < P.routeLength x → ∀ d,
      P.routeSpot x k = P.spotAt (P.routePoint x k) d := fun k h0 hk d => by
    rw [routeSpot, if_neg h0.ne', if_pos hk, spotAt, dif_neg]
    exact fun ⟨c, h⟩ => (hP.routePoint_ne h0 hk).1 c h
  constructor
  · rcases i.eq_zero_or_pos with rfl | h0
    · rw [routeSpot, if_pos rfl, IsValid.routePoint_zero, hP.routeStep_zero,
        hP.spotAt_armDirection]
    · exact off i h0 hi _
  · rcases (Nat.succ_le_of_lt hi).lt_or_eq with h | h
    · exact off _ i.succ_pos h _
    · replace h : i + 1 = P.routeLength x := h
      rw [routeSpot, if_neg (by omega), if_neg (by omega), h, hP.routePoint_length,
        show i = P.routeLength x - 1 by omega, hP.routeStep_last,
        show P.armDirection (D.edge x) + 2 + 2 = P.armDirection (D.edge x) by omega,
        hP.spotAt_armDirection]

end Canon.UnorientedDiagram.Layout
