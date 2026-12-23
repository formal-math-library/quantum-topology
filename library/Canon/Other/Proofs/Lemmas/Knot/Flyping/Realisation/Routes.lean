import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Sides

/-!
# The routes of the edges of a layout

The edge at a slot runs along drawn sides from its crossing down, across and up to its cap and
back down to the crossing at its other end. It never turns back and passes no crossing between
its ends, and every drawn side lies on the route of some slot.

## Main definitions

* `Canon.UnorientedDiagram.Layout.routeDirections`: the directions of the steps of an edge.
* `Canon.UnorientedDiagram.Layout.IsRoute`: a walk along sides without turns back or crossings
  between its ends.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.isRoute_routeDirections`.
-/

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The row on which the edge at a slot runs across from its crossing. -/
def stubRow (x : Fin D.numCrossings × Fin 4) : ℤ :=
  if x.2 = P.first x.1 + 1 then 4 * P.birth x.1 - 2 else 4 * P.birth x.1

/-- The steps from a crossing to the cap of the edge at one of its slots. -/
def halfDirections (x : Fin D.numCrossings × Fin 4) : List (Fin 4) :=
  List.replicate (4 * (P.birth x.1 : ℤ) - P.stubRow x).toNat 3 ++
    List.replicate (P.abscissa x - (P.crossingPoint x.1).1).natAbs
      (if x.2 = P.first x.1 then 2 else 0) ++
    List.replicate (P.top x - P.stubRow x).toNat 1

/-- The steps of the edge at a slot, from its crossing to that of its other end. -/
def routeDirections (x : Fin D.numCrossings × Fin 4) : List (Fin 4) :=
  P.halfDirections x ++
    List.replicate (P.abscissa (D.edge x) - P.abscissa x).natAbs
      (if P.abscissa (D.edge x) < P.abscissa x then 2 else 0) ++
    (P.halfDirections (D.edge x)).reverse.map (· + 2)

/-- A walk of sides with the listed steps from `v` to `w`, which passes no crossing between its
ends and never turns back. -/
inductive IsRoute : ℤ × ℤ → List (Fin 4) → ℤ × ℤ → Prop
  | single {v : ℤ × ℤ} {d : Fin 4} (h : P.IsSide v d) : IsRoute v [d] (v + axisVector d)
  | cons {v w : ℤ × ℤ} {d e : Fin 4} {l : List (Fin 4)} (h : P.IsSide v d)
      (hc : ∀ c, v + axisVector d ≠ P.crossingPoint c) (he : e ≠ d + 2)
      (hl : IsRoute (v + axisVector d) (e :: l) w) : IsRoute v (d :: e :: l) w

variable {P}

namespace IsRoute

/-- A straight run. -/
theorem replicate (d : Fin 4) : ∀ (v : ℤ × ℤ) {n : ℕ}, 0 < n →
    (∀ i : ℕ, i < n → P.IsSide (v + (i : ℤ) • axisVector d) d) →
    (∀ i : ℕ, 0 < i → i < n → ∀ c, v + (i : ℤ) • axisVector d ≠ P.crossingPoint c) →
    P.IsRoute v (List.replicate n d) (v + (n : ℤ) • axisVector d)
  | v, 1, _, h, _ => by simpa using IsRoute.single (by simpa using h 0 one_pos)
  | v, n + 2, _, h, hc => by
    have hs : ∀ i : ℕ, v + axisVector d + (i : ℤ) • axisVector d =
        v + ((i + 1 : ℕ) : ℤ) • axisVector d := fun i => by
      push_cast; rw [add_smul, one_smul]; abel
    have ih := replicate d (v + axisVector d) (n := n + 1) (Nat.succ_pos _)
      (fun i hi => hs i ▸ h (i + 1) (by omega))
      (fun i hi hi' => hs i ▸ hc (i + 1) (by omega) (by omega))
    rw [hs] at ih
    rw [List.replicate_succ] at ih ⊢
    rw [List.replicate_succ]
    refine .cons (by simpa using h 0 (by omega)) (by simpa using hc 1 one_pos (by omega)) ?_ ih
    intro e
    simp at e

/-- Two routes meeting off the crossings without a turn back make one. -/
theorem append {v m w : ℤ × ℤ} {l : List (Fin 4)} {e : Fin 4} {l' : List (Fin 4)}
    (h : P.IsRoute v l m) (hm : ∀ c, m ≠ P.crossingPoint c)
    (he : ∀ d ∈ l.getLast?, e ≠ d + 2) (h' : P.IsRoute m (e :: l') w) :
    P.IsRoute v (l ++ e :: l') w := by
  induction h with
  | single hs => exact .cons hs hm (he _ rfl) h'
  | cons hs hc hne hl ih => exact .cons hs hc hne (ih hm (by simpa using he) h')

/-- A route is not empty. -/
theorem ne_nil {v w : ℤ × ℤ} {l : List (Fin 4)} (h : P.IsRoute v l w) : l ≠ [] := by
  cases h <;> simp

/-- A route may be run backwards. -/
theorem reverse {v w : ℤ × ℤ} {l : List (Fin 4)} (h : P.IsRoute v l w) :
    P.IsRoute w (l.reverse.map (· + 2)) v := by
  induction h with
  | @single v d hs =>
    have := IsRoute.single ((isSide_add v d).2 hs)
    rwa [axisVector_add_two, ← sub_eq_add_neg, add_sub_cancel_right] at this
  | @cons v w d e l hs hc hne hl ih =>
    have hr := IsRoute.single ((isSide_add v d).2 hs)
    rw [axisVector_add_two, ← sub_eq_add_neg, add_sub_cancel_right] at hr
    have h2 := ih.append hc (e := d + 2) (l' := []) (by
      intro a ha
      rw [List.getLast?_map, List.getLast?_reverse] at ha
      obtain rfl : e + 2 = a := Option.some.inj ha
      intro he
      exact hne (by omega)) hr
    simpa using h2

end IsRoute

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- A point of a column is a crossing point only in the column of the third slot. -/
private theorem column_ne {x : Fin D.numCrossings × Fin 4} {v : ℤ × ℤ}
    (hv : v.1 = P.abscissa x) (h : x.2 = P.first x.1 + 3 → v.2 ≠ 4 * P.birth x.1)
    (c : Fin D.numCrossings) : v ≠ P.crossingPoint c := fun e => by
  have hx : x = (c, P.first c + 3) :=
    hP.abscissa_inj (congrArg Int.cast (hv.symm.trans (congrArg Prod.fst e)))
  subst hx
  exact h rfl (congrArg Prod.snd e)

/-- A piece across at a bottom holds one crossing point at most. -/
private theorem bottom_ne {x : Fin D.numCrossings × Fin 4} {v : ℤ × ℤ} (hv : v.2 = P.bottom x)
    (h1 : min (P.abscissa x) (P.abscissa (D.opposite x)) ≤ v.1)
    (h2 : v.1 ≤ max (P.abscissa x) (P.abscissa (D.opposite x)))
    (h : v ≠ P.crossingPoint x.1) (c : Fin D.numCrossings) : v ≠ P.crossingPoint c := fun e => by
  have ht := hP.bottom_lt_top (c, P.first c + 3)
  have hb := (P.bottom_slots c).2.2.1
  have e2 : v.2 = 4 * P.birth c := congrArg Prod.snd e
  have hcol : P.OnColumn (c, P.first c + 3) (toPlane v) :=
    ⟨congrArg Int.cast (congrArg Prod.fst e), Int.cast_le.2 (by omega), Int.cast_le.2 (by omega)⟩
  rcases hP.column_bottom hcol (onBottom_toPlane.2 ⟨hv, h1, h2⟩) with ⟨-, g⟩ | ⟨-, -, g⟩
  · have : v.2 = P.bottom (c, P.first c + 3) := Int.cast_injective g
    omega
  · simp only [toPlane, Prod.mk.injEq, Int.cast_inj] at g
    exact h (Prod.ext g.1 g.2)

/-- A piece across at a cap holds no crossing point. -/
private theorem top_ne {x : Fin D.numCrossings × Fin 4} {v : ℤ × ℤ} (hv : v.2 = P.top x)
    (h1 : min (P.abscissa x) (P.abscissa (D.edge x)) ≤ v.1)
    (h2 : v.1 ≤ max (P.abscissa x) (P.abscissa (D.edge x))) (c : Fin D.numCrossings) :
    v ≠ P.crossingPoint c := fun e => by
  have ht := hP.bottom_lt_top (c, P.first c + 3)
  have hb := (P.bottom_slots c).2.2.1
  have e2 : v.2 = 4 * P.birth c := congrArg Prod.snd e
  have hcol : P.OnColumn (c, P.first c + 3) (toPlane v) :=
    ⟨congrArg Int.cast (congrArg Prod.fst e), Int.cast_le.2 (by omega), Int.cast_le.2 (by omega)⟩
  have g : v.2 = P.top (c, P.first c + 3) :=
    Int.cast_injective (hP.column_top hcol (onTop_toPlane.2 ⟨hv, h1, h2⟩)).2
  omega

/-- The run up a column to the cap. -/
private theorem isRoute_up (x : Fin D.numCrossings × Fin 4) :
    P.IsRoute (P.abscissa x, P.stubRow x) (List.replicate (P.top x - P.stubRow x).toNat 1)
      (P.abscissa x, P.top x) := by
  have h1 := hP.bottom_lt_top x
  have h2 : P.bottom x ≤ P.stubRow x ∧ P.stubRow x ≤ P.bottom x + 2 := by
    rcases P.slot_cases x with e | e | e | e <;> obtain ⟨b1, b2, b3, b4⟩ := P.bottom_slots x.1 <;>
      rw [e] <;> simp only [stubRow, b1, b2, b3, b4] <;> split_ifs <;> omega
  have key := IsRoute.replicate (P := P) 1 (P.abscissa x, P.stubRow x)
    (n := (P.top x - P.stubRow x).toNat) (by omega)
    (fun i hi => ⟨x, by simp [axisVector], by simp [axisVector]; omega, by
      simp [axisVector]; omega⟩)
    fun i hi hi' => column_ne hP (x := x) (by simp [axisVector]) fun e => by
      simp [axisVector, stubRow, e]; omega
  convert key using 1
  simp [axisVector]; omega

/-- The way from a crossing to the cap of the edge at one of its slots. -/
theorem isRoute_halfDirections (x : Fin D.numCrossings × Fin 4) :
    P.IsRoute (P.crossingPoint x.1) (P.halfDirections x) (P.abscissa x, P.top x) := by
  obtain ⟨c, s⟩ := x
  obtain ⟨o1, o2, o3⟩ := hP.column_order c
  obtain ⟨p1, p2, p3, p4⟩ := P.opposite_slots c
  obtain ⟨b1, b2, b3, b4⟩ := P.bottom_slots c
  have hup := isRoute_up hP (c, s)
  have ht := hP.bottom_lt_top (c, s)
  rcases P.slot_cases (c, s) with e | e | e | e <;>
    simp only [Prod.mk.injEq, true_and] at e <;> subst e <;>
    simp only [halfDirections, stubRow, left_eq_add, add_right_inj, add_eq_left,
      Fin.reduceEq, ↓reduceIte, sub_self, Int.toNat_zero, List.replicate_zero, List.nil_append]
      at hup ht ⊢
  · have hn : 0 < (P.abscissa (c, P.first c) - (P.crossingPoint c).1).natAbs := by
      simp only [crossingPoint, abscissa]; omega
    have hr := IsRoute.replicate (P := P) 2 (P.crossingPoint c) hn
      (fun i hi => by
        refine .inl ⟨(c, P.first c), ?_, ?_, ?_⟩ <;>
          simp only [crossingPoint, abscissa, p1, b1] at hi ⊢ <;> simp [axisVector] <;> omega)
      fun i hi hi' => bottom_ne hP (x := (c, P.first c))
        (by simp [crossingPoint, axisVector, b1])
        (by simp only [crossingPoint, abscissa, p1] at hi' ⊢; simp [axisVector]; omega)
        (by simp only [crossingPoint, abscissa, p1] at hi' ⊢; simp [axisVector]; omega)
        (by simp [crossingPoint, axisVector]; omega)
    have hend : P.crossingPoint c +
        ((P.abscissa (c, P.first c) - (P.crossingPoint c).1).natAbs : ℤ) • axisVector 2 =
        (P.abscissa (c, P.first c), 4 * (P.birth c : ℤ)) := by
      simp [crossingPoint, axisVector, abscissa, abs_eq_max_neg]; omega
    rw [hend] at hr
    obtain ⟨k, hk⟩ : ∃ k, (P.top (c, P.first c) - 4 * (P.birth c : ℤ)).toNat = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (by rw [b1] at ht; omega)).symm⟩
    rw [hk, List.replicate_succ] at hup ⊢
    exact hr.append (fun c' => column_ne hP (x := (c, P.first c)) rfl (by simp) c')
      (by simp [List.getLast?_replicate]) hup
  · simp only [crossingPoint, sub_self, Int.natAbs_zero, List.replicate_zero, List.nil_append]
    exact hup
  · have hn : 0 < (P.abscissa (c, P.first c + 2) - (P.crossingPoint c).1).natAbs := by
      simp only [crossingPoint, abscissa]; omega
    have hr := IsRoute.replicate (P := P) 0 (P.crossingPoint c) hn
      (fun i hi => by
        refine .inl ⟨(c, P.first c), ?_, ?_, ?_⟩ <;>
          simp only [crossingPoint, abscissa, p1, b1] at hi ⊢ <;> simp [axisVector] <;> omega)
      fun i hi hi' => bottom_ne hP (x := (c, P.first c))
        (by simp [crossingPoint, axisVector, b1])
        (by simp only [crossingPoint, abscissa, p1] at hi' ⊢; simp [axisVector]; omega)
        (by simp only [crossingPoint, abscissa, p1] at hi' ⊢; simp [axisVector]; omega)
        (by simp [crossingPoint, axisVector]; omega)
    have hend : P.crossingPoint c +
        ((P.abscissa (c, P.first c + 2) - (P.crossingPoint c).1).natAbs : ℤ) • axisVector 0 =
        (P.abscissa (c, P.first c + 2), 4 * (P.birth c : ℤ)) := by
      simp [crossingPoint, axisVector, abscissa, abs_eq_max_neg]; omega
    rw [hend] at hr
    obtain ⟨k, hk⟩ : ∃ k, (P.top (c, P.first c + 2) - 4 * (P.birth c : ℤ)).toNat = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (by rw [b2] at ht; omega)).symm⟩
    rw [hk, List.replicate_succ] at hup ⊢
    exact hr.append (fun c' => column_ne hP (x := (c, P.first c + 2)) rfl (by simp) c')
      (by simp [List.getLast?_replicate]) hup
  · have hd : (4 * (P.birth c : ℤ) - (4 * (P.birth c : ℤ) - 2)).toNat = 2 := by omega
    rw [hd]
    have h1 := IsRoute.replicate (P := P) 3 (P.crossingPoint c) two_pos
      (fun i hi => by
        refine ⟨(c, P.first c + 3), ?_, ?_, ?_⟩ <;>
          simp [crossingPoint, axisVector, b3, top] <;>
          have := hP.birth_lt_cap (c, P.first c + 3) <;> simp only at this <;> omega)
      fun i hi hi' => column_ne hP (x := (c, P.first c + 3))
        (by simp [crossingPoint, axisVector]) (fun _ => by simp [crossingPoint, axisVector]; omega)
    set m := P.crossingPoint c + ((2 : ℕ) : ℤ) • axisVector 3 with hm
    have hm' : m = ((P.crossingPoint c).1, 4 * (P.birth c : ℤ) - 2) := by
      simp [hm, crossingPoint, axisVector]; omega
    have hn : 0 < (P.abscissa (c, P.first c + 1) - (P.crossingPoint c).1).natAbs := by
      simp only [crossingPoint, abscissa]; omega
    have h2 := IsRoute.replicate (P := P) 0 m hn
      (fun i hi => by
        refine .inl ⟨(c, P.first c + 3), ?_, ?_, ?_⟩ <;> rw [hm'] <;>
          simp only [crossingPoint, abscissa, p3, b3] at hi ⊢ <;> simp [axisVector] <;> omega)
      fun i hi hi' => bottom_ne hP (x := (c, P.first c + 3))
        (by rw [hm']; simp [axisVector, b3])
        (by rw [hm']; simp only [crossingPoint, abscissa, p3] at hi' ⊢; simp [axisVector])
        (by rw [hm']; simp only [crossingPoint, abscissa, p3] at hi' ⊢; simp [axisVector]; omega)
        (by rw [hm']; simp [crossingPoint, axisVector])
    have hend : m + ((P.abscissa (c, P.first c + 1) - (P.crossingPoint c).1).natAbs : ℤ) •
        axisVector 0 = (P.abscissa (c, P.first c + 1), 4 * (P.birth c : ℤ) - 2) := by
      rw [hm']; simp [crossingPoint, axisVector, abscissa, abs_eq_max_neg]; omega
    rw [hend] at h2
    obtain ⟨k, hk⟩ : ∃ k,
        (P.top (c, P.first c + 1) - (4 * (P.birth c : ℤ) - 2)).toNat = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (by rw [b4] at ht; omega)).symm⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hk, List.replicate_succ] at hup ⊢
    rw [List.append_assoc]
    have h3 := h2.append (fun c' => column_ne hP (x := (c, P.first c + 1)) rfl (by simp) c')
      (by simp [List.getLast?_replicate]) hup
    rw [hj, List.replicate_succ, List.cons_append] at h3 ⊢
    exact h1.append (fun c' => column_ne hP (x := (c, P.first c + 3))
      (by rw [hm']; rfl) (fun _ => by rw [hm']; simp) c') (by simp) h3

/-- **The route of an edge.** -/
theorem isRoute_routeDirections (x : Fin D.numCrossings × Fin 4) :
    P.IsRoute (P.crossingPoint x.1) (P.routeDirections x) (P.crossingPoint (D.edge x).1) := by
  have ha : P.abscissa (D.edge x) ≠ P.abscissa x := fun h =>
    D.edge_ne x (hP.abscissa_inj (congrArg Int.cast h))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show (P.abscissa (D.edge x) - P.abscissa x).natAbs ≠ 0 by omega)
  set d : Fin 4 := if P.abscissa (D.edge x) < P.abscissa x then 2 else 0 with hd
  have hflat : ∀ i : ℕ, i < n + 1 →
      P.IsSide ((P.abscissa x, P.top x) + (i : ℤ) • axisVector d) d := fun i hi => by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [hd, if_pos h]
      refine .inr ⟨D.edge x, ?_, ?_, ?_⟩ <;>
        simp [axisVector, hP.top_edge, D.edge_edge] <;> omega
    · rw [hd, if_neg h.not_gt]
      refine .inr ⟨x, ?_, ?_, ?_⟩ <;> simp [axisVector] <;> omega
  have hr := IsRoute.replicate (P := P) d (P.abscissa x, P.top x) (n := n + 1) n.succ_pos hflat
    fun i hi hi' => by
      rcases lt_or_gt_of_ne ha with h | h
      · rw [hd, if_pos h]
        exact top_ne hP (x := x) (by simp [axisVector]) (by simp [axisVector]; omega)
          (by simp [axisVector])
      · rw [hd, if_neg h.not_gt]
        exact top_ne hP (x := x) (by simp [axisVector]) (by simp [axisVector])
          (by simp [axisVector]; omega)
  have hend : (P.abscissa x, P.top x) + ((n + 1 : ℕ) : ℤ) • axisVector d =
      (P.abscissa (D.edge x), P.top (D.edge x)) := by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [hd, if_pos h]; simp [axisVector, hP.top_edge]; omega
    · rw [hd, if_neg h.not_gt]; simp [axisVector, hP.top_edge]; omega
  rw [hend] at hr
  have hback := (isRoute_halfDirections hP (D.edge x)).reverse
  have hlast : ∀ y, (P.halfDirections y).getLast? = some 1 := fun y => by
    have := hP.bottom_lt_top y
    have h2 : P.stubRow y ≤ P.bottom y + 2 := by
      rcases P.bottom_eq y with e | e <;> simp only [stubRow] <;> split_ifs <;> omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show (P.top y - P.stubRow y).toNat ≠ 0 by omega)
    simp [halfDirections, hk, List.getLast?_append, List.getLast?_replicate]
  have hne : ∀ y, ∀ c, (P.abscissa y, P.top y) ≠ P.crossingPoint c := fun y c =>
    column_ne hP (x := y) rfl (fun _ => by
      have := hP.birth_lt_cap y
      simp [top]; omega) c
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hback.ne_nil
  have ha3 : a = 3 := by
    have := congrArg List.head? hal
    rw [List.head?_map, List.head?_reverse, hlast] at this
    exact (Option.some.inj this).symm
  rw [hal] at hback
  rw [routeDirections, ← hd, hal, hn, List.append_assoc]
  have h2 := hr.append (hne _) (by
    intro b hb
    simp [List.getLast?_replicate] at hb
    subst hb
    rw [ha3, hd]; split_ifs <;> decide) hback
  rw [List.replicate_succ, List.cons_append] at h2 ⊢
  refine (isRoute_halfDirections hP x).append (hne _) ?_ h2
  intro b hb
  rw [hlast] at hb
  obtain rfl : 1 = b := Option.some.inj hb
  rw [hd]; split_ifs <;> decide

end IsValid

end Canon.UnorientedDiagram.Layout
