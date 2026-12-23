import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Sides

/-!
# Induction along the drawn sides of a layout

Every drawn side is reached from a crossing by going along drawn sides and turning where two of
them meet. So a property of sides that holds at the crossings and passes along a side and round
such a turn holds of all of them.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.side_induction`.
-/

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} {P : D.Layout}

namespace IsValid

variable (hP : P.IsValid) {Q : ℤ × ℤ → Fin 4 → Prop}
  (hcross : ∀ c q, Q (P.crossingPoint c) q)
  (hadd : ∀ v d, Q (v + axisVector d) (d + 2) ↔ Q v d)
  (hturn : ∀ v d e, (∀ c, v ≠ P.crossingPoint c) → d ≠ e → P.IsSide v d → P.IsSide v e →
    Q v d → Q v e)

include hcross hturn in
/-- The property passes from one drawn side at a point to another. -/
private theorem induction_turn {v : ℤ × ℤ} {d e : Fin 4} (hd : P.IsSide v d)
    (he : P.IsSide v e) (h : Q v d) : Q v e := by
  by_cases hc : ∃ c, v = P.crossingPoint c
  · obtain ⟨c, rfl⟩ := hc
    exact hcross c _
  rcases eq_or_ne d e with rfl | hde
  · exact h
  exact hturn v d e (fun c g => hc ⟨c, g⟩) hde hd he h

include hcross hadd hturn in
/-- The property passes along a straight run of drawn sides. -/
private theorem induction_run {d : Fin 4} :
    ∀ (n : ℕ) (v : ℤ × ℤ), (∀ i ≤ n, P.IsSide (v + (i : ℤ) • axisVector d) d) →
      (Q (v + (n : ℤ) • axisVector d) d ↔ Q v d)
  | 0, v, _ => by simp
  | n + 1, v, h => by
    rw [← induction_run n v fun i hi => h i (hi.trans n.le_succ)]
    have e : v + ((n + 1 : ℕ) : ℤ) • axisVector d =
        v + (n : ℤ) • axisVector d + axisVector d := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    have h1 := h (n + 1) le_rfl
    have h2 := (isSide_add _ d).2 (h n n.le_succ)
    rw [e] at h1 ⊢
    exact ⟨fun g => (hadd _ d).1 (induction_turn hcross hturn h1 h2 g),
      fun g => induction_turn hcross hturn h2 h1 ((hadd _ d).2 g)⟩

include hP hcross hadd hturn in
/-- The sides of a piece across through a crossing. -/
private theorem induction_flat (c : Fin D.numCrossings) {i : ℤ}
    (h1 : P.abscissa (c, P.first c) ≤ i) (h2 : i < P.abscissa (c, P.first c + 2)) :
    Q (i, 4 * (P.birth c : ℤ)) 0 := by
  obtain ⟨o1, o2, o3⟩ := hP.column_order c
  have hside : ∀ j : ℤ, P.abscissa (c, P.first c) ≤ j → j < P.abscissa (c, P.first c + 2) →
      P.IsSide (j, 4 * (P.birth c : ℤ)) 0 := fun j a b =>
    .inl ⟨(c, P.first c), (P.bottom_slots c).1.symm, a, by rwa [(P.opposite_slots c).1]⟩
  have hp : Q (P.crossingPoint c) 0 := hcross c _
  simp only [crossingPoint, abscissa] at hp h1 h2
  rcases le_total i (4 * (P.column (c, P.first c + 3) : ℤ)) with h | h
  · obtain ⟨n, hn⟩ := Int.le.dest h
    have := induction_run hcross hadd hturn (d := 0) n (i, 4 * (P.birth c : ℤ)) fun k hk => by
      simpa [axisVector] using hside (i + k) (by simp only [abscissa]; omega)
        (by simp only [abscissa]; omega)
    exact this.1 (by simpa [axisVector, hn] using hp)
  · obtain ⟨n, hn⟩ := Int.le.dest h
    have := induction_run hcross hadd hturn (d := 0) n (P.crossingPoint c) fun k hk => by
      simpa [axisVector, crossingPoint, abscissa] using
        hside (4 * (P.column (c, P.first c + 3) : ℤ) + k) (by simp only [abscissa]; omega)
          (by simp only [abscissa]; omega)
    simpa [axisVector, crossingPoint, abscissa, hn] using
      this.2 (by simpa [crossingPoint, abscissa] using hp)

include hP hcross hadd hturn in
/-- The sides of a piece that dips below a crossing. -/
private theorem induction_dip (c : Fin D.numCrossings) {i : ℤ}
    (h1 : P.abscissa (c, P.first c + 3) ≤ i) (h2 : i < P.abscissa (c, P.first c + 1)) :
    Q (i, 4 * (P.birth c : ℤ) - 2) 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := P.bottom_slots c
  have ht := hP.bottom_lt_top (c, P.first c + 3)
  set m : ℤ × ℤ := (P.abscissa (c, P.first c + 3), 4 * (P.birth c : ℤ) - 2) with hm
  have hup : ∀ k : ℕ, k ≤ 1 → P.IsSide (m + (k : ℤ) • axisVector 1) 1 := fun k hk =>
    ⟨(c, P.first c + 3), by simp [hm, axisVector], by simp [hm, axisVector, b3],
      by simp [hm, axisVector]; omega⟩
  have hp : Q m 1 := by
    refine (induction_run hcross hadd hturn 1 m hup).1 ?_
    rw [← hadd]
    convert (show Q (P.crossingPoint c) 3 from hcross c _) using 2
    simp [hm, axisVector, crossingPoint]
    omega
    rfl
  have hside : ∀ j : ℤ, P.abscissa (c, P.first c + 3) ≤ j →
      j < P.abscissa (c, P.first c + 1) → P.IsSide (j, 4 * (P.birth c : ℤ) - 2) 0 := fun j a b =>
    .inl ⟨(c, P.first c + 3), b3.symm, a, by rwa [(P.opposite_slots c).2.2.1]⟩
  have h0 : Q m 0 :=
    induction_turn hcross hturn (by simpa using hup 0 zero_le_one)
      (hside _ le_rfl (h1.trans_lt h2)) hp
  obtain ⟨n, hn⟩ := Int.le.dest h1
  have := induction_run hcross hadd hturn (d := 0) n m fun k hk => by
    simpa [axisVector, hm] using hside (P.abscissa (c, P.first c + 3) + k) (by omega) (by omega)
  simpa [axisVector, hm, hn] using this.2 h0

include hP hcross hadd hturn in
/-- The sides of a column. -/
private theorem induction_column (x : Fin D.numCrossings × Fin 4) {j : ℤ}
    (h1 : P.bottom x ≤ j) (h2 : j < P.top x) : Q (P.abscissa x, j) 1 := by
  obtain ⟨c, s⟩ := x
  obtain ⟨o1, o2, o3⟩ := hP.column_order c
  obtain ⟨b1, b2, b3, b4⟩ := P.bottom_slots c
  have ht := hP.bottom_lt_top (c, s)
  have hup : ∀ k : ℤ, P.bottom (c, s) ≤ k → k < P.top (c, s) →
      P.IsSide (P.abscissa (c, s), k) 1 := fun k a b => ⟨(c, s), rfl, a, b⟩
  suffices h : Q (P.abscissa (c, s), P.bottom (c, s)) 1 by
    obtain ⟨n, hn⟩ := Int.le.dest h1
    have := induction_run hcross hadd hturn (d := 1) n (P.abscissa (c, s), P.bottom (c, s))
      fun k hk => by
      simpa [axisVector] using hup (P.bottom (c, s) + k) (by omega) (by omega)
    simpa [axisVector, hn] using this.2 h
  have hbase := hup _ le_rfl (show P.bottom (c, s) < P.top (c, s) by omega)
  rcases P.slot_cases (c, s) with e | e | e | e <;>
    simp only [Prod.mk.injEq, true_and] at e <;> subst e
  · refine induction_turn hcross hturn (d := 0) ?_ hbase ?_
    · rw [b1]
      exact .inl ⟨(c, P.first c), b1.symm, le_rfl, by
        simp only [(P.opposite_slots c).1, abscissa]; omega⟩
    · rw [b1]; exact induction_flat hP hcross hadd hturn c le_rfl (by simp only [abscissa]; omega)
  · refine induction_turn hcross hturn (d := 0) ?_ hbase ?_
    · rw [b3]
      exact .inl ⟨(c, P.first c + 3), b3.symm, le_rfl, by
        simp only [(P.opposite_slots c).2.2.1, abscissa]; omega⟩
    · rw [b3]; exact induction_dip hP hcross hadd hturn c le_rfl (by simp only [abscissa]; omega)
  · have e1 : (P.abscissa (c, P.first c + 2) - 1, 4 * (P.birth c : ℤ)) + axisVector 0 =
        (P.abscissa (c, P.first c + 2), P.bottom (c, P.first c + 2)) := by
      simp [axisVector, b2]
    refine induction_turn hcross hturn (d := 2) ?_ hbase ?_
    · rw [← e1]
      exact (isSide_add _ 0).2 (.inl ⟨(c, P.first c), b1.symm,
        by simp only [abscissa]; omega, by simp only [(P.opposite_slots c).1, abscissa]; omega⟩)
    · rw [← e1]
      exact (hadd _ 0).2 (induction_flat hP hcross hadd hturn c (by simp only [abscissa]; omega)
        (by simp only [abscissa]; omega))
  · have e1 : (P.abscissa (c, P.first c + 1) - 1, 4 * (P.birth c : ℤ) - 2) + axisVector 0 =
        (P.abscissa (c, P.first c + 1), P.bottom (c, P.first c + 1)) := by
      simp [axisVector, b4]
    refine induction_turn hcross hturn (d := 2) ?_ hbase ?_
    · rw [← e1]
      exact (isSide_add _ 0).2 (.inl ⟨(c, P.first c + 3), b3.symm,
        by simp only [abscissa]; omega,
        by simp only [(P.opposite_slots c).2.2.1, abscissa]; omega⟩)
    · rw [← e1]
      exact (hadd _ 0).2 (induction_dip hP hcross hadd hturn c (by simp only [abscissa]; omega)
        (by simp only [abscissa]; omega))

include hP hcross hadd hturn in
/-- The sides across. -/
private theorem induction_flatSide {v : ℤ × ℤ} (h : P.IsFlatSide v) : Q v 0 := by
  obtain ⟨⟨c, s⟩, e, h1, h2⟩ | ⟨x, e, h1, h2⟩ := h
  · obtain ⟨o1, o2, o3⟩ := hP.column_order c
    obtain ⟨p1, p2, p3, p4⟩ := P.opposite_slots c
    obtain ⟨b1, b2, b3, b4⟩ := P.bottom_slots c
    rcases P.slot_cases (c, s) with f | f | f | f <;>
      simp only [Prod.mk.injEq, true_and] at f <;> subst f <;>
      simp only [p1, p2, p3, p4, b1, b2, b3, b4, abscissa] at e h1 h2 <;>
      first
      | omega
      | (rw [show v = (v.1, v.2) from rfl, e]
         first
         | exact induction_flat hP hcross hadd hturn c (by simp only [abscissa]; omega)
             (by simp only [abscissa]; omega)
         | exact induction_dip hP hcross hadd hturn c (by simp only [abscissa]; omega)
             (by simp only [abscissa]; omega))
  · have ht := hP.bottom_lt_top x
    have hside : ∀ j : ℤ, P.abscissa x ≤ j → j < P.abscissa (D.edge x) →
        P.IsSide (j, P.top x) 0 := fun j a b => .inr ⟨x, rfl, a, b⟩
    have hcol := induction_column hP hcross hadd hturn x
      (show P.bottom x ≤ P.top x - 1 by omega) (by omega)
    have e1 : (P.abscissa x, P.top x - 1) + axisVector 1 = (P.abscissa x, P.top x) := by
      simp [axisVector]
    have h0 : Q (P.abscissa x, P.top x) 0 := by
      refine induction_turn hcross hturn (d := 3) ?_ (hside _ le_rfl (h1.trans_lt h2)) ?_ <;>
        rw [← e1]
      · exact (isSide_add _ 1).2 ⟨x, rfl, by simp only; omega, by simp only; omega⟩
      · exact (hadd _ 1).2 hcol
    obtain ⟨n, hn⟩ := Int.le.dest h1
    have := induction_run hcross hadd hturn (d := 0) n (P.abscissa x, P.top x) fun k hk => by
      simpa [axisVector] using hside (P.abscissa x + k) (by omega) (by omega)
    rw [show v = (v.1, v.2) from rfl, e]
    simpa [axisVector, hn] using this.2 h0

include hP hcross hadd hturn in
/-- **A property that holds at the crossings and passes along sides and round turns holds of every
drawn side.** -/
theorem side_induction {v : ℤ × ℤ} {d : Fin 4} (h : P.IsSide v d) : Q v d := by
  have hu : ∀ w : ℤ × ℤ, P.IsUpSide w → Q w 1 := fun w ⟨x, e, a, b⟩ => by
    rw [show w = (w.1, w.2) from rfl, e]
    exact induction_column hP hcross hadd hturn x a b
  fin_cases d
  · exact induction_flatSide hP hcross hadd hturn h
  · exact hu v h
  · have := (hadd (v - axisVector 0) 0).2 (induction_flatSide hP hcross hadd hturn h)
    rwa [sub_add_cancel] at this
  · have := (hadd (v - axisVector 1) 1).2 (hu _ h)
    rwa [sub_add_cancel] at this

end IsValid

end Canon.UnorientedDiagram.Layout
