import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Traversal
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The plane curve of a layout

Four straight pieces for each passage: down the column of a slot, across at the bottom, up the
column of the opposite slot and across at the cap. In a valid layout of a knot code this closed
curve meets itself only at the crossings, where a piece across at a bottom meets a piece in a
column, at right angles.

## Main definitions

* `Canon.UnorientedDiagram.Layout.piecePoint`: the curve.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.piecePoint_eq`: where the curve meets itself.
-/

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The point of the plane at a pair of integers. -/
def toPlane (v : ℤ × ℤ) : ℝ × ℝ := ((v.1 : ℝ), (v.2 : ℝ))

/-- The point `a` of the way along piece `K` of the plane curve from the slot `x₀`. -/
noncomputable def piecePoint (x₀ : Fin D.numCrossings × Fin 4) (K : ℕ) (a : ℝ) : ℝ × ℝ :=
  ((1 - a) * (P.passageCorner (visit x₀ (K / 4)) (K % 4)).1 +
      a * (P.passageCorner (visit x₀ (K / 4)) (K % 4 + 1)).1,
    (1 - a) * (P.passageCorner (visit x₀ (K / 4)) (K % 4)).2 +
      a * (P.passageCorner (visit x₀ (K / 4)) (K % 4 + 1)).2)

/-- A point on the column of the slot `z`, between its bottom and its cap. -/
def OnColumn (z : Fin D.numCrossings × Fin 4) (p : ℝ × ℝ) : Prop :=
  p.1 = P.abscissa z ∧ (P.bottom z : ℝ) ≤ p.2 ∧ p.2 ≤ P.top z

/-- A point on the piece across at the bottom of the passage at `x`. -/
def OnBottom (x : Fin D.numCrossings × Fin 4) (p : ℝ × ℝ) : Prop :=
  p.2 = P.bottom x ∧
    min (P.abscissa x : ℝ) (P.abscissa (D.opposite x)) ≤ p.1 ∧
    p.1 ≤ max (P.abscissa x : ℝ) (P.abscissa (D.opposite x))

/-- A point on the piece across at the cap of the edge at `y`. -/
def OnTop (y : Fin D.numCrossings × Fin 4) (p : ℝ × ℝ) : Prop :=
  p.2 = P.top y ∧
    min (P.abscissa y : ℝ) (P.abscissa (D.edge y)) ≤ p.1 ∧
    p.1 ≤ max (P.abscissa y : ℝ) (P.abscissa (D.edge y))

variable {P}

/-- The four slots of a crossing from the first. -/
theorem slot_cases (x : Fin D.numCrossings × Fin 4) :
    x = (x.1, P.first x.1) ∨ x = (x.1, P.first x.1 + 3) ∨ x = (x.1, P.first x.1 + 2) ∨
      x = (x.1, P.first x.1 + 1) := by
  obtain ⟨c, s⟩ := x
  simp only [Prod.mk.injEq, true_and]
  omega

/-- The bottom of the piece through each slot of a crossing. -/
theorem bottom_slots (c : Fin D.numCrossings) :
    P.bottom (c, P.first c) = 4 * P.birth c ∧ P.bottom (c, P.first c + 2) = 4 * P.birth c ∧
      P.bottom (c, P.first c + 3) = 4 * P.birth c - 2 ∧
      P.bottom (c, P.first c + 1) = 4 * P.birth c - 2 := by
  simp [bottom]

/-- The two slots of a passage have one bottom. -/
theorem bottom_opposite (x : Fin D.numCrossings × Fin 4) :
    P.bottom (D.opposite x) = P.bottom x := by
  obtain ⟨c, s⟩ := x
  simp only [bottom, opposite]
  split_ifs <;> first | rfl | omega

/-- The bottom is at the row of the birth or two below. -/
theorem bottom_eq (x : Fin D.numCrossings × Fin 4) :
    P.bottom x = 4 * P.birth x.1 ∨ P.bottom x = 4 * P.birth x.1 - 2 := by
  rw [bottom]; split_ifs <;> simp

/-- Passing straight through the slots of a crossing. -/
theorem opposite_slots (c : Fin D.numCrossings) :
    D.opposite (c, P.first c) = (c, P.first c + 2) ∧
      D.opposite (c, P.first c + 2) = (c, P.first c) ∧
      D.opposite (c, P.first c + 3) = (c, P.first c + 1) ∧
      D.opposite (c, P.first c + 1) = (c, P.first c + 3) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [opposite, Prod.mk.injEq, true_and] <;> omega

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- Columns are told apart by their places. -/
theorem abscissa_inj {x y : Fin D.numCrossings × Fin 4}
    (h : (P.abscissa x : ℝ) = P.abscissa y) : x = y :=
  hP.column_injective (by
    have : P.abscissa x = P.abscissa y := Int.cast_injective h
    simp only [abscissa] at this
    omega)

/-- The two ends of an edge have one height. -/
theorem top_edge (x : Fin D.numCrossings × Fin 4) : P.top (D.edge x) = P.top x := by
  simp [top, hP.cap_edge]

/-- A column is longer than two units. -/
theorem bottom_lt_top (x : Fin D.numCrossings × Fin 4) : P.bottom x + 4 ≤ P.top x := by
  have := hP.birth_lt_cap x
  rcases P.bottom_eq x with h | h <;> simp only [top] <;> omega

/-- A column meets a piece at a cap only at an end of both. -/
theorem column_top {z y : Fin D.numCrossings × Fin 4} {p : ℝ × ℝ} (hz : P.OnColumn z p)
    (hy : P.OnTop y p) : (z = y ∨ z = D.edge y) ∧ p.2 = P.top z := by
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨g1, g2, g3⟩ := hy
  by_cases hzy : z = y
  · exact ⟨.inl hzy, hzy ▸ g1⟩
  by_cases hze : z = D.edge y
  · exact ⟨.inr hze, by rw [hze, hP.top_edge]; exact g1⟩
  exfalso
  rw [h1] at g2 g3
  rw [g1] at h2 h3
  rcases P.bottom_eq z with hb | hb <;>
  · have n1 : P.column z ≠ P.column y := fun e => hzy (hP.column_injective e)
    have n2 : P.column z ≠ P.column (D.edge y) := fun e => hze (hP.column_injective e)
    have m1 : min (P.abscissa y) (P.abscissa (D.edge y)) ≤ P.abscissa z := by exact_mod_cast g2
    have m2 : P.abscissa z ≤ max (P.abscissa y) (P.abscissa (D.edge y)) := by exact_mod_cast g3
    have m3 : P.bottom z ≤ P.top y := by exact_mod_cast h2
    have m4 : P.top y ≤ P.top z := by exact_mod_cast h3
    simp only [abscissa, top, hb] at m1 m2 m3 m4
    refine hP.cap_clear y z ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- A column meets a piece at a bottom at an end of both, or at the crossing. -/
theorem column_bottom {z x : Fin D.numCrossings × Fin 4} {p : ℝ × ℝ} (hz : P.OnColumn z p)
    (hx : P.OnBottom x p) :
    ((z = x ∨ z = D.opposite x) ∧ p.2 = P.bottom z) ∨
      (z = (x.1, P.first x.1 + 3) ∧ (x.2 = P.first x.1 ∨ x.2 = P.first x.1 + 2) ∧
        p = toPlane (P.crossingPoint x.1)) := by
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨g1, g2, g3⟩ := hx
  by_cases hzx : z = x
  · exact .inl ⟨.inl hzx, hzx ▸ g1⟩
  by_cases hzo : z = D.opposite x
  · exact .inl ⟨.inr hzo, by rw [hzo, P.bottom_opposite]; exact g1⟩
  rw [h1] at g2 g3
  rw [g1] at h2 h3
  have m1 : min (P.abscissa x) (P.abscissa (D.opposite x)) ≤ P.abscissa z := by exact_mod_cast g2
  have m2 : P.abscissa z ≤ max (P.abscissa x) (P.abscissa (D.opposite x)) := by exact_mod_cast g3
  have m3 : P.bottom z ≤ P.bottom x := by exact_mod_cast h2
  have m4 : P.bottom x ≤ P.top z := by exact_mod_cast h3
  have n1 : P.column z ≠ P.column x := fun e => hzx (hP.column_injective e)
  have n2 : P.column z ≠ P.column (D.opposite x) := fun e => hzo (hP.column_injective e)
  have ho := hP.column_order x.1
  obtain ⟨p1, p2, p3, p4⟩ := P.opposite_slots x.1
  obtain ⟨b1, b2, b3, b4⟩ := P.bottom_slots x.1
  by_cases hc : z.1 = x.1
  · -- the four slots of the crossing itself
    refine .inr ?_
    rcases P.slot_cases x with e | e | e | e <;>
      rcases P.slot_cases z with f | f | f | f <;>
      rw [hc] at f <;> rw [e] at m1 m2 m3 n1 n2 g1 <;> rw [f] at m1 m2 m3 n1 n2 h1 <;>
      simp only [abscissa, p1, p2, p3, p4, b1, b2, b3, b4] at m1 m2 m3 n1 n2 <;>
      first
      | omega
      | (refine ⟨f, by rw [e]; simp, ?_⟩
         simp only [b1, b2] at g1
         refine Prod.ext ?_ ?_
         · exact h1
         · rw [g1]; simp [toPlane, crossingPoint])
  · exfalso
    have hb := P.bottom_eq z
    have hbx := P.bottom_eq x
    simp only [top] at m4
    simp only [abscissa] at m1 m2
    refine hP.birth_clear x.1 z hc ?_ ⟨by omega, by omega⟩
    rcases P.slot_cases x with e | e | e | e <;> rw [e] at m1 m2 n1 n2 <;>
      simp only [p1, p2, p3, p4] at m1 m2 n1 n2 <;>
      exact ⟨by omega, by omega⟩

/-- Two pieces at bottoms that meet are one. -/
theorem bottom_bottom {x y : Fin D.numCrossings × Fin 4} {p : ℝ × ℝ} (hx : P.OnBottom x p)
    (hy : P.OnBottom y p) : y = x ∨ y = D.opposite x := by
  obtain ⟨g1, g2, g3⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hy
  have e : P.bottom x = P.bottom y := by exact_mod_cast g1.symm.trans h1
  have m1 : min (P.abscissa x) (P.abscissa (D.opposite x)) ≤
      max (P.abscissa y) (P.abscissa (D.opposite y)) := by exact_mod_cast g2.trans h3
  have m2 : min (P.abscissa y) (P.abscissa (D.opposite y)) ≤
      max (P.abscissa x) (P.abscissa (D.opposite x)) := by exact_mod_cast h2.trans g3
  simp only [abscissa] at m1 m2
  obtain ⟨p1, p2, p3, p4⟩ := P.opposite_slots x.1
  obtain ⟨q1, q2, q3, q4⟩ := P.opposite_slots y.1
  obtain ⟨b1, b2, b3, b4⟩ := P.bottom_slots x.1
  obtain ⟨c1, c2, c3, c4⟩ := P.bottom_slots y.1
  by_cases hc : y.1 = x.1
  · rcases P.slot_cases x with ex | ex | ex | ex <;>
      rcases P.slot_cases y with ey | ey | ey | ey <;>
      rw [hc] at ey <;> rw [ex, ey] at e <;> simp only [b1, b2, b3, b4] at e <;>
      first
      | omega
      | exact .inl (ey.trans ex.symm)
      | (refine .inr ?_
         rw [ey, ex]
         first | exact p1.symm | exact p2.symm | exact p3.symm | exact p4.symm)
  · exfalso
    -- an end of one lies between the first and last slot of the other
    have hox := hP.column_order x.1
    have hoy := hP.column_order y.1
    have hne : ∀ a b : Fin 4, P.column (x.1, a) ≠ P.column (y.1, b) := fun a b h =>
      hc (congrArg Prod.fst (hP.column_injective h)).symm
    have hB : P.birth x.1 = P.birth y.1 := by
      rcases P.bottom_eq x with h | h <;> rcases P.bottom_eq y with h' | h' <;> omega
    have key : ∀ s : Fin 4,
        ¬P.Between (x.1, P.first x.1) (x.1, P.first x.1 + 1) (y.1, s) := fun s h =>
      hP.birth_clear x.1 (y.1, s) hc h ⟨hB.ge, by
        have : P.birth y.1 < P.cap (y.1, s) := hP.birth_lt_cap (y.1, s)
        omega⟩
    have key' : ∀ s : Fin 4,
        ¬P.Between (y.1, P.first y.1) (y.1, P.first y.1 + 1) (x.1, s) := fun s h =>
      hP.birth_clear y.1 (x.1, s) (Ne.symm hc) h ⟨hB.le, by
        have : P.birth x.1 < P.cap (x.1, s) := hP.birth_lt_cap (x.1, s)
        omega⟩
    have k1 := key y.2
    have k2 := key (D.opposite y).2
    have k3 := key' x.2
    have k4 := key' (D.opposite x).2
    have n1 := hne (P.first x.1) y.2
    have n2 := hne (P.first x.1 + 1) y.2
    have n3 := hne (P.first x.1) (D.opposite y).2
    have n4 := hne (P.first x.1 + 1) (D.opposite y).2
    have n5 := hne x.2 (P.first y.1)
    have n6 := hne x.2 (P.first y.1 + 1)
    have n7 := hne (D.opposite x).2 (P.first y.1)
    have n8 := hne (D.opposite x).2 (P.first y.1 + 1)
    simp only [Between] at k1 k2 k3 k4
    rcases P.slot_cases x with ex | ex | ex | ex <;>
      rcases P.slot_cases y with ey | ey | ey | ey <;>
      rw [ex] at m1 m2 k3 k4 n5 n6 n7 n8 <;> rw [ey] at m1 m2 k1 k2 n1 n2 n3 n4 <;>
      simp only [p1, p2, p3, p4, q1, q2, q3, q4] at m1 m2 k1 k2 k3 k4 n1 n2 n3 n4 n5 n6 n7 n8 <;>
      omega

/-- A piece at a bottom never meets a piece at a cap. -/
theorem not_bottom_top {x y : Fin D.numCrossings × Fin 4} {p : ℝ × ℝ} (hx : P.OnBottom x p)
    (hy : P.OnTop y p) : False := by
  obtain ⟨g1, g2, g3⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hy
  have e : P.bottom x = P.top y := by exact_mod_cast g1.symm.trans h1
  have m1 : min (P.abscissa x) (P.abscissa (D.opposite x)) ≤
      max (P.abscissa y) (P.abscissa (D.edge y)) := by exact_mod_cast g2.trans h3
  have m2 : min (P.abscissa y) (P.abscissa (D.edge y)) ≤
      max (P.abscissa x) (P.abscissa (D.opposite x)) := by exact_mod_cast h2.trans g3
  simp only [abscissa] at m1 m2
  simp only [top] at e
  have hC : P.cap y = P.birth x.1 := by rcases P.bottom_eq x with h | h <;> omega
  have hb₁ := hP.birth_lt_cap y
  have hb₂ : P.birth (D.edge y).1 < P.cap y := hP.cap_edge y ▸ hP.birth_lt_cap (D.edge y)
  have hne : ∀ s : Fin 4, (x.1, s) ≠ y ∧ (x.1, s) ≠ D.edge y := fun s =>
    ⟨fun h => by rw [← h] at hb₁ hC; simp only at hb₁; omega,
      fun h => by rw [← h] at hb₂; simp only at hb₂; omega⟩
  have k1 : ¬P.Between y (D.edge y) (x.1, P.first x.1) := fun h => by
    have : P.birth x.1 < P.cap (x.1, P.first x.1) := hP.birth_lt_cap (x.1, P.first x.1)
    exact hP.cap_clear y _ h ⟨hC.ge, by omega⟩
  have k2 : ∀ z, z = y ∨ z = D.edge y →
      ¬P.Between (x.1, P.first x.1) (x.1, P.first x.1 + 1) z := fun z hz h => by
    refine hP.birth_clear x.1 z ?_ h ?_
    · rintro e'
      rcases hz with rfl | rfl
      · rw [e'] at hb₁; omega
      · rw [e'] at hb₂; omega
    · rcases hz with rfl | rfl
      · exact ⟨by omega, by omega⟩
      · rw [hP.cap_edge]; exact ⟨by omega, by omega⟩
  have k3 := k2 y (.inl rfl)
  have k4 := k2 (D.edge y) (.inr rfl)
  have ho := hP.column_order x.1
  obtain ⟨p1, p2, p3, p4⟩ := P.opposite_slots x.1
  simp only [Between] at k1 k3 k4
  have nf := fun s => (hne s).1
  have ne' := fun s => (hne s).2
  have a1 : P.column (x.1, P.first x.1) ≠ P.column y := fun h => nf _ (hP.column_injective h)
  have a2 : P.column (x.1, P.first x.1 + 1) ≠ P.column y := fun h => nf _ (hP.column_injective h)
  have a3 : P.column (x.1, P.first x.1) ≠ P.column (D.edge y) := fun h =>
    ne' _ (hP.column_injective h)
  have a4 : P.column (x.1, P.first x.1 + 1) ≠ P.column (D.edge y) := fun h =>
    ne' _ (hP.column_injective h)
  rcases P.slot_cases x with ex | ex | ex | ex <;> rw [ex] at m1 m2 <;>
    simp only [p1, p2, p3, p4] at m1 m2 <;> omega

/-- Two pieces at caps that meet are one. -/
theorem top_top {y y' : Fin D.numCrossings × Fin 4} {p : ℝ × ℝ} (hy : P.OnTop y p)
    (hy' : P.OnTop y' p) : y' = y ∨ y' = D.edge y := by
  obtain ⟨g1, g2, g3⟩ := hy
  obtain ⟨h1, h2, h3⟩ := hy'
  have e : P.top y = P.top y' := by exact_mod_cast g1.symm.trans h1
  have m1 : min (P.abscissa y) (P.abscissa (D.edge y)) ≤
      max (P.abscissa y') (P.abscissa (D.edge y')) := by exact_mod_cast g2.trans h3
  have m2 : min (P.abscissa y') (P.abscissa (D.edge y')) ≤
      max (P.abscissa y) (P.abscissa (D.edge y)) := by exact_mod_cast h2.trans g3
  simp only [abscissa] at m1 m2
  simp only [top] at e
  by_contra hne
  simp only [not_or] at hne
  have n1 : D.edge y' ≠ y := fun h => hne.2 (by rw [← h, D.edge_edge])
  have n2 : D.edge y' ≠ D.edge y := fun h => hne.1 (D.edge.injective h)
  have key : ∀ u v, P.cap u = P.cap v → ¬P.Between u (D.edge u) v := fun u v h hb =>
    hP.cap_clear u v hb ⟨h ▸ (hP.birth_lt_cap v).le, h.le⟩
  have k1 := key y y' (by omega)
  have k2 := key y (D.edge y') (by rw [hP.cap_edge]; omega)
  have k3 := key y' y (by omega)
  have a1 : P.column y ≠ P.column y' := fun h => hne.1 (hP.column_injective h).symm
  have a2 : P.column (D.edge y) ≠ P.column y' := fun h => hne.2 (hP.column_injective h).symm
  have a3 : P.column y ≠ P.column (D.edge y') := fun h => n1 (hP.column_injective h).symm
  have a4 : P.column (D.edge y) ≠ P.column (D.edge y') := fun h =>
    n2 (hP.column_injective h).symm
  simp only [Between] at k1 k2 k3
  omega

end IsValid

end Canon.UnorientedDiagram.Layout
