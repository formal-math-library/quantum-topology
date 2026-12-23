import Canon.Other.Proofs.Knot.Diagram.Orient
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Meets

/-!
# The sides of the lattice that a layout draws

The plane curves of a layout, of any number of components, run along sides of the unit squares
of the lattice. A lattice point is on no such side, on two, or it is a crossing point and all
four sides at it are drawn. The arm of a slot leaves the crossing opposite to the direction in
which the passage through that slot runs.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.sides_cases`: the points by their drawn sides.
* `Canon.UnorientedDiagram.Layout.IsValid.isSide_crossingPoint`: the four arms of a crossing.
-/

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The side east of a lattice point is drawn: it is part of a piece at a bottom or at a cap. -/
def IsFlatSide (v : ℤ × ℤ) : Prop :=
  (∃ x, v.2 = P.bottom x ∧ P.abscissa x ≤ v.1 ∧ v.1 < P.abscissa (D.opposite x)) ∨
    ∃ x, v.2 = P.top x ∧ P.abscissa x ≤ v.1 ∧ v.1 < P.abscissa (D.edge x)

/-- The side north of a lattice point is drawn: it is part of a column. -/
def IsUpSide (v : ℤ × ℤ) : Prop :=
  ∃ x, v.1 = P.abscissa x ∧ P.bottom x ≤ v.2 ∧ v.2 < P.top x

/-- The side at a lattice point in one of the four directions is drawn. -/
def IsSide (v : ℤ × ℤ) : Fin 4 → Prop :=
  ![P.IsFlatSide v, P.IsUpSide v, P.IsFlatSide (v - axisVector 0),
    P.IsUpSide (v - axisVector 1)]

/-- The direction in which the edge at a slot leaves its crossing. -/
def armDirection (x : Fin D.numCrossings × Fin 4) : Fin 4 := x.2 - P.first x.1 + 2

variable {P}

/-- A side is drawn from both of its ends. -/
theorem isSide_add (v : ℤ × ℤ) (d : Fin 4) :
    P.IsSide (v + axisVector d) (d + 2) ↔ P.IsSide v d := by
  fin_cases d <;> simp [IsSide, axisVector, sub_eq_add_neg, add_assoc, Prod.mk_zero_zero]

/-- Going back along a side leads back. -/
theorem axisVector_add_two (d : Fin 4) : axisVector (d + 2) = -axisVector d := by
  fin_cases d <;> rfl

/-- A lattice point on a piece across at a bottom. -/
theorem onBottom_toPlane {x : Fin D.numCrossings × Fin 4} {v : ℤ × ℤ} :
    P.OnBottom x (toPlane v) ↔ v.2 = P.bottom x ∧
      min (P.abscissa x) (P.abscissa (D.opposite x)) ≤ v.1 ∧
      v.1 ≤ max (P.abscissa x) (P.abscissa (D.opposite x)) := by
  simp only [OnBottom, toPlane, ← Int.cast_min, ← Int.cast_max, Int.cast_inj, Int.cast_le]

/-- A lattice point on a piece across at a cap. -/
theorem onTop_toPlane {y : Fin D.numCrossings × Fin 4} {v : ℤ × ℤ} :
    P.OnTop y (toPlane v) ↔ v.2 = P.top y ∧
      min (P.abscissa y) (P.abscissa (D.edge y)) ≤ v.1 ∧
      v.1 ≤ max (P.abscissa y) (P.abscissa (D.edge y)) := by
  simp only [OnTop, toPlane, ← Int.cast_min, ← Int.cast_max, Int.cast_inj, Int.cast_le]

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The crossings lie at different points. -/
theorem crossingPoint_injective : Function.Injective P.crossingPoint := fun c c' e => by
  have h := hP.abscissa_inj (x := (c, P.first c + 3)) (y := (c', P.first c' + 3))
    (by exact_mod_cast congrArg Prod.fst e)
  exact congrArg Prod.fst h

/-- The four arms of a crossing are drawn. -/
theorem isSide_crossingPoint (c : Fin D.numCrossings) (d : Fin 4) :
    P.IsSide (P.crossingPoint c) d := by
  obtain ⟨h1, h2, h3⟩ := hP.column_order c
  obtain ⟨p1, p2, p3, p4⟩ := P.opposite_slots c
  obtain ⟨b1, b2, b3, b4⟩ := P.bottom_slots c
  have ht := hP.bottom_lt_top (c, P.first c + 3)
  fin_cases d <;>
    simp only [IsSide, IsFlatSide, IsUpSide, crossingPoint, axisVector, Fin.isValue,
      Matrix.cons_val, Prod.fst_sub, Prod.snd_sub, sub_zero]
  · refine .inl ⟨(c, P.first c), b1.symm, ?_, ?_⟩ <;> simp only [p1, abscissa] <;> omega
  · exact ⟨(c, P.first c + 3), rfl, by omega, by omega⟩
  · refine .inl ⟨(c, P.first c), b1.symm, ?_, ?_⟩ <;> simp only [p1, abscissa] <;> omega
  · exact ⟨(c, P.first c + 3), rfl, by omega, by omega⟩

/-- On a column strictly between its ends no piece across passes, except at a crossing. -/
private theorem flatSide_off {z : Fin D.numCrossings × Fin 4} {v : ℤ × ℤ}
    (hz : v.1 = P.abscissa z) (hb : P.bottom z < v.2) (ht : v.2 < P.top z)
    (hn : ∀ c, v ≠ P.crossingPoint c) :
    ¬P.IsFlatSide v ∧ ¬P.IsFlatSide (v - axisVector 0) := by
  have hcol : P.OnColumn z (toPlane v) :=
    ⟨congrArg Int.cast hz, Int.cast_le.2 hb.le, Int.cast_le.2 ht.le⟩
  have key : ∀ x a, v.2 = P.bottom x →
      min (P.abscissa x) (P.abscissa (D.opposite x)) ≤ a →
      a ≤ max (P.abscissa x) (P.abscissa (D.opposite x)) → a = v.1 → False := by
    rintro x _ e g1 g2 rfl
    have hx : P.OnBottom x (toPlane v) := onBottom_toPlane.2 ⟨e, g1, g2⟩
    rcases hP.column_bottom hcol hx with ⟨-, h⟩ | ⟨-, -, h⟩
    · exact hb.ne' (Int.cast_injective h)
    · simp only [toPlane, Prod.mk.injEq, Int.cast_inj] at h
      exact hn x.1 (Prod.ext h.1 h.2)
  have key' : ∀ y a, v.2 = P.top y →
      min (P.abscissa y) (P.abscissa (D.edge y)) ≤ a →
      a ≤ max (P.abscissa y) (P.abscissa (D.edge y)) → a = v.1 → False := by
    rintro y _ e g1 g2 rfl
    obtain ⟨-, h⟩ := hP.column_top hcol (onTop_toPlane (y := y).2 ⟨e, g1, g2⟩)
    exact ht.ne (Int.cast_injective h)
  constructor <;>
    rintro (⟨x, e, h1, h2⟩ | ⟨x, e, h1, h2⟩) <;>
    (try simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub,
      sub_zero] at e h1 h2) <;>
    first
    | exact key x v.1 e (by omega) (by omega) rfl
    | exact key' x v.1 e (by omega) (by omega) rfl

/-- A piece across that ends on a column's bottom is the one of that column's slot. -/
private theorem flatSide_bottom {z : Fin D.numCrossings × Fin 4} {v : ℤ × ℤ}
    (hz : v.1 = P.abscissa z) (hb : v.2 = P.bottom z) :
    (P.IsFlatSide v ↔ P.abscissa z < P.abscissa (D.opposite z)) ∧
      (P.IsFlatSide (v - axisVector 0) ↔ P.abscissa (D.opposite z) < P.abscissa z) := by
  have hzb : P.OnBottom z (toPlane v) :=
    ⟨congrArg Int.cast hb, by simp [toPlane, hz], by simp [toPlane, hz]⟩
  have key : ∀ x a, v.2 = P.bottom x →
      min (P.abscissa x) (P.abscissa (D.opposite x)) ≤ a →
      a ≤ max (P.abscissa x) (P.abscissa (D.opposite x)) → a = v.1 →
      x = z ∨ x = D.opposite z := by
    rintro x _ e g1 g2 rfl
    exact hP.bottom_bottom hzb (onBottom_toPlane.2 ⟨e, g1, g2⟩)
  have hno : ∀ x a, v.2 = P.top x →
      min (P.abscissa x) (P.abscissa (D.edge x)) ≤ a →
      a ≤ max (P.abscissa x) (P.abscissa (D.edge x)) → a = v.1 → False := by
    rintro x _ e g1 g2 rfl
    exact hP.not_bottom_top hzb (onTop_toPlane.2 ⟨e, g1, g2⟩)
  constructor <;> constructor
  · rintro (⟨x, e, h1, h2⟩ | ⟨x, e, h1, h2⟩)
    · rcases key x v.1 e (by omega) (by omega) rfl with rfl | rfl
      · omega
      · rw [D.involutive_opposite] at h2; omega
    · exact (hno x v.1 e (by omega) (by omega) rfl).elim
  · exact fun h => .inl ⟨z, hb, hz.ge, hz ▸ h⟩
  · rintro (⟨x, e, h1, h2⟩ | ⟨x, e, h1, h2⟩) <;>
      simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub, sub_zero]
        at e h1 h2
    · rcases key x v.1 e (by omega) (by omega) rfl with rfl | rfl
      · omega
      · rw [D.involutive_opposite] at h2; omega
    · exact (hno x v.1 e (by omega) (by omega) rfl).elim
  · intro h
    refine .inl ⟨D.opposite z, ?_, ?_, ?_⟩ <;>
      simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub, sub_zero,
        P.bottom_opposite, D.involutive_opposite] <;> omega

/-- A piece across that ends on a column's top is the one of that column's edge. -/
private theorem flatSide_top {z : Fin D.numCrossings × Fin 4} {v : ℤ × ℤ}
    (hz : v.1 = P.abscissa z) (ht : v.2 = P.top z) :
    (P.IsFlatSide v ↔ P.abscissa z < P.abscissa (D.edge z)) ∧
      (P.IsFlatSide (v - axisVector 0) ↔ P.abscissa (D.edge z) < P.abscissa z) := by
  have hzt : P.OnTop z (toPlane v) :=
    ⟨congrArg Int.cast ht, by simp [toPlane, hz], by simp [toPlane, hz]⟩
  have key : ∀ x a, v.2 = P.top x →
      min (P.abscissa x) (P.abscissa (D.edge x)) ≤ a →
      a ≤ max (P.abscissa x) (P.abscissa (D.edge x)) → a = v.1 → x = z ∨ x = D.edge z := by
    rintro x _ e g1 g2 rfl
    exact hP.top_top hzt (onTop_toPlane.2 ⟨e, g1, g2⟩)
  have hno : ∀ x a, v.2 = P.bottom x →
      min (P.abscissa x) (P.abscissa (D.opposite x)) ≤ a →
      a ≤ max (P.abscissa x) (P.abscissa (D.opposite x)) → a = v.1 → False := by
    rintro x _ e g1 g2 rfl
    exact hP.not_bottom_top (onBottom_toPlane.2 ⟨e, g1, g2⟩) hzt
  constructor <;> constructor
  · rintro (⟨x, e, h1, h2⟩ | ⟨x, e, h1, h2⟩)
    · exact (hno x v.1 e (by omega) (by omega) rfl).elim
    · rcases key x v.1 e (by omega) (by omega) rfl with rfl | rfl
      · omega
      · rw [D.edge_edge] at h2; omega
  · exact fun h => .inr ⟨z, ht, hz.ge, hz ▸ h⟩
  · rintro (⟨x, e, h1, h2⟩ | ⟨x, e, h1, h2⟩) <;>
      simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub, sub_zero]
        at e h1 h2
    · exact (hno x v.1 e (by omega) (by omega) rfl).elim
    · rcases key x v.1 e (by omega) (by omega) rfl with rfl | rfl
      · omega
      · rw [D.edge_edge] at h2; omega
  · intro h
    refine .inr ⟨D.edge z, ?_, ?_, ?_⟩ <;>
      simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub, sub_zero,
        hP.top_edge, D.edge_edge] <;> omega

/-- The sides up and down at a point of a column are drawn between its ends. -/
private theorem upSide_iff {z : Fin D.numCrossings × Fin 4} {v : ℤ × ℤ}
    (hz : v.1 = P.abscissa z) :
    (P.IsUpSide v ↔ P.bottom z ≤ v.2 ∧ v.2 < P.top z) ∧
      (P.IsUpSide (v - axisVector 1) ↔ P.bottom z < v.2 ∧ v.2 ≤ P.top z) := by
  have key : ∀ x, v.1 = P.abscissa x → x = z := fun x e =>
    hP.abscissa_inj (congrArg Int.cast (e.symm.trans hz))
  constructor <;> constructor
  · rintro ⟨x, e, h1, h2⟩
    obtain rfl := key x e
    exact ⟨h1, h2⟩
  · exact fun h => ⟨z, hz, h⟩
  · rintro ⟨x, e, h1, h2⟩
    simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub, sub_zero]
      at e h1 h2
    obtain rfl := key x e
    omega
  · intro h
    refine ⟨z, ?_, ?_, ?_⟩ <;>
      simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub, sub_zero] <;>
      omega

/-- **A lattice point is on no drawn side, on two, or it is a crossing point.** -/
theorem sides_cases (v : ℤ × ℤ) :
    (∀ d, ¬P.IsSide v d) ∨ (∃ d e, d ≠ e ∧ ∀ k, P.IsSide v k ↔ k = d ∨ k = e) ∨
      ∃ c, v = P.crossingPoint c := by
  by_cases hc : ∃ c, v = P.crossingPoint c
  · exact .inr (.inr hc)
  replace hc : ∀ c, v ≠ P.crossingPoint c := fun c h => hc ⟨c, h⟩
  by_cases hz : ∃ z, v.1 = P.abscissa z ∧ P.bottom z ≤ v.2 ∧ v.2 ≤ P.top z
  · obtain ⟨z, hz, h1, h2⟩ := hz
    obtain ⟨hu, hd⟩ := upSide_iff hP hz
    have hlt := hP.bottom_lt_top z
    have hne : P.abscissa z ≠ P.abscissa (D.opposite z) := fun h =>
      D.opposite_ne z (hP.abscissa_inj (congrArg Int.cast h)).symm
    have hne' : P.abscissa z ≠ P.abscissa (D.edge z) := fun h =>
      D.edge_ne z (hP.abscissa_inj (congrArg Int.cast h)).symm
    refine .inr (.inl ?_)
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · obtain ⟨f, f'⟩ := flatSide_off hP hz h1 h2 hc
        refine ⟨1, 3, by decide, fun k => ?_⟩
        fin_cases k <;> simp [IsSide, f, f', hu, hd] <;> omega
      · obtain ⟨f, f'⟩ := flatSide_top hP hz h2
        rcases hne'.lt_or_gt with h | h
        · refine ⟨0, 3, by decide, fun k => ?_⟩
          fin_cases k <;> simp [IsSide, f, f', hu, hd] <;> omega
        · refine ⟨2, 3, by decide, fun k => ?_⟩
          fin_cases k <;> simp [IsSide, f, f', hu, hd] <;> omega
    · obtain ⟨f, f'⟩ := flatSide_bottom hP hz h1.symm
      rcases hne.lt_or_gt with h | h
      · refine ⟨0, 1, by decide, fun k => ?_⟩
        fin_cases k <;> simp [IsSide, f, f', hu, hd] <;> omega
      · refine ⟨2, 1, by decide, fun k => ?_⟩
        fin_cases k <;> simp [IsSide, f, f', hu, hd] <;> omega
  · replace hz : ∀ z, v.1 = P.abscissa z → P.bottom z ≤ v.2 → v.2 ≤ P.top z → False :=
      fun z a b c => hz ⟨z, a, b, c⟩
    have hu : ¬P.IsUpSide v := fun ⟨z, a, b, c⟩ => hz z a b c.le
    have hd : ¬P.IsUpSide (v - axisVector 1) := by
      rintro ⟨z, a, b, c⟩
      simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub, sub_zero]
        at a b c
      exact hz z a (by omega) (by omega)
    have hiff : P.IsFlatSide v ↔ P.IsFlatSide (v - axisVector 0) := by
      constructor <;> rintro (⟨x, e, h1, h2⟩ | ⟨x, e, h1, h2⟩) <;>
        (try simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub,
          sub_zero] at e h1 h2)
      · rcases h1.lt_or_eq with h | h
        · refine .inl ⟨x, ?_, ?_, ?_⟩ <;>
            simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub,
              sub_zero] <;> omega
        · exact (hz x h.symm e.ge (e ▸ (hP.bottom_lt_top x).trans' (by omega))).elim
      · rcases h1.lt_or_eq with h | h
        · refine .inr ⟨x, ?_, ?_, ?_⟩ <;>
            simp only [axisVector, Fin.isValue, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub,
              sub_zero] <;> omega
        · exact (hz x h.symm (by have := hP.bottom_lt_top x; omega) e.le).elim
      · rcases (show v.1 < P.abscissa (D.opposite x) ∨ v.1 = P.abscissa (D.opposite x) by omega)
          with h | h
        · exact .inl ⟨x, e, by omega, h⟩
        · refine (hz _ h ?_ ?_).elim <;>
            have := hP.bottom_lt_top (D.opposite x) <;> rw [P.bottom_opposite] at * <;> omega
      · rcases (show v.1 < P.abscissa (D.edge x) ∨ v.1 = P.abscissa (D.edge x) by omega)
          with h | h
        · exact .inr ⟨x, e, by omega, h⟩
        · refine (hz _ h ?_ ?_).elim <;>
            have := hP.bottom_lt_top (D.edge x) <;> rw [hP.top_edge] at * <;> omega
    by_cases hf : P.IsFlatSide v
    · refine .inr (.inl ⟨0, 2, by decide, fun k => ?_⟩)
      fin_cases k <;> simp [IsSide, hf, hiff.1 hf, hu, hd]
    · refine .inl fun k => ?_
      fin_cases k <;> simp [IsSide, hf, hiff.not.1 hf, hu, hd]

end IsValid

end Canon.UnorientedDiagram.Layout
