import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Plan
import Mathlib.Tactic.LinearCombination

/-!
# Where the plane curve of a layout meets itself

The straight piece of a passage through its crossing runs along one of the four unit vectors and
reaches the crossing at least two units from either end. The curve meets itself only there.

## Main definitions

* `Canon.UnorientedDiagram.Layout.crossOffset`, `Canon.UnorientedDiagram.Layout.crossRun`,
  `Canon.UnorientedDiagram.Layout.crossFraction`.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.piecePoint_eq`: the meetings of the curve.
-/

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The four unit vectors of the plane, anticlockwise from east. -/
def axisVector (j : Fin 4) : ℤ × ℤ := ![(1, 0), (0, 1), (-1, 0), (0, -1)] j

/-- How far the crossing is from the start of the piece through it. -/
def crossOffset (x : Fin D.numCrossings × Fin 4) : ℤ :=
  ((P.crossingPoint x.1).1 - (P.passageCorner x (P.crossingSide x)).1) * (P.direction x).1 +
    ((P.crossingPoint x.1).2 - (P.passageCorner x (P.crossingSide x)).2) * (P.direction x).2

/-- The length of the piece through the crossing. -/
def crossRun (x : Fin D.numCrossings × Fin 4) : ℤ :=
  ((P.passageCorner x (P.crossingSide x + 1)).1 - (P.passageCorner x (P.crossingSide x)).1) *
      (P.direction x).1 +
    ((P.passageCorner x (P.crossingSide x + 1)).2 - (P.passageCorner x (P.crossingSide x)).2) *
      (P.direction x).2

/-- The part of the piece that lies before the crossing. -/
noncomputable def crossFraction (x : Fin D.numCrossings × Fin 4) : ℝ :=
  (P.crossOffset x : ℝ) / P.crossRun x

variable {P}

/-- The side of a passage through its crossing is one of the first three. -/
theorem crossingSide_le (x : Fin D.numCrossings × Fin 4) : P.crossingSide x ≤ 2 := by
  rw [crossingSide]; split_ifs <;> omega

/-- The first and the last side of a passage are vertical, the middle one is horizontal. -/
theorem passageCorner_axis (x : Fin D.numCrossings × Fin 4) :
    (P.passageCorner x 1).1 = (P.passageCorner x 0).1 ∧
      (P.passageCorner x 2).2 = (P.passageCorner x 1).2 ∧
      (P.passageCorner x 3).1 = (P.passageCorner x 2).1 ∧
      (P.passageCorner x 4).2 = (P.passageCorner x 3).2 :=
  ⟨rfl, rfl, rfl, rfl⟩

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The piece through the crossing: its direction, and room on both sides of the crossing. -/
theorem crossing_spec (x : Fin D.numCrossings × Fin 4) :
    P.direction x = axisVector (x.2 - P.first x.1) ∧
      2 ≤ P.crossOffset x ∧ P.crossOffset x + 2 ≤ P.crossRun x ∧
      P.crossingPoint x.1 = ((P.passageCorner x (P.crossingSide x)).1 +
          P.crossOffset x * (P.direction x).1,
        (P.passageCorner x (P.crossingSide x)).2 + P.crossOffset x * (P.direction x).2) ∧
      P.passageCorner x (P.crossingSide x + 1) = ((P.passageCorner x (P.crossingSide x)).1 +
          P.crossRun x * (P.direction x).1,
        (P.passageCorner x (P.crossingSide x)).2 + P.crossRun x * (P.direction x).2) := by
  obtain ⟨c, s⟩ := x
  obtain ⟨h1, h2, h3⟩ := hP.column_order c
  obtain ⟨p1, p2, p3, p4⟩ := P.opposite_slots c
  obtain ⟨b1, b2, b3, b4⟩ := P.bottom_slots c
  have hb : ∀ t : Fin 4, P.birth c < P.cap (c, t) := fun t => hP.birth_lt_cap (c, t)
  have hcap := hb (P.first c + 3)
  rcases P.slot_cases (c, s) with e | e | e | e <;>
    simp only [Prod.mk.injEq, true_and] at e <;> subst e
  · have hg : P.crossingSide (c, P.first c) = 1 := by
      simp [crossingSide]
    have hd : P.direction (c, P.first c) = (1, 0) := by
      simp only [direction, hg, passageCorner, p1, abscissa, sub_self, Int.sign_zero,
        Prod.mk.injEq, and_true]
      exact Int.sign_eq_one_of_pos (by omega)
    refine ⟨by simp [hd, axisVector], ?_, ?_, ?_, ?_⟩ <;>
      simp only [crossOffset, crossRun, hg, hd, crossingPoint, passageCorner, p1, b1,
        abscissa] <;>
      first | omega | (simp only [Prod.mk.injEq]; constructor <;> ring)
  · have hg : P.crossingSide (c, P.first c + 3) = 0 := by simp [crossingSide]
    have hd : P.direction (c, P.first c + 3) = (0, -1) := by
      simp only [direction, hg, passageCorner, b3, top, sub_self, Int.sign_zero, Prod.mk.injEq,
        true_and]
      exact Int.sign_eq_neg_one_of_neg (by omega)
    refine ⟨by rw [hd, show P.first c + 3 - P.first c = 3 by omega]; rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp only [crossOffset, crossRun, hg, hd, crossingPoint, passageCorner, b3, top,
        abscissa] <;>
      first | omega | (simp only [Prod.mk.injEq]; constructor <;> ring)
  · have hg : P.crossingSide (c, P.first c + 2) = 1 := by
      simp [crossingSide]
    have hd : P.direction (c, P.first c + 2) = (-1, 0) := by
      simp only [direction, hg, passageCorner, p2, abscissa, sub_self, Int.sign_zero,
        Prod.mk.injEq, and_true]
      exact Int.sign_eq_neg_one_of_neg (by omega)
    refine ⟨by rw [hd, show P.first c + 2 - P.first c = 2 by omega]; rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp only [crossOffset, crossRun, hg, hd, crossingPoint, passageCorner, p2, b2,
        abscissa] <;>
      first | omega | (simp only [Prod.mk.injEq]; constructor <;> ring)
  · have hg : P.crossingSide (c, P.first c + 1) = 2 := by
      simp [crossingSide]
    have hd : P.direction (c, P.first c + 1) = (0, 1) := by
      simp only [direction, hg, passageCorner, p4, b4, top, sub_self, Int.sign_zero,
        Prod.mk.injEq, true_and]
      exact Int.sign_eq_one_of_pos (by omega)
    refine ⟨by rw [hd, show P.first c + 1 - P.first c = 1 by omega]; rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp only [crossOffset, crossRun, hg, hd, crossingPoint, passageCorner, p4, b4, top,
        abscissa] <;>
      first | omega | (simp only [Prod.mk.injEq]; constructor <;> ring)

/-- The crossing lies strictly inside its piece. -/
theorem crossFraction_mem (x : Fin D.numCrossings × Fin 4) :
    0 < P.crossFraction x ∧ P.crossFraction x < 1 := by
  obtain ⟨-, h1, h2, -, -⟩ := hP.crossing_spec x
  have hr : (0 : ℝ) < P.crossRun x := by exact_mod_cast (show (0 : ℤ) < P.crossRun x by omega)
  refine ⟨div_pos (by exact_mod_cast (show (0 : ℤ) < P.crossOffset x by omega)) hr, ?_⟩
  rw [crossFraction, div_lt_one hr]
  exact_mod_cast (show P.crossOffset x < P.crossRun x by omega)

/-- The curve is at a crossing at the fraction of the piece through it. -/
theorem piecePoint_crossing (x₀ : Fin D.numCrossings × Fin 4) (i : ℕ) :
    P.piecePoint x₀ (4 * i + P.crossingSide (visit x₀ i)) (P.crossFraction (visit x₀ i)) =
      toPlane (P.crossingPoint (visit x₀ i).1) := by
  have hg := P.crossingSide_le (visit x₀ i)
  rw [piecePoint, show (4 * i + P.crossingSide (visit x₀ i)) / 4 = i by omega,
    show (4 * i + P.crossingSide (visit x₀ i)) % 4 = P.crossingSide (visit x₀ i) by omega]
  obtain ⟨-, h1, h2, h3, h4⟩ := hP.crossing_spec (visit x₀ i)
  have hr : (0 : ℝ) < P.crossRun (visit x₀ i) := by
    exact_mod_cast (show (0 : ℤ) < P.crossRun (visit x₀ i) by omega)
  rw [toPlane, h3, h4, crossFraction, Prod.mk.injEq]
  push_cast
  constructor <;> field_simp <;> ring

/-- No piece of the curve is a point. -/
theorem passageCorner_ne (x : Fin D.numCrossings × Fin 4) {r : ℕ} (hr : r < 4) :
    P.passageCorner x r ≠ P.passageCorner x (r + 1) := by
  have h1 := hP.bottom_lt_top x
  have h2 := hP.bottom_lt_top (D.opposite x)
  rw [P.bottom_opposite] at h2
  have h3 : x ≠ D.opposite x := fun h => by
    have := congrArg Prod.snd h
    simp only [opposite] at this
    omega
  have h4 := D.edge_ne (D.opposite x)
  intro h
  interval_cases r <;> simp only [passageCorner, Prod.mk.injEq, abscissa] at h
  · omega
  · exact h3 (hP.column_injective (by omega))
  · omega
  · exact h4 (hP.column_injective (by omega))

/-- A point of a piece determines how far along it lies. -/
theorem piecePoint_inj {x₀ : Fin D.numCrossings × Fin 4} {K : ℕ} {a b : ℝ}
    (h : P.piecePoint x₀ K a = P.piecePoint x₀ K b) : a = b := by
  have hne := hP.passageCorner_ne (visit x₀ (K / 4)) (r := K % 4) (Nat.mod_lt _ (by norm_num))
  rw [piecePoint, piecePoint, Prod.mk.injEq] at h
  by_contra hab
  refine hne (Prod.ext ?_ ?_)
  · have : (a - b) * ((P.passageCorner (visit x₀ (K / 4)) (K % 4 + 1)).1 -
        (P.passageCorner (visit x₀ (K / 4)) (K % 4)).1 : ℝ) = 0 := by linear_combination h.1
    have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)
    exact_mod_cast (sub_eq_zero.1 this).symm
  · have : (a - b) * ((P.passageCorner (visit x₀ (K / 4)) (K % 4 + 1)).2 -
        (P.passageCorner (visit x₀ (K / 4)) (K % 4)).2 : ℝ) = 0 := by linear_combination h.2
    have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)
    exact_mod_cast (sub_eq_zero.1 this).symm

/-- On which column or piece across a point of the curve lies; the end of its piece is left
out. -/
theorem piecePoint_on (x₀ : Fin D.numCrossings × Fin 4) (i : ℕ) {r : ℕ} (hr : r < 4) {a : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    let p := P.piecePoint x₀ (4 * i + r) a
    let x := visit x₀ i
    (r = 0 ∧ P.OnColumn x p ∧ p.2 ≠ P.bottom x) ∨
      (r = 1 ∧ P.OnBottom x p ∧ p.1 ≠ P.abscissa (D.opposite x)) ∨
      (r = 2 ∧ P.OnColumn (D.opposite x) p ∧ p.2 ≠ P.top (D.opposite x)) ∨
      (r = 3 ∧ P.OnTop (D.opposite x) p ∧ p.1 ≠ P.abscissa (visit x₀ (i + 1))) := by
  intro p x
  obtain ⟨ha0, ha1⟩ := ha
  have hp : p = ((1 - a) * (P.passageCorner x r).1 + a * (P.passageCorner x (r + 1)).1,
      (1 - a) * (P.passageCorner x r).2 + a * (P.passageCorner x (r + 1)).2) := by
    simp only [p, x, piecePoint, show (4 * i + r) / 4 = i by omega,
      show (4 * i + r) % 4 = r by omega]
  have h1 : (P.bottom x : ℝ) < P.top x := by
    exact_mod_cast (show P.bottom x < P.top x by linarith [hP.bottom_lt_top x])
  have h2 : (P.bottom x : ℝ) < P.top (D.opposite x) := by
    have := hP.bottom_lt_top (D.opposite x)
    rw [P.bottom_opposite] at this
    exact_mod_cast (show P.bottom x < P.top (D.opposite x) by linarith)
  have lerp : ∀ u v : ℝ, min u v ≤ (1 - a) * u + a * v ∧ (1 - a) * u + a * v ≤ max u v ∧
      ((1 - a) * u + a * v = v → u = v) := fun u v => by
    refine ⟨?_, ?_, fun h => mul_left_cancel₀ (sub_pos.2 ha1).ne' (by linear_combination h)⟩
    · rcases le_total u v with h | h <;> simp [h] <;> nlinarith
    · rcases le_total u v with h | h <;> simp [h] <;> nlinarith
  interval_cases r
  · refine .inl ⟨rfl, ⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [hp, passageCorner]
    · ring
    · nlinarith
    · nlinarith
    · exact fun h => absurd ((lerp _ _).2.2 h) h1.ne'
  · refine .inr (.inl ⟨rfl, ⟨?_, ?_, ?_⟩, ?_⟩) <;> simp only [hp, passageCorner]
    · ring
    · exact (lerp _ _).1
    · exact (lerp _ _).2.1
    · intro h
      have := hP.abscissa_inj ((lerp _ _).2.2 h)
      exact absurd (congrArg Prod.snd this) (by simp only [opposite]; omega)
  · refine .inr (.inr (.inl ⟨rfl, ⟨?_, ?_, ?_⟩, ?_⟩)) <;>
      simp only [hp, passageCorner, P.bottom_opposite]
    · ring
    · nlinarith
    · nlinarith
    · exact fun h => absurd ((lerp _ _).2.2 h) h2.ne
  · refine .inr (.inr (.inr ⟨rfl, ⟨?_, ?_, ?_⟩, ?_⟩)) <;> simp only [hp, passageCorner]
    · ring
    · exact (lerp _ _).1
    · exact (lerp _ _).2.1
    · intro h
      rw [visit_succ] at h
      exact D.edge_ne (D.opposite x) (hP.abscissa_inj ((lerp _ _).2.2 h)).symm

/-- **The plane curve meets itself only at the crossings.** -/
theorem piecePoint_eq (hk : D.IsKnotDiagram) {x₀ : Fin D.numCrossings × Fin 4} {K L : ℕ}
    (hK : K < 8 * D.numCrossings) (hL : L < 8 * D.numCrossings) {a b : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (h : P.piecePoint x₀ K a = P.piecePoint x₀ L b) :
    (K = L ∧ a = b) ∨ ∃ i < 2 * D.numCrossings, ∃ j < 2 * D.numCrossings, i ≠ j ∧
      (visit x₀ i).1 = (visit x₀ j).1 ∧
      K = 4 * i + P.crossingSide (visit x₀ i) ∧ a = P.crossFraction (visit x₀ i) ∧
      L = 4 * j + P.crossingSide (visit x₀ j) ∧ b = P.crossFraction (visit x₀ j) := by
  obtain ⟨i, r, hr, hi, rfl⟩ : ∃ i r, r < 4 ∧ i < 2 * D.numCrossings ∧ K = 4 * i + r :=
    ⟨K / 4, K % 4, by omega, by omega, by omega⟩
  obtain ⟨j, q, hq, hj, rfl⟩ : ∃ j q, q < 4 ∧ j < 2 * D.numCrossings ∧ L = 4 * j + q :=
    ⟨L / 4, L % 4, by omega, by omega, by omega⟩
  have hinj : ∀ {i j : ℕ}, i < 2 * D.numCrossings → j < 2 * D.numCrossings →
      visit x₀ i = visit x₀ j → i = j := fun hi hj => hk.visit_inj hi hj
  have hdis := fun i j => opposite_visit_ne x₀ i j
  have hoo : ∀ {i j : ℕ}, i < 2 * D.numCrossings → j < 2 * D.numCrossings →
      D.opposite (visit x₀ i) = D.opposite (visit x₀ j) → i = j := fun hi hj h =>
    hinj hi hj (D.opposite_involutive.injective h)
  -- where a column meets a piece across at a bottom, away from their ends
  have cross : ∀ {i j r}, i < 2 * D.numCrossings → j < 2 * D.numCrossings →
      (r = 0 ∧ visit x₀ i = ((visit x₀ j).1, P.first (visit x₀ j).1 + 3) ∨
        r = 2 ∧ D.opposite (visit x₀ i) = ((visit x₀ j).1, P.first (visit x₀ j).1 + 3)) →
      ((visit x₀ j).2 = P.first (visit x₀ j).1 ∨
        (visit x₀ j).2 = P.first (visit x₀ j).1 + 2) →
      i ≠ j ∧ (visit x₀ i).1 = (visit x₀ j).1 ∧ r = P.crossingSide (visit x₀ i) ∧
        1 = P.crossingSide (visit x₀ j) := by
    intro i j r hi hj hz hx
    have hside : 1 = P.crossingSide (visit x₀ j) := by
      rw [crossingSide]; split_ifs <;> omega
    rcases hz with ⟨rfl, hz⟩ | ⟨rfl, hz⟩
    · have h1 : (visit x₀ i).1 = (visit x₀ j).1 := (congrArg Prod.fst hz :)
      have h2 : (visit x₀ i).2 = P.first (visit x₀ j).1 + 3 := (congrArg Prod.snd hz :)
      refine ⟨?_, h1, ?_, hside⟩
      · rintro rfl; omega
      · rw [crossingSide, h1, if_pos h2]
    · have h1 : (visit x₀ i).1 = (visit x₀ j).1 := (congrArg Prod.fst hz :)
      have h2 : (visit x₀ i).2 + 2 = P.first (visit x₀ j).1 + 3 := (congrArg Prod.snd hz :)
      refine ⟨?_, h1, ?_, hside⟩
      · rintro rfl; omega
      · rw [crossingSide, h1, if_neg (by omega), if_pos (by omega)]
  -- the crossing case, once the pieces are known
  have finish : P.piecePoint x₀ (4 * i + r) a = toPlane (P.crossingPoint (visit x₀ i).1) →
      (i ≠ j ∧ (visit x₀ i).1 = (visit x₀ j).1 ∧ r = P.crossingSide (visit x₀ i) ∧
        q = P.crossingSide (visit x₀ j)) →
      ∃ i' < 2 * D.numCrossings, ∃ j' < 2 * D.numCrossings, i' ≠ j' ∧
        (visit x₀ i').1 = (visit x₀ j').1 ∧
        4 * i + r = 4 * i' + P.crossingSide (visit x₀ i') ∧ a = P.crossFraction (visit x₀ i') ∧
        4 * j + q = 4 * j' + P.crossingSide (visit x₀ j') ∧ b = P.crossFraction (visit x₀ j') := by
    rintro hp ⟨hij, hc, hr', hq'⟩
    refine ⟨i, hi, j, hj, hij, hc, by rw [hr'], ?_, by rw [hq'], ?_⟩
    · exact hP.piecePoint_inj (x₀ := x₀) (K := 4 * i + r)
        (hp.trans (by rw [hr', hP.piecePoint_crossing]))
    · refine hP.piecePoint_inj (x₀ := x₀) (K := 4 * j + q) (h.symm.trans (hp.trans ?_))
      rw [hq', hP.piecePoint_crossing, hc]
  have hsame : i = j → r = q → (4 * i + r = 4 * j + q ∧ a = b) := by
    rintro rfl rfl
    exact ⟨rfl, hP.piecePoint_inj h⟩
  rcases hP.piecePoint_on x₀ i hr ha with
      ⟨hr', hu, hue⟩ | ⟨hr', hu, hue⟩ | ⟨hr', hu, hue⟩ | ⟨hr', hu, hue⟩ <;>
    rcases hP.piecePoint_on x₀ j hq hb with
      ⟨hq', hv, hve⟩ | ⟨hq', hv, hve⟩ | ⟨hq', hv, hve⟩ | ⟨hq', hv, hve⟩ <;>
    rw [← h] at hv hve <;> subst hr' hq'
  -- a column of an entrance
  · exact .inl (hsame (hinj hi hj (hP.abscissa_inj (hu.1.symm.trans hv.1))) rfl)
  · rcases hP.column_bottom hu hv with ⟨hz | hz, hend⟩ | ⟨hz, hx, hpt⟩
    · exact absurd hend hue
    · exact absurd hz.symm (hdis j i)
    · obtain h' := cross hi hj (.inl ⟨rfl, hz⟩) hx
      exact .inr (finish (by rw [hpt, h'.2.1]) h')
  · exact absurd (hP.abscissa_inj (hu.1.symm.trans hv.1)).symm (hdis j i)
  · rcases (hP.column_top hu hv).1 with hz | hz
    · exact absurd hz.symm (hdis j i)
    · rw [← visit_succ] at hz
      exact absurd (hu.1.trans (by rw [hz])) hve
  -- a piece across at a bottom
  · rcases hP.column_bottom hv hu with ⟨hz | hz, hend⟩ | ⟨hz, hx, hpt⟩
    · exact absurd hend hve
    · exact absurd hz.symm (hdis i j)
    · obtain ⟨a1, a2, a3, a4⟩ := cross hj hi (.inl ⟨rfl, hz⟩) hx
      exact .inr (finish hpt ⟨a1.symm, a2.symm, a4, a3⟩)
  · rcases hP.bottom_bottom hu hv with hz | hz
    · exact .inl (hsame (hinj hj hi hz).symm rfl)
    · exact absurd hz.symm (hdis i j)
  · rcases hP.column_bottom hv hu with ⟨hz | hz, hend⟩ | ⟨hz, hx, hpt⟩
    · exact absurd hz (hdis j i)
    · exact absurd (hv.1.trans (by rw [hz])) hue
    · obtain ⟨a1, a2, a3, a4⟩ := cross hj hi (.inr ⟨rfl, hz⟩) hx
      exact .inr (finish hpt ⟨a1.symm, a2.symm, a4, a3⟩)
  · exact (hP.not_bottom_top hu hv).elim
  -- a column of an exit
  · exact absurd (hP.abscissa_inj (hu.1.symm.trans hv.1)) (hdis i j)
  · rcases hP.column_bottom hu hv with ⟨hz | hz, hend⟩ | ⟨hz, hx, hpt⟩
    · exact absurd hz (hdis i j)
    · exact absurd (hu.1.trans (by rw [hz])) hve
    · obtain h' := cross hi hj (.inr ⟨rfl, hz⟩) hx
      exact .inr (finish (by rw [hpt, h'.2.1]) h')
  · exact .inl (hsame (hoo hi hj (hP.abscissa_inj (hu.1.symm.trans hv.1))) rfl)
  · obtain ⟨hz, hend⟩ := hP.column_top hu hv
    rcases hz with hz | hz
    · exact absurd hend hue
    · exact absurd hend hue
  -- a piece across at a cap
  · rcases (hP.column_top hv hu).1 with hz | hz
    · exact absurd hz.symm (hdis i j)
    · rw [← visit_succ] at hz
      exact absurd (hv.1.trans (by rw [hz])) hue
  · exact (hP.not_bottom_top hv hu).elim
  · exact absurd (hP.column_top hv hu).2 hve
  · rcases hP.top_top hu hv with hz | hz
    · exact .inl (hsame (hoo hj hi hz).symm rfl)
    · rw [← visit_succ] at hz
      exact absurd hz (hdis j (i + 1))

end IsValid

end Canon.UnorientedDiagram.Layout
