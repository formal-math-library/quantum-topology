/-
The corners of the hexagons in the faces.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Cells

/-!
# Rim points

In the face `e 0` the rim point of `e` has the coordinate `ε` at `e 2` and lies at the height `η`
above the outermost arc at `e 1`.  It lies strictly on the inner side of the other arcs and strips
of the face, and glued faces have the same rim points.

## Main results

* `NormalSurfaces.edgeGaps_eq_arcSum`: the intervals on a side of a face.
* `NormalSurfaces.rimVertex_level_eq_zero_iff`.
* `NormalSurfaces.rimVertex_glued`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing Equiv

namespace NormalSurfaces

variable {τ : Type} {x : τ × Fin 10 → ℕ} {η ε : ℝ} {t : τ} {e : Perm (Fin 4)}

/-- The intervals on a side of a face, by the arcs of that face. -/
theorem edgeGaps_eq_arcSum {a b c : Fin 4} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    edgeGaps x t a b = arcSum x (t, c) a + arcSum x (t, c) b + 1 := by
  rw [edgeGaps, dif_neg hab, edgeCount_eq x ⟨(t, a, b), hab⟩ hca hcb]

/-- The coordinates of a rim point in the order of its label. -/
theorem rimVertex_apply (i : Fin 4) :
    rimVertex x η ε t e (e i) = ![0, 1 - ε - (arcSum x (t, e 0) (e 1) + η -
      ε * edgeGaps x t (e 1) (e 2)) / edgeGaps x t (e 1) (e 3), ε,
      (arcSum x (t, e 0) (e 1) + η - ε * edgeGaps x t (e 1) (e 2)) /
        edgeGaps x t (e 1) (e 3)] i := by
  simp only [rimVertex, symm_apply_apply]
  fin_cases i <;> simp

/-- A rim point lies on the face of its label. -/
theorem rimVertex_zero : rimVertex x η ε t e (e 0) = 0 := by simp [rimVertex_apply]

/-- The coordinate of a rim point at the corner `e 2` is `ε`. -/
theorem rimVertex_two : rimVertex x η ε t e (e 2) = ε := by simp [rimVertex_apply]

/-- A corner level, the corners named by `e`. -/
theorem cornerLevel_perm (b : Fin 4) (y : Fin 4 → ℝ) :
    cornerLevel x t b y = y (e 0) * edgeGaps x t b (e 0) + y (e 1) * edgeGaps x t b (e 1) +
      y (e 2) * edgeGaps x t b (e 2) + y (e 3) * edgeGaps x t b (e 3) := by
  rw [cornerLevel, ← Equiv.sum_comp e, Fin.sum_univ_four]

/-- The coordinates of a rim point add up to one. -/
theorem sum_rimVertex : ∑ i, rimVertex x η ε t e i = 1 := by
  rw [← Equiv.sum_comp e, Fin.sum_univ_four]
  simp only [rimVertex_apply, Matrix.cons_val]
  ring

/-- The rim point lies at the height `η` above the arc. -/
theorem cornerLevel_rimVertex :
    cornerLevel x t (e 1) (rimVertex x η ε t e) = arcSum x (t, e 0) (e 1) + η := by
  have hne : ∀ i j, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
  have h : (edgeGaps x t (e 1) (e 3) : ℝ) ≠ 0 := by
    rw [edgeGaps, dif_neg (hne 1 3 (by decide))]
    positivity
  simp only [cornerLevel_perm (e := e), rimVertex_apply, edgeGaps_self, Matrix.cons_val]
  norm_num
  field_simp
  ring

namespace IsMargin

variable (hm : IsMargin x η ε)
include hm

/-- The small margin is small against the arcs on every edge. -/
theorem eps_mul_lt (a b : Fin 4) : ε * edgeGaps x t a b < η / 4 := by
  have h := hm.eps_lt t a b
  have := hm.eps_pos
  linarith

/-- The small margin is below a quarter of the margin and below `1 / 8`. -/
theorem eps_lt_eta (t : τ) : 4 * ε < η ∧ ε < 1 / 8 := by
  have h := hm.eps_lt t 0 0
  rw [edgeGaps_self] at h
  push_cast at h
  exact ⟨by linarith, by linarith [hm.eta_lt]⟩

end IsMargin

/-- The rim point stays away from the two other sides of its edge. -/
theorem eps_lt_rimVertex (hm : IsMargin x η ε) :
    ε < rimVertex x η ε t e (e 1) ∧ ε < rimVertex x η ε t e (e 3) := by
  have hne : ∀ i j, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
  have h13 := edgeGaps_eq_arcSum (x := x) (t := t) (hne 1 3 (by decide)) (hne 0 1 (by decide))
    (hne 0 3 (by decide))
  have a := hm.eps_mul_lt (t := t) (e 1) (e 2)
  have b := hm.eps_mul_lt (t := t) (e 1) (e 3)
  have := hm.eta_pos
  have := hm.eta_lt
  have := hm.eps_pos
  have h0 : (0 : ℝ) ≤ ε * edgeGaps x t (e 1) (e 2) := by positivity
  have hG : (edgeGaps x t (e 1) (e 3) : ℝ) =
      arcSum x (t, e 0) (e 1) + arcSum x (t, e 0) (e 3) + 1 := by
    exact_mod_cast h13
  have hpos : (0 : ℝ) < edgeGaps x t (e 1) (e 3) := by rw [hG]; positivity
  have : (0 : ℝ) ≤ arcSum x (t, e 0) (e 1) := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ arcSum x (t, e 0) (e 3) := Nat.cast_nonneg _
  constructor
  · simp only [rimVertex_apply, Matrix.cons_val]
    rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hpos]
    linarith
  · simp only [rimVertex_apply, Matrix.cons_val]
    rw [lt_div_iff₀ hpos]
    linarith

/-- The coordinates of a rim point are not negative. -/
theorem rimVertex_nonneg (hm : IsMargin x η ε) (i : Fin 4) : 0 ≤ rimVertex x η ε t e i := by
  obtain ⟨j, rfl⟩ := e.surjective i
  obtain ⟨h1, h3⟩ := eps_lt_rimVertex (t := t) (e := e) hm
  have := hm.eps_pos
  have := rimVertex_zero (x := x) (η := η) (ε := ε) (t := t) (e := e)
  have := rimVertex_two (x := x) (η := η) (ε := ε) (t := t) (e := e)
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- In the face of a rim point the other corners are further off. -/
theorem rimVertex_level_pos (hm : IsMargin x η ε) {b : Fin 4} (hb : b ≠ e 0) (hb' : b ≠ e 1) :
    arcSum x (t, e 0) b + η < cornerLevel x t b (rimVertex x η ε t e) := by
  have hne : ∀ i j, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
  have cast_gaps : ∀ i j, i ≠ j → i ≠ 0 → j ≠ 0 → (edgeGaps x t (e i) (e j) : ℝ) =
      arcSum x (t, e 0) (e i) + arcSum x (t, e 0) (e j) + 1 := fun i j hij hi hj => by
    exact_mod_cast edgeGaps_eq_arcSum (x := x) (t := t) (hne i j hij) (hne 0 i hi.symm)
      (hne 0 j hj.symm)
  obtain ⟨h1, h3⟩ := eps_lt_rimVertex (t := t) (e := e) hm
  have hsum := sum_rimVertex (x := x) (η := η) (ε := ε) (t := t) (e := e)
  rw [← Equiv.sum_comp e, Fin.sum_univ_four, rimVertex_zero, rimVertex_two] at hsum
  have hlevel := cornerLevel_rimVertex (x := x) (η := η) (ε := ε) (t := t) (e := e)
  rw [cornerLevel_perm (e := e), rimVertex_zero, rimVertex_two, edgeGaps_self,
    cast_gaps 1 2 (by decide) (by decide) (by decide),
    cast_gaps 1 3 (by decide) (by decide) (by decide)] at hlevel
  push_cast at hlevel
  rw [cornerLevel_perm (e := e), rimVertex_zero, rimVertex_two]
  have := hm.eta_pos
  have := hm.eta_lt
  have := hm.eps_pos
  obtain ⟨j, rfl⟩ := e.surjective b
  have hj : j = 2 ∨ j = 3 :=
    (by decide : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → j = 2 ∨ j = 3) j (fun h => hb (h ▸ rfl))
      fun h => hb' (h ▸ rfl)
  set p := rimVertex x η ε t e (e 1)
  set r := rimVertex x η ε t e (e 3)
  set m1 : ℝ := ((arcSum x (t, e 0) (e 1) : ℕ) : ℝ) with hm1
  set m2 : ℝ := ((arcSum x (t, e 0) (e 2) : ℕ) : ℝ) with hm2
  set m3 : ℝ := ((arcSum x (t, e 0) (e 3) : ℕ) : ℝ) with hm3
  have : 0 ≤ m1 := Nat.cast_nonneg _
  have : 0 ≤ m2 := Nat.cast_nonneg _
  have : 0 ≤ m3 := Nat.cast_nonneg _
  have hp : 0 ≤ p := by linarith
  have hr : 0 ≤ r := by linarith
  rcases hj with rfl | rfl
  · rw [edgeGaps_self, cast_gaps 2 1 (by decide) (by decide) (by decide),
      cast_gaps 2 3 (by decide) (by decide) (by decide), ← hm1, ← hm2, ← hm3]
    have hG := hm.eps_mul_lt (t := t) (e 2) (e 1)
    rw [cast_gaps 2 1 (by decide) (by decide) (by decide), ← hm1, ← hm2] at hG
    push_cast
    have h₁ : 0 ≤ p * m1 + r * m3 := by positivity
    have h₂ : 0 ≤ ε * m1 := by positivity
    have h₃ : p + r = 1 - ε := by linarith
    linear_combination h₁ + h₂ + hG + (5 / 4 : ℝ) * hm.eta_lt + (m2 + 1) * h₃.ge
  · rw [edgeGaps_self, cast_gaps 3 1 (by decide) (by decide) (by decide),
      cast_gaps 3 2 (by decide) (by decide) (by decide), ← hm1, ← hm2, ← hm3]
    push_cast
    have h₁ : 0 ≤ ε * m2 := by positivity
    nlinarith [hlevel, hsum, h₁]

/-- A rim point lies on one arc only. -/
theorem rimVertex_level_eq_zero_iff (hm : IsMargin x η ε) {b : Fin 4} (hb : b ≠ e 0) :
    cornerLevel x t b (rimVertex x η ε t e) - arcSum x (t, e 0) b - η = 0 ↔ b = e 1 := by
  refine ⟨fun h => by_contra fun hb' => ?_, fun h => ?_⟩
  · linarith [rimVertex_level_pos (t := t) (e := e) hm hb hb']
  · subst h; rw [cornerLevel_rimVertex]; ring

/-- In its face a rim point is on the inner side of all strips. -/
theorem eps_le_rimVertex (hm : IsMargin x η ε) {b : Fin 4} (hb : b ≠ e 0) :
    ε ≤ rimVertex x η ε t e b ∧ (rimVertex x η ε t e b = ε ↔ b = e 2) := by
  obtain ⟨j, rfl⟩ := e.surjective b
  obtain ⟨h1, h3⟩ := eps_lt_rimVertex (t := t) (e := e) hm
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
  · exact absurd rfl hb
  · exact ⟨h1.le, iff_of_false h1.ne' (e.injective.ne (by decide))⟩
  · exact ⟨rimVertex_two.ge, iff_of_true rimVertex_two rfl⟩
  · exact ⟨h3.le, iff_of_false h3.ne' (e.injective.ne (by decide))⟩

/-- Glued faces have the same rim points. -/
theorem rimVertex_glued {g : TetrahedralGluing τ} (hx : IsFlatCoordinates g x) (i : Fin 4) :
    rimVertex x η ε (g.partner (t, e 0)).1 (g.vertexMap (t, e 0) * e)
      (g.vertexMap (t, e 0) i) = rimVertex x η ε t e i := by
  obtain ⟨j, rfl⟩ := e.surjective i
  have hne : ∀ i, i ≠ 0 → e i ≠ e 0 := fun i => e.injective.ne
  rw [show g.vertexMap (t, e 0) (e j) = (g.vertexMap (t, e 0) * e) j from rfl, rimVertex_apply,
    rimVertex_apply]
  simp only [Perm.mul_apply]
  rw [hx.edgeGaps_glued (hne 1 (by decide)) (hne 2 (by decide)),
    hx.edgeGaps_glued (hne 1 (by decide)) (hne 3 (by decide)),
    show ((g.partner (t, e 0)).1, g.vertexMap (t, e 0) (e 0)) = g.partner (t, e 0) from
      Prod.ext rfl (g.vertexMap_self (t, e 0)),
    ← hx.matching (t, e 0) (e 1)]

end NormalSurfaces
