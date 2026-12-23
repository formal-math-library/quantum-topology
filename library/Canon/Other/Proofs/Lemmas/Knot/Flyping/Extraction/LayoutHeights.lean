import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutLink
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourcePush

/-!
# Forms that keep the cells of a layout on one side of a route

A strip on a route that points up or down, as the route demands next to the crossings, is kept
away from the cells by affine forms: the height on level stretches, the height less that of the
arm next to a crossing, and at a crossing the two forms of the arms together. Each is zero on its
stretch and not positive on the cells nearby.

## Main definitions

* `Canon.UnorientedDiagram.Layout.armForm`

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.exists_stepForm`
* `Canon.UnorientedDiagram.Layout.IsValid.exists_nodeForms`
* `Canon.UnorientedDiagram.Layout.IsValid.eventually_visitForms`
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset Canon Canon.Flyping Filter
open scoped Topology

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The height over the arm of a slot, counted towards the side of the slot. -/
def armForm (x : Fin D.numCrossings × Fin 4) : Space →ᴬ[ℝ] ℝ :=
  heightCoord x + P.axisCoord x.1 (P.armDirection x) + ContinuousAffineMap.const ℝ _ (-1)

/-- The height times a number. -/
def heightForm (σ : ℝ) : Space →ᴬ[ℝ] ℝ :=
  (σ • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toContinuousAffineMap

/-- The values of the height form. -/
@[simp] theorem heightForm_apply (σ : ℝ) (X : Space) : heightForm σ X = σ * X 2 := by
  simp [heightForm]

/-- The linear part of the height form. -/
theorem contLinear_heightForm (σ : ℝ) (w : Space) : (heightForm σ).contLinear w = σ * w 2 := by
  simp [heightForm]

variable {P}

/-- The values of the form of an arm. -/
theorem armForm_apply (x : Fin D.numCrossings × Fin 4) (X : Space) :
    P.armForm x X = upperSign x * X 2 + P.crossCoord x.1 (P.armDirection x) X - 1 := by
  simp [armForm, heightCoord, axisCoord, crossCoord]
  ring

/-- On vertical vectors the form of an arm is the height. -/
theorem contLinear_armForm (x : Fin D.numCrossings × Fin 4) {w : Space} (h0 : w 0 = 0)
    (h1 : w 1 = 0) : (P.armForm x).contLinear w = upperSign x * w 2 := by
  simp [armForm, heightCoord, axisCoord, h0, h1]

/-- The point of a slot at its crossing. -/
theorem coord_endSpot (x : Fin D.numCrossings × Fin 4) :
    P.spotPoint (endSpot x) 0 = (P.crossingPoint x.1).1 ∧
      P.spotPoint (endSpot x) 1 = (P.crossingPoint x.1).2 ∧
      P.spotPoint (endSpot x) 2 = upperSign x := by
  unfold endSpot upperSign
  split_ifs <;> simp [spotPoint, spacePoint, toPlane]

/-- The points of a route between its ends. -/
theorem coord_routeSpot {x : Fin D.numCrossings × Fin 4} {i : ℕ} (h0 : 0 < i)
    (hi : i < P.routeLength x) :
    P.spotPoint (P.routeSpot x i) 0 = (P.routePoint x i).1 ∧
      P.spotPoint (P.routeSpot x i) 1 = (P.routePoint x i).2 ∧
      P.spotPoint (P.routeSpot x i) 2 = 0 := by
  rw [routeSpot, if_neg h0.ne', if_pos hi]
  simp [spotPoint, spacePoint, toPlane]

/-- The slot straight across the crossing has the same side. -/
theorem upperSign_opposite (x : Fin D.numCrossings × Fin 4) :
    upperSign (D.opposite x) = upperSign x := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> simp [upperSign, UnorientedDiagram.opposite]

/-- The arm straight across the crossing. -/
theorem crossCoord_opposite (x : Fin D.numCrossings × Fin 4) (X : Space) :
    P.crossCoord (D.opposite x).1 (P.armDirection (D.opposite x)) X =
      -P.crossCoord x.1 (P.armDirection x) X := by
  obtain ⟨c, s⟩ := x
  simp only [UnorientedDiagram.opposite, armDirection, crossCoord]
  rw [show s + 2 - P.first c + 2 = s - P.first c + 2 + 2 by omega, axisVector_add_two]
  simp
  ring

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The form of an arm at the two ends of its step. -/
theorem armForm_ends (x : Fin D.numCrossings × Fin 4) :
    P.armForm x (P.spotPoint (P.routeSpot x 0)) = 0 ∧
      P.armForm x (P.spotPoint (P.routeSpot x 1)) = 0 ∧
      P.armForm (D.opposite x) (P.spotPoint (P.routeSpot x 1)) = -2 ∧
      P.spotPoint (P.routeSpot x 1) 2 = 0 := by
  have hL := hP.two_lt_routeLength x
  obtain ⟨a0, a1, a2⟩ := coord_endSpot (P := P) x
  obtain ⟨b0, b1, b2⟩ := coord_routeSpot (P := P) (x := x) one_pos (by omega)
  have hp1 : P.routePoint x 1 = P.crossingPoint x.1 + axisVector (P.armDirection x) := by
    rw [routePoint_succ (show 0 < P.routeLength x by omega), IsValid.routePoint_zero,
      hP.routeStep_zero]
  rw [hp1] at b0 b1
  have ha : P.crossCoord x.1 (P.armDirection x) (P.spotPoint (P.routeSpot x 1)) = 1 := by
    rw [crossCoord, b0, b1]
    generalize P.armDirection x = d
    fin_cases d <;> simp [axisVector]
  refine ⟨?_, ?_, ?_, b2⟩
  · rw [show P.routeSpot x 0 = endSpot x from if_pos rfl, armForm_apply, crossCoord, a0, a1, a2,
      upperSign_mul_self]
    ring
  · rw [armForm_apply, b2, ha]; ring
  · rw [armForm_apply, crossCoord_opposite, b2, ha]; ring

/-- A point on the step of an arm. -/
theorem coord_arm (x : Fin D.numCrossings × Fin 4) (r : ℝ) :
    P.crossCoord x.1 (P.armDirection x)
        ((1 - r) • P.spotPoint (P.routeSpot x 0) + r • P.spotPoint (P.routeSpot x 1)) = r ∧
      P.crossCoord x.1 (P.armDirection x + 1)
        ((1 - r) • P.spotPoint (P.routeSpot x 0) + r • P.spotPoint (P.routeSpot x 1)) = 0 ∧
      ((1 - r) • P.spotPoint (P.routeSpot x 0) + r • P.spotPoint (P.routeSpot x 1)) 2 =
        (1 - r) * upperSign x := by
  have hL := hP.two_lt_routeLength x
  obtain ⟨a0, a1, a2⟩ := coord_endSpot (P := P) x
  obtain ⟨b0, b1, b2⟩ := coord_routeSpot (P := P) (x := x) one_pos (by omega)
  rw [show (1 : ℕ) = 0 + 1 from rfl, routePoint_succ (show 0 < P.routeLength x by omega),
    IsValid.routePoint_zero, hP.routeStep_zero, zero_add] at b0 b1
  rw [show P.routeSpot x 0 = endSpot x from if_pos rfl]
  generalize P.spotPoint (endSpot x) = A at a0 a1 a2 ⊢
  generalize P.spotPoint (P.routeSpot x 1) = B at b0 b1 b2 ⊢
  generalize P.armDirection x = d at b0 b1 ⊢
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  all_goals
    simp [crossCoord, axisVector] at b0 b1 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> simp [a0, a1, a2, b0, b1, b2] <;> ring

variable (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
  (hred : (Frame.ofDiagram h).IsReduced)
include hsph hred

/-- Along an arm, its foot included, the cells keep to the form of the arm or to the level. -/
theorem eventually_armForm (x : Fin D.numCrossings × Fin 4) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᶠ X in 𝓝 ((1 - r) • P.spotPoint (P.routeSpot x 0) + r • P.spotPoint (P.routeSpot x 1)),
      X ∈ (hP.layoutCells h hsph hred).space →
        (r = 1 ∧ upperSign x * X 2 ≤ 0) ∨ P.armForm x X ≤ 0 := by
  obtain ⟨hr0, hr1⟩ := hr
  set p := (1 - r) • P.spotPoint (P.routeSpot x 0) + r • P.spotPoint (P.routeSpot x 1)
  obtain ⟨pa, pb, pz⟩ := hP.coord_arm x r
  have hz : |p 2| < 1 := by
    rw [pz, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - r by linarith)]
    have : |upperSign x| = 1 := by unfold upperSign; split_ifs <;> simp
    rw [this]; linarith
  have hsign : spotHeight (P.spotAt (P.crossingPoint x.1) (P.armDirection x)) = upperSign x := by
    rw [hP.spotAt_armDirection, endSpot, upperSign]
    split_ifs <;> rfl
  have hside : ∀ᶠ X in 𝓝 p, r = 1 ∨ P.crossCoord x.1 (P.armDirection x) X < 1 := by
    rcases hr1.eq_or_lt with hr1 | hr1
    · exact .of_forall fun _ => .inl hr1
    · have hc : Continuous fun X : Space => P.crossCoord x.1 (P.armDirection x) X := by
        unfold crossCoord; fun_prop
      exact ((hc.tendsto p).eventually_lt_const (by rw [pa]; exact hr1)).mono fun _ g => .inr g
  filter_upwards [hP.eventually_arm x.1 (P.armDirection x) pb (by rw [pa]; exact hr0)
    (by rw [pa]; exact hr1) hz, hside] with X hX hs hXS
  obtain ⟨t, ht, hXt⟩ := Set.mem_iUnion₂.1 hXS
  have e : upperSign x * X 2 = max 0 (1 - P.crossCoord x.1 (P.armDirection x) X -
      |P.crossCoord x.1 (P.armDirection x + 1) X|) := by
    rw [hX t ht hXt, hsign, ← mul_assoc, upperSign_mul_self, one_mul]
  have hb := abs_nonneg (P.crossCoord x.1 (P.armDirection x + 1) X)
  rw [armForm_apply]
  rcases max_cases (0 : ℝ) (1 - P.crossCoord x.1 (P.armDirection x) X -
      |P.crossCoord x.1 (P.armDirection x + 1) X|) with ⟨g, -⟩ | ⟨g, -⟩ <;> rw [g] at e
  · rcases hs with hs | hs
    · exact .inl ⟨hs, e.le⟩
    · exact .inr (by linarith)
  · exact .inr (by linarith)

/-- **At a crossing** the cells keep to the forms of both arms of the strand. -/
theorem eventually_visitForms (x : Fin D.numCrossings × Fin 4) :
    ∀ᶠ X in 𝓝 (P.spotPoint (endSpot x)), X ∈ (hP.layoutCells h hsph hred).space →
      P.armForm x X ≤ 0 ∧ P.armForm (D.opposite x) X ≤ 0 := by
  have key : ∀ X : Space,
      upperSign x * X 2 - 1 +
          (|X 0 - (P.crossingPoint x.1).1| + |X 1 - (P.crossingPoint x.1).2|) ≤ 0 →
        P.armForm x X ≤ 0 ∧ P.armForm (D.opposite x) X ≤ 0 := fun X hX => by
    have hab := (abs_coord_add (P := P) x.1 (P.armDirection x) X).1
    have h0 := abs_nonneg (P.crossCoord x.1 (P.armDirection x + 1) X)
    have h1 := le_abs_self (P.crossCoord x.1 (P.armDirection x) X)
    have h2 := neg_le_abs (P.crossCoord x.1 (P.armDirection x) X)
    rw [armForm_apply, armForm_apply, crossCoord_opposite, upperSign_opposite]
    constructor <;> linarith
  by_cases hx : (x.2 : ℕ) % 2 = 1
  · rw [endSpot, if_pos hx]
    filter_upwards [hP.eventually_le_over x.1] with X hX hXS
    obtain ⟨t, ht, hXt⟩ := Set.mem_iUnion₂.1 hXS
    have := hX t ht hXt
    refine key X ?_
    simp only [upperSign, if_pos hx]
    linarith
  · rw [endSpot, if_neg hx]
    filter_upwards [hP.eventually_le_under x.1] with X hX hXS
    obtain ⟨t, ht, hXt⟩ := Set.mem_iUnion₂.1 hXS
    have := hX t ht hXt
    refine key X ?_
    simp only [upperSign, if_neg hx]
    linarith

omit hsph hred in
/-- No crossing is next to a lattice point of a route other than the feet. -/
theorem one_lt_dist_of_inner {x : Fin D.numCrossings × Fin 4} {i : ℕ} (h1 : 1 < i)
    (h2 : i + 1 < P.routeLength x) (c : Fin D.numCrossings) :
    1 < |((P.routePoint x i).1 : ℝ) - (P.crossingPoint c).1| +
      |((P.routePoint x i).2 : ℝ) - (P.crossingPoint c).2| := by
  have hi : i < P.routeLength x := by omega
  have hi' : i - 1 < P.routeLength x := by omega
  have hprev : P.routePoint x i = P.routePoint x (i - 1) + axisVector (P.routeStep x (i - 1)) := by
    rw [← routePoint_succ hi', show i - 1 + 1 = i by omega]
  by_contra hle
  have hle' : |(P.routePoint x i).1 - (P.crossingPoint c).1| +
      |(P.routePoint x i).2 - (P.crossingPoint c).2| ≤ 1 := by
    rify
    linarith
  obtain ⟨e, he⟩ := exists_eq_add_axisVector ((hP.routePoint_ne (by omega) hi).1 c) hle'
  have hse : P.IsSide (P.routePoint x i) e := by
    rw [← isSide_add, ← he]
    exact hP.isSide_crossingPoint c _
  have hback : P.IsSide (P.routePoint x i) (P.routeStep x (i - 1) + 2) := by
    rw [hprev, isSide_add]
    exact hP.isSide_routeStep hi'
  have hne : P.routeStep x i ≠ P.routeStep x (i - 1) + 2 := fun g => by
    have hk : P.routeLength x - i < P.routeLength (D.edge x) := by rw [hP.routeLength_edge]; omega
    have h3 := hP.routeStep_edge x (i := P.routeLength x - i) (by omega)
    rw [show P.routeLength x - 1 - (P.routeLength x - i) = i - 1 by omega, ← g] at h3
    have h4 := hP.eq_of_routeStep hk hi (by
      rw [hP.routePoint_edge x (Nat.sub_le _ _),
        show P.routeLength x - (P.routeLength x - i) = i by omega]) h3
    exact D.edge_ne x h4.1
  rcases hP.eq_or_eq_of_isSide (hP.routePoint_ne (by omega) hi).1 hne (hP.isSide_routeStep hi)
    hback hse with rfl | rfl
  · exact (hP.routePoint_ne (i := i + 1) (by omega) h2).1 c (by rw [routePoint_succ hi, he])
  · refine (hP.routePoint_ne (i := i - 1) (by omega) hi').1 c ?_
    rw [he, axisVector_add_two, hprev, add_neg_cancel_right]

/-- Near a point without crossings next to it the cells are level. -/
theorem eventually_height_eq_zero {v : ℤ × ℤ} {d : Fin 4} (hv : P.IsSide v d) {p : Space}
    (h0 : |p 0 - v.1| < 1) (h1 : |p 1 - v.2| < 1) (h2 : p 2 = 0)
    (hfar : ∀ c, 1 < |p 0 - (P.crossingPoint c).1| + |p 1 - (P.crossingPoint c).2|) :
    ∀ᶠ X in 𝓝 p, X ∈ (hP.layoutCells h hsph hred).space → X 2 = 0 := by
  have c0 : Continuous fun X : Space => |X 0 - v.1| := by fun_prop
  have c1 : Continuous fun X : Space => |X 1 - v.2| := by fun_prop
  have c2 : Continuous fun X : Space => |X 2| := by fun_prop
  filter_upwards [eventually_pointHat_eq_zero hfar, (c0.tendsto p).eventually_lt_const h0,
    (c1.tendsto p).eventually_lt_const h1,
    (c2.tendsto p).eventually_lt_const (show |p 2| < 1 by simp [h2])] with X g g0 g1 g2 hXS
  obtain ⟨_, ht, hXt⟩ := Set.mem_iUnion₂.1 hXS
  obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
  obtain ⟨w0, w1⟩ := hP.abs_sub_boxMiddle_le hv g0.le g1.le
  exact hP.eq_zero_of_pointHat_eq_zero ha hXt g ⟨(abs_lt.1 g2).1.le, w0, w1⟩

/-- **A form for a step.** It is zero on the step, on a spoke it is its height times the sign of
the step, the spoke being vertical on the arms, and near inner points of the step the cells keep
to it. -/
theorem exists_stepForm (x : Fin D.numCrossings × Fin 4) {i : ℕ} (hi : i < P.routeLength x)
    {σ : ℝ} (h₀ : i = 0 → σ = upperSign x)
    (h₁ : i + 1 = P.routeLength x → σ = upperSign (D.edge x)) :
    ∃ l : Space →ᴬ[ℝ] ℝ, l (P.spotPoint (P.routeSpot x i)) = 0 ∧
      l (P.spotPoint (P.routeSpot x (i + 1))) = 0 ∧
      (∀ w : Space, (i = 0 ∨ i + 1 = P.routeLength x → w 0 = 0 ∧ w 1 = 0) →
        l.contLinear w = σ * w 2) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ᶠ X in 𝓝 ((1 - r) • P.spotPoint (P.routeSpot x i) +
            r • P.spotPoint (P.routeSpot x (i + 1))),
          X ∈ (hP.layoutCells h hsph hred).space → l X ≤ 0 := by
  have hL := hP.two_lt_routeLength x
  rcases i.eq_zero_or_pos with rfl | hi0
  · obtain ⟨a0, a1, -⟩ := hP.armForm_ends x
    refine ⟨P.armForm x, a0, a1, fun w hw => ?_, fun r hr => ?_⟩
    · obtain ⟨w0, w1⟩ := hw (.inl rfl)
      rw [contLinear_armForm x w0 w1, h₀ rfl]
    · exact (hP.eventually_armForm h hsph hred x ⟨hr.1, hr.2.le⟩).mono fun X hX hXS =>
        (hX hXS).resolve_left fun g => hr.2.ne g.1
  rcases Nat.lt_or_eq_of_le (show i + 1 ≤ P.routeLength x by omega) with hlt | heq
  · obtain ⟨a0, a1, a2⟩ := coord_routeSpot (P := P) hi0 hi
    obtain ⟨b0, b1, b2⟩ := coord_routeSpot (P := P) (show 0 < i + 1 by omega) hlt
    refine ⟨heightForm σ, by simp [a2], by simp [b2], fun w _ => contLinear_heightForm σ w,
      fun r hr => ?_⟩
    set v := P.routePoint x i with hv
    set d := P.routeStep x i with hd
    rw [routePoint_succ hi, ← hv, ← hd] at b0 b1
    set p := (1 - r) • P.spotPoint (P.routeSpot x i) + r • P.spotPoint (P.routeSpot x (i + 1))
    have e0 : p 0 = v.1 + r * (axisVector d).1 := by simp [p, a0, b0]; ring
    have e1 : p 1 = v.2 + r * (axisVector d).2 := by simp [p, a1, b1]; ring
    have hcn := (hP.routePoint_ne (i := i + 1) (by omega) hlt).1
    rw [routePoint_succ hi] at hcn
    refine (hP.eventually_height_eq_zero h hsph hred (hP.isSide_routeStep hi) (p := p) ?_ ?_
      (by simp [p, a2, b2]) fun c => ?_).mono fun X hX hXS => by simp [hX hXS]
    all_goals (first | rw [e0, e1] | rw [e0] | rw [e1])
    on_goal 3 => exact one_lt_abs_add_abs hr ((hP.routePoint_ne hi0 hi).1 c) (hcn c)
    all_goals
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr.1]
      generalize d = d'
      fin_cases d' <;> simp [axisVector, hr.2]
  · have hx : ∀ j ≤ P.routeLength x, P.routeSpot x j =
        P.routeSpot (D.edge x) (P.routeLength x - j) := fun j hj => (hP.routeSpot_edge hj).symm
    rw [hx i hi.le, hx (i + 1) heq.le, show P.routeLength x - i = 1 by omega,
      show P.routeLength x - (i + 1) = 0 by omega]
    obtain ⟨a0, a1, -⟩ := hP.armForm_ends (D.edge x)
    refine ⟨P.armForm (D.edge x), a1, a0, fun w hw => ?_, fun r hr => ?_⟩
    · obtain ⟨w0, w1⟩ := hw (.inr heq)
      rw [contLinear_armForm _ w0 w1, h₁ heq]
    · have := hP.eventually_armForm h hsph hred (D.edge x) (r := 1 - r)
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [sub_sub_cancel, add_comm] at this
      exact this.mono fun X hX hXS => (hX hXS).resolve_left fun g => by linarith [hr.1, g.1]

/-- The two forms at a foot. -/
private theorem exists_footForms (x : Fin D.numCrossings × Fin 4) :
    ∃ l₀ l₁ : Space →ᴬ[ℝ] ℝ, (∀ l ∈ [l₀, l₁], l (P.spotPoint (P.routeSpot x 1)) = 0 ∧
        0 ≤ l (P.spotPoint (P.routeSpot x 0)) ∧ 0 ≤ l (P.spotPoint (P.routeSpot x 2)) ∧
        ∀ w : Space, w 0 = 0 → w 1 = 0 → l.contLinear w = upperSign x * w 2) ∧
      ∀ᶠ X in 𝓝 (P.spotPoint (P.routeSpot x 1)),
        X ∈ (hP.layoutCells h hsph hred).space → l₀ X ≤ 0 ∨ l₁ X ≤ 0 := by
  have hL := hP.two_lt_routeLength x
  obtain ⟨a0, a1, -, b2⟩ := hP.armForm_ends x
  obtain ⟨c0, c1, c2⟩ := coord_routeSpot (P := P) (x := x) two_pos hL
  obtain ⟨-, -, e2⟩ := coord_endSpot (P := P) x
  refine ⟨heightForm (upperSign x), P.armForm x, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      heightForm_apply, b2, mul_zero, c2, le_refl, true_and]
    refine ⟨⟨?_, fun w _ _ => contLinear_heightForm _ w⟩, a1, a0.ge, ?_,
      fun w => contLinear_armForm x⟩
    · rw [show P.routeSpot x 0 = endSpot x from if_pos rfl, e2, upperSign_mul_self]
      exact zero_le_one
    · rw [armForm_apply, c2, mul_zero, zero_add, sub_nonneg, crossCoord, c0, c1]
      have hne := (hP.routePoint_ne two_pos hL).1 x.1
      have e : P.routePoint x 2 =
          P.crossingPoint x.1 + axisVector (P.armDirection x) + axisVector (P.routeStep x 1) := by
        rw [routePoint_succ (i := 1) (by omega), routePoint_succ (i := 0) (by omega),
          IsValid.routePoint_zero, hP.routeStep_zero]
      rw [e] at hne ⊢
      generalize P.armDirection x = d at hne ⊢
      generalize P.routeStep x 1 = e at hne ⊢
      fin_cases d <;> fin_cases e <;> simp [axisVector, Prod.ext_iff] at hne ⊢ <;> linarith
  · have := hP.eventually_armForm h hsph hred x (r := 1) ⟨one_pos, le_rfl⟩
    rw [sub_self, zero_smul, zero_add, one_smul] at this
    exact this.mono fun X hX hXS => (hX hXS).imp (fun g => by simpa using g.2) id

/-- **Forms at a lattice point of a route.** They are zero there and nowhere negative at the two
neighbours, on a spoke they are its height times the sign, the spoke being vertical next to the
crossings, and the cells nearby keep to one of them. -/
theorem exists_nodeForms (x : Fin D.numCrossings × Fin 4) {i : ℕ} (hi0 : 0 < i)
    (hi : i < P.routeLength x) {σ : ℝ} (h₀ : i = 1 → σ = upperSign x)
    (h₁ : i + 1 = P.routeLength x → σ = upperSign (D.edge x)) :
    ∃ l₀ l₁ : Space →ᴬ[ℝ] ℝ, (∀ l ∈ [l₀, l₁], l (P.spotPoint (P.routeSpot x i)) = 0 ∧
        0 ≤ l (P.spotPoint (P.routeSpot x (i - 1))) ∧
        0 ≤ l (P.spotPoint (P.routeSpot x (i + 1))) ∧
        ∀ w : Space, (i = 1 ∨ i + 1 = P.routeLength x → w 0 = 0 ∧ w 1 = 0) →
          l.contLinear w = σ * w 2) ∧
      ∀ᶠ X in 𝓝 (P.spotPoint (P.routeSpot x i)),
        X ∈ (hP.layoutCells h hsph hred).space → l₀ X ≤ 0 ∨ l₁ X ≤ 0 := by
  have hL := hP.two_lt_routeLength x
  rcases eq_or_ne i 1 with rfl | hi1
  · obtain ⟨l₀, l₁, hl, hW⟩ := hP.exists_footForms h hsph hred x
    refine ⟨l₀, l₁, fun l hll => ?_, hW⟩
    obtain ⟨z0, z1, z2, z3⟩ := hl l hll
    exact ⟨z0, z1, z2, fun w hw => by
      obtain ⟨w0, w1⟩ := hw (.inl rfl)
      rw [z3 w w0 w1, h₀ rfl]⟩
  rcases Nat.lt_or_eq_of_le (show i + 1 ≤ P.routeLength x by omega) with hlt | heq
  · obtain ⟨a0, a1, a2⟩ := coord_routeSpot (P := P) hi0 hi
    obtain ⟨-, -, p2⟩ := coord_routeSpot (P := P) (x := x) (show 0 < i - 1 by omega) (by omega)
    obtain ⟨-, -, n2⟩ := coord_routeSpot (P := P) (show 0 < i + 1 by omega) hlt
    refine ⟨heightForm σ, heightForm σ, fun l hl => ?_, ?_⟩
    · obtain rfl : l = heightForm σ := by simpa using hl
      exact ⟨by simp [a2], by simp [p2], by simp [n2], fun w _ => contLinear_heightForm σ w⟩
    · exact (hP.eventually_height_eq_zero h hsph hred (hP.isSide_routeStep hi)
        (p := P.spotPoint (P.routeSpot x i)) (by simp [a0]) (by simp [a1]) a2 fun c => by
          rw [a0, a1]; exact hP.one_lt_dist_of_inner (by omega) hlt c).mono
        fun X hX hXS => .inl (by simp [hX hXS])
  · have hx : ∀ j ≤ P.routeLength x, P.routeSpot x j =
        P.routeSpot (D.edge x) (P.routeLength x - j) := fun j hj => (hP.routeSpot_edge hj).symm
    rw [hx i hi.le, hx (i + 1) heq.le, hx (i - 1) (by omega),
      show P.routeLength x - i = 1 by omega, show P.routeLength x - (i + 1) = 0 by omega,
      show P.routeLength x - (i - 1) = 2 by omega]
    obtain ⟨l₀, l₁, hl, hW⟩ := hP.exists_footForms h hsph hred (D.edge x)
    refine ⟨l₀, l₁, fun l hll => ?_, hW⟩
    obtain ⟨z0, z1, z2, z3⟩ := hl l hll
    exact ⟨z0, z2, z1, fun w hw => by
      obtain ⟨w0, w1⟩ := hw (.inr heq)
      rw [z3 w w0 w1, h₁ heq]⟩

end IsValid

end Canon.UnorientedDiagram.Layout
