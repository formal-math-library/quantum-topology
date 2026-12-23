import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Box
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Profile

/-!
# The shift of a rerouting

Along the box about the patches a shift pushes the height at which the smoothed corner will lie
down to the level, and leaves everything outside the box where it is.

## Main definitions

* `Canon.Sutured.Frame.RerouteBox.top`, `Canon.Sutured.Frame.RerouteBox.shift`

## Main results

* `Canon.Sutured.Frame.RerouteBox.shift_apply`
* `Canon.Sutured.Frame.RerouteBox.shift_keeps`
-/

noncomputable section

open Set Filter Topology Function
open Canon.CornerSmoothing
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.RerouteBox

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}
  (β : F.RerouteBox b s D B G X)

/-- The height from which the profile of the corner vanishes. -/
def corner : ℝ := β.width / 4

/-- The height to be pushed down to the level, over each foot. -/
def top (p : N) : ℝ := β.cut p * cornerHeight β.corner (β.level p)

/-- How far a point goes down. -/
def down (x : N) : ℝ := shiftDown β.width (β.top (β.foot x)) (b x)

/-- How far a point goes up. -/
def up (x : N) : ℝ := shiftUp β.width (β.top (β.foot x)) (b x)

/-- The profile ends at a positive height. -/
theorem corner_pos : 0 < β.corner := div_pos β.width_pos (by norm_num)

/-- The height to push stays below the top of the box. -/
theorem top_mem (p : N) : 0 ≤ β.top p ∧ β.top p < β.width := by
  obtain ⟨h1, h2⟩ := cornerHeight_mem β.corner_pos (abs_le.1 (β.abs_level_le p)).2
  have hc := β.corner_pos
  refine ⟨mul_nonneg (β.cut_mem p).1 (by linarith), ?_⟩
  have h3 : β.cut p * cornerHeight β.corner (β.level p) ≤ 1 * β.corner :=
    mul_le_mul (β.cut_mem p).2 h2 (by linarith) zero_le_one
  have h4 : β.corner < β.width := by have := β.width_pos; rw [corner]; linarith
  show β.cut p * _ < _
  linarith

/-- Over the inner feet the height to push is that of the profile. -/
theorem top_inner {p : N} (hp : p ∈ β.inner) : β.top p = cornerHeight β.corner (β.level p) := by
  rw [top, β.cut_inner p hp, one_mul]

/-- Outside the box nothing is pushed. -/
theorem down_up_of_out {x : N} (hx : β.width ≤ |b x| ∨ β.foot x ∉ β.outer) :
    β.down x = 0 ∧ β.up x = 0 := by
  rcases hx with hx | hx
  · exact ⟨shiftDown_of_le (β.top_mem _).1 (β.top_mem _).2 hx, shiftUp_of_le β.width_pos hx⟩
  · have h0 : β.top (β.foot x) = 0 := by
      rw [top, β.cut_outer _ fun h => hx (interior_subset h), zero_mul]
    simp [down, up, shiftDown, shiftUp, h0]

/-- Both pushes in the coordinates of the box. -/
theorem flow_down_up {x : N} (hx : |b x| < β.width) :
    (β.flow (β.down x) x = β.flow (b x + β.down x) (β.foot x) ∧ |b x + β.down x| < β.width) ∧
      (β.flow (β.up x) x = β.flow (b x + β.up x) (β.foot x) ∧ |b x + β.up x| < β.width) :=
  ⟨⟨by rw [add_comm, β.flow_add, β.flow_foot],
    (shiftUp_shiftDown (β.top_mem _).1 (β.top_mem _).2 hx).1⟩,
    ⟨by rw [add_comm, β.flow_add, β.flow_foot],
    (shiftDown_shiftUp (β.top_mem _).1 (β.top_mem _).2 hx).1⟩⟩

/-- The two pushes are inverse. -/
theorem flow_up_flow_down (x : N) :
    β.flow (β.up (β.flow (β.down x) x)) (β.flow (β.down x) x) = x ∧
      β.flow (β.down (β.flow (β.up x) x)) (β.flow (β.up x) x) = x := by
  by_cases hx : |b x| < β.width ∧ β.foot x ∈ β.outer
  · obtain ⟨⟨hT, hd⟩, hU, hu⟩ := β.flow_down_up hx.1
    have hb0 := β.b_foot hx.1.le hx.2
    have b1 := β.b_orbit hx.2 hb0 hd.le
    have f1 := β.foot_orbit hx.2 hb0 hd.le
    have b2 := β.b_orbit hx.2 hb0 hu.le
    have f2 := β.foot_orbit hx.2 hb0 hu.le
    rw [← hT] at b1 f1
    rw [← hU] at b2 f2
    have e1 : b x + β.down x + β.up (β.flow (β.down x) x) = b x := by
      rw [up, f1, b1, down, (shiftUp_shiftDown (β.top_mem _).1 (β.top_mem _).2 hx.1).2]; ring
    have e2 : b x + β.up x + β.down (β.flow (β.up x) x) = b x := by
      rw [down, f2, b2, up, (shiftDown_shiftUp (β.top_mem _).1 (β.top_mem _).2 hx.1).2]; ring
    constructor
    · rw [hT, ← β.flow_add, add_comm, ← hT, e1, β.flow_foot]
    · rw [hU, ← β.flow_add, add_comm, ← hU, e2, β.flow_foot]
  · rw [not_and_or, not_lt] at hx
    obtain ⟨h1, h2⟩ := β.down_up_of_out hx
    simp [h1, h2, β.flow_zero]

/-- The height to push depends continuously on the foot. -/
theorem continuous_top : Continuous β.top :=
  β.contMDiff_cut.continuous.mul (continuousOn_cornerHeight.comp_continuous
    β.contMDiff_level.continuous fun p => (abs_le.1 (β.abs_level_le p)).2)

/-- Both pushes are continuous. -/
theorem continuous_down_up (hb : Continuous b) : Continuous β.down ∧ Continuous β.up := by
  have ht := β.continuous_top.comp (β.continuous_foot hb)
  refine ⟨continuous_const.min (Continuous.max ?_ ?_),
    ht.mul (continuous_const.max (continuous_const.sub (hb.abs.div_const _)))⟩
  · exact (ht.neg.mul (continuous_const.sub hb)).div₀ (continuous_const.sub ht)
      fun x => (sub_pos.2 (β.top_mem _).2).ne'
  · exact (ht.neg.mul (continuous_const.add hb)).div₀ (continuous_const.add ht)
      fun x => (add_pos_of_pos_of_nonneg β.width_pos (β.top_mem _).1).ne'

/-- The shift. -/
def shift (hb : Continuous b) : N ≃ₜ N where
  toFun x := β.flow (β.down x) x
  invFun x := β.flow (β.up x) x
  left_inv x := (β.flow_up_flow_down x).1
  right_inv x := (β.flow_up_flow_down x).2
  continuous_toFun :=
    β.contMDiff_flow.continuous.comp ((β.continuous_down_up hb).1.prodMk continuous_id)
  continuous_invFun :=
    β.contMDiff_flow.continuous.comp ((β.continuous_down_up hb).2.prodMk continuous_id)

variable {x : N} (hb : Continuous b)

/-- The shift in the coordinates of the box: a point comes to the level from the height to be
pushed, and to above it from above. -/
theorem shift_apply (hx : |b x| < β.width) : ∃ t, |t| < β.width ∧
    β.shift hb x = β.flow t (β.foot x) ∧ (0 ≤ t ↔ β.top (β.foot x) ≤ b x) ∧
      (t = 0 ↔ b x = β.top (β.foot x)) := by
  obtain ⟨⟨hT, hd⟩, -⟩ := β.flow_down_up hx
  obtain ⟨t1, t2⟩ := β.top_mem (β.foot x)
  refine ⟨_, hd, hT, ?_⟩
  rw [show b x + β.down x = _ from shiftDown_eq t1 t2 hx]
  have hρ := β.width_pos
  split_ifs with hle
  · have hd : 0 < β.width - β.top (β.foot x) := by linarith
    refine ⟨iff_of_true (div_nonneg (mul_nonneg (by linarith) hρ.le) hd.le) hle, ?_⟩
    rw [div_eq_zero_iff, or_iff_left hd.ne', mul_eq_zero, or_iff_left hρ.ne', sub_eq_zero]
  · have hd : 0 < β.width + β.top (β.foot x) := by linarith
    have hneg : (b x - β.top (β.foot x)) * β.width / (β.width + β.top (β.foot x)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hρ) hd
    exact ⟨iff_of_false hneg.not_ge hle, iff_of_false hneg.ne fun e => hle e.ge⟩

/-- Outside the box the shift rests. -/
theorem shift_of_out (hx : β.width ≤ |b x| ∨ β.foot x ∉ β.outer) : β.shift hb x = x := by
  simp [shift, (β.down_up_of_out hx).1, β.flow_zero]

/-- The shift keeps the side and the edge, and moves only off the cores and the sutures. -/
theorem shift_keeps : (0 ≤ P.height (β.shift hb x) ↔ 0 ≤ P.height x) ∧
    (P.height (β.shift hb x) = 0 ↔ P.height x = 0) ∧
    (β.shift hb x ≠ x → (∀ i, F.core i x < 0 ∧ F.core i (β.shift hb x) < 0) ∧
      x ∉ P.sutures ∧ β.shift hb x ∉ P.sutures) := by
  by_cases hx : |b x| < β.width ∧ β.foot x ∈ β.outer
  · obtain ⟨⟨he, hd⟩, -⟩ := β.flow_down_up hx.1
    obtain ⟨e1, e2⟩ := β.height_orbit hx.2 hd.le
    obtain ⟨o1, o1'⟩ := β.off_orbit hx.2 hd.le
    obtain ⟨g1, g2⟩ := β.height_orbit hx.2 hx.1.le
    obtain ⟨o2, o2'⟩ := β.off_orbit hx.2 hx.1.le
    rw [β.flow_foot] at g1 g2 o2 o2'
    rw [show β.shift hb x = _ from he]
    exact ⟨e1.trans g1.symm, e2.trans g2.symm, fun _ => ⟨fun i => ⟨o2 i, o1 i⟩, o2', o1'⟩⟩
  · rw [not_and_or, not_lt] at hx
    simp [β.shift_of_out hb hx]

/-- The shift keeps the part off the cores. -/
theorem shift_mem_offCores : β.shift hb x ∈ offCores P F.core ↔ x ∈ offCores P F.core := by
  obtain ⟨h1, -, h3⟩ := β.shift_keeps hb (x := x)
  refine and_congr h1 (forall_congr' fun i => ?_)
  by_cases he : β.shift hb x = x
  · rw [he]
  · obtain ⟨c1, c2⟩ := (h3 he).1 i
    exact iff_of_true c2.le c1.le

end Canon.Sutured.Frame.RerouteBox

end
