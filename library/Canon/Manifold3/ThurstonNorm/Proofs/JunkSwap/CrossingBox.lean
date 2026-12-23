/-
The box about the crossing and the projections onto the two levels.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.CrossingFlows

/-!
# The box about the crossing

The flows of a transverse pair make the square of the two phases the product of the crossing and
a square.  A point with small second phase is projected onto the level of the second map and then
pushed off the half square about the crossing, without changing its side.

## Main definitions

* `Circle.CrossingFlows.foot`, `Circle.CrossingFlows.place`, `Circle.CrossingFlows.side`

## Main results

* `Circle.CrossingFlows.exists_shiftBox`
* `Circle.CrossingFlows.continuousOn_side`, `Circle.CrossingFlows.side_place`
-/

open scoped Topology Real
open Set Filter Metric

noncomputable section

namespace Circle

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r : ℝ}

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
/-- The crossing box is open. -/
theorem isOpen_crossingBox (f g : C(N, Circle)) (r : ℝ) : IsOpen (crossingBox f g r) :=
  (isOpen_lt (continuous_abs_phase f.continuous) continuous_const).inter
    (isOpen_lt (continuous_abs_phase g.continuous) continuous_const)

namespace PushFlow

variable (P : PushFlow f g r)

/-- The flow at each time is continuous. -/
theorem continuous_flow_apply (s : ℝ) : Continuous (P.flow s) :=
  P.continuous_flow.comp (continuous_const.prodMk continuous_id)

/-- Flowing back undoes flowing on. -/
theorem flow_neg_apply (s : ℝ) (x : N) : P.flow (-s) (P.flow s x) = x := by
  rw [← P.flow_add, neg_add_cancel, P.flow_zero]

/-- Flowing on undoes flowing back. -/
theorem flow_apply_neg (s : ℝ) (x : N) : P.flow s (P.flow (-s) x) = x := by
  rw [← P.flow_add, add_neg_cancel, P.flow_zero]

end PushFlow

namespace CrossingFlows

variable (D : CrossingFlows f g r)

include D in
/-- Half the width of the box is positive. -/
theorem half_pos : 0 < r / 2 := by linarith [D.pos]

include D in
/-- A phase within the width of the box is less than one half. -/
theorem abs_lt_half {t : ℝ} (h : |t| < r) : |t| < 1 / 2 := by linarith [D.le]

/-- The crossing point under a point of the box. -/
def foot (x : N) : N :=
  D.right.flow (-phase g x) (D.left.flow (-phase f x) x)

/-- The point of the box over a crossing point at given phases. -/
def place (c : N) (q : ℝ × ℝ) : N :=
  D.left.flow q.1 (D.right.flow q.2 c)

/-- The foot of a point of the box is a crossing point. -/
theorem foot_mem {x : N} (hx : x ∈ crossingBox f g r) : D.foot x ∈ crossingSet f g := by
  obtain ⟨h1, h2⟩ := hx
  set y := D.left.flow (-phase f x) x
  have hs : |-phase f x| < r := by rwa [abs_neg]
  have hy1 : phase f y = 0 := by rw [D.left.phase_fst x _ h1 hs, add_neg_cancel]
  have hy2 : phase g y = phase g x := (D.left.phase_snd x _ h1 hs).2 h2
  have hz : |-phase g x| < r := by rwa [abs_neg]
  have hy1' : |phase f y| < r := by rw [hy1, abs_zero]; exact D.pos
  have hy2' : |phase g y| < r := by rwa [hy2]
  refine ⟨phase_eq_zero_iff.1 ?_, phase_eq_zero_iff.1 ?_⟩
  · exact ((D.right.phase_snd y _ hy2' hz).2 hy1').trans hy1
  · show phase g (D.right.flow (-phase g x) y) = 0
    rw [D.right.phase_fst y _ hy2' hz, hy2, add_neg_cancel]

/-- A point is the point over its foot at its phases. -/
theorem place_foot {x : N} : D.place (D.foot x) (phase f x, phase g x) = x := by
  simp only [place, foot, PushFlow.flow_apply_neg]

/-- The point over a crossing point has the given phases. -/
theorem phase_place {c : N} (hc : c ∈ crossingSet f g) {q : ℝ × ℝ} (h1 : |q.1| < r)
    (h2 : |q.2| < r) : phase f (D.place c q) = q.1 ∧ phase g (D.place c q) = q.2 := by
  have hf0 : phase f c = 0 := phase_eq_zero_iff.2 hc.1
  have hg0 : phase g c = 0 := phase_eq_zero_iff.2 hc.2
  set y := D.right.flow q.2 c
  have hc1 : |phase f c| < r := by rw [hf0, abs_zero]; exact D.pos
  have hc2 : |phase g c| < r := by rw [hg0, abs_zero]; exact D.pos
  have hy2 : phase g y = q.2 := by rw [D.right.phase_fst c _ hc2 h2, hg0, zero_add]
  have hy1 : phase f y = 0 := ((D.right.phase_snd c _ hc2 h2).2 hc1).trans hf0
  have hy1' : |phase f y| < r := by rw [hy1, abs_zero]; exact D.pos
  refine ⟨?_, ?_⟩
  · show phase f (D.left.flow q.1 y) = q.1
    rw [D.left.phase_fst y _ hy1' h1, hy1, zero_add]
  · show phase g (D.left.flow q.1 y) = q.2
    rw [(D.left.phase_snd y _ hy1' h1).2 (by rwa [hy2]), hy2]

/-- The point over a crossing point lies in the box. -/
theorem place_mem {c : N} (hc : c ∈ crossingSet f g) {q : ℝ × ℝ} (h1 : |q.1| < r)
    (h2 : |q.2| < r) : D.place c q ∈ crossingBox f g r := by
  obtain ⟨e1, e2⟩ := D.phase_place hc h1 h2
  exact ⟨by rwa [e1], by rwa [e2]⟩

/-- The foot of the point over a crossing point is that point. -/
theorem foot_place {c : N} (hc : c ∈ crossingSet f g) {q : ℝ × ℝ} (h1 : |q.1| < r)
    (h2 : |q.2| < r) : D.foot (D.place c q) = c := by
  obtain ⟨e1, e2⟩ := D.phase_place hc h1 h2
  rw [foot, e1, e2, place, PushFlow.flow_neg_apply, PushFlow.flow_neg_apply]

/-- The point over a crossing point depends continuously on it and on the phases. -/
theorem continuous_place : Continuous fun p : N × (ℝ × ℝ) => D.place p.1 p.2 :=
  D.left.continuous_flow.comp ((continuous_fst.comp continuous_snd).prodMk
    (D.right.continuous_flow.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))

/-- The foot is continuous on the box. -/
theorem continuousOn_foot : ContinuousOn D.foot (crossingBox f g r) := fun x hx => by
  have hf := continuousAt_phase f.continuous (D.abs_lt_half hx.1)
  have hg := continuousAt_phase g.continuous (D.abs_lt_half hx.2)
  exact (ContinuousAt.comp (g := fun p : ℝ × N => D.right.flow p.1 p.2)
    D.right.continuous_flow.continuousAt (hg.neg.prodMk
      (ContinuousAt.comp (g := fun p : ℝ × N => D.left.flow p.1 p.2)
        D.left.continuous_flow.continuousAt (hf.neg.prodMk continuousAt_id)))).continuousWithinAt

/-- **The box.**  About a shifted first phase a square of phases is the product of the crossing
and a square. -/
theorem exists_shiftBox {δ R : ℝ} (hR : |δ| + R ≤ r) :
    ∃ e : ↥{x : N | |phase f x - δ| < R ∧ |phase g x| < R} ≃ₜ
        ↥(crossingSet f g) × ball (0 : ℝ × ℝ) R,
      (∀ x, ((e x).2 : ℝ × ℝ) = (phase f x - δ, phase g x)) ∧
        ∀ x, ((e x).1 : N) = D.foot x := by
  have hd := abs_nonneg δ
  have hball : ∀ {q : ℝ × ℝ}, q ∈ ball (0 : ℝ × ℝ) R → |q.1| < R ∧ |q.2| < R := fun {q} hq => by
    rwa [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hq
  have hshift : ∀ {q : ℝ × ℝ}, q ∈ ball (0 : ℝ × ℝ) R → |q.1 + δ| < r ∧ |q.2| < r := fun {q} hq =>
    ⟨(abs_add_le _ _).trans_lt (by linarith [(hball hq).1]), by linarith [(hball hq).2]⟩
  have hin : ∀ x : ↥{x : N | |phase f x - δ| < R ∧ |phase g x| < R},
      (x : N) ∈ crossingBox f g r := fun x => by
    refine ⟨?_, by linarith [x.2.2]⟩
    have := abs_add_le (phase f x - δ) δ
    rw [sub_add_cancel] at this
    linarith [x.2.1]
  refine ⟨{ toFun := fun x => (⟨D.foot x, D.foot_mem (hin x)⟩,
              ⟨(phase f x - δ, phase g x), by
                rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
                  Real.norm_eq_abs]
                exact x.2⟩)
            invFun := fun p => ⟨D.place p.1 (p.2.1.1 + δ, p.2.1.2), by
              obtain ⟨e1, e2⟩ := D.phase_place p.1.2 (hshift p.2.2).1 (hshift p.2.2).2
                (q := (p.2.1.1 + δ, p.2.1.2))
              show |phase f _ - δ| < R ∧ |phase g _| < R
              rw [e1, e2, add_sub_cancel_right]
              exact hball p.2.2⟩
            left_inv := fun x => Subtype.ext (by
              show D.place (D.foot x) (phase f x - δ + δ, phase g x) = x
              rw [sub_add_cancel, place_foot])
            right_inv := fun p => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x => rfl, fun x => rfl⟩
  · obtain ⟨e1, e2⟩ := D.phase_place p.1.2 (hshift p.2.2).1 (hshift p.2.2).2
      (q := (p.2.1.1 + δ, p.2.1.2))
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact D.foot_place p.1.2 (hshift p.2.2).1 (hshift p.2.2).2
    · show (phase f _ - δ, phase g _) = (p.2 : ℝ × ℝ)
      rw [e1, e2, add_sub_cancel_right]
  · set S := {x : N | |phase f x - δ| < R ∧ |phase g x| < R}
    have hfoot : Continuous fun x : S => D.foot x := continuous_iff_continuousAt.2 fun x =>
      ((D.continuousOn_foot x (hin x)).continuousAt
        ((isOpen_crossingBox f g r).mem_nhds (hin x))).comp continuous_subtype_val.continuousAt
    have hu : Continuous fun x : S => phase f (x : N) := continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := phase f)
        (continuousAt_phase f.continuous (D.abs_lt_half (hin x).1))
        continuous_subtype_val.continuousAt
    have hv : Continuous fun x : S => phase g (x : N) := continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := phase g)
        (continuousAt_phase g.continuous (D.abs_lt_half (hin x).2))
        continuous_subtype_val.continuousAt
    exact (hfoot.subtype_mk _).prodMk (((hu.sub continuous_const).prodMk hv).subtype_mk _)
  · exact ((D.continuous_place.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).add
        continuous_const).prodMk (continuous_snd.comp
          (continuous_subtype_val.comp continuous_snd))))).subtype_mk _)

/-! ### The projection onto the second level, off the crossing -/

/-- The push of a phase out of the half window, on its side. -/
def outward (r t : ℝ) : ℝ := (max |t| (r / 2) - |t|) * (t / |t|)

/-- A point of small second phase carried onto the level of the second map and off the half square
about the crossing. -/
def side (x : N) : N :=
  D.left.flow (outward r (phase f (D.right.flow (-phase g x) x)))
    (D.right.flow (-phase g x) x)

/-- Outside the half window nothing is pushed. -/
theorem outward_of_le {t : ℝ} (h : r / 2 ≤ |t|) : outward r t = 0 := by
  rw [outward, max_eq_left h, sub_self, zero_mul]

include D in
/-- The push of a non-zero phase is within the width. -/
theorem abs_outward_lt {t : ℝ} (ht : t ≠ 0) : |outward r t| < r := by
  have h1 : (0 : ℝ) < |t| := abs_pos.2 ht
  rw [outward, abs_mul, abs_div, abs_abs, div_self h1.ne', mul_one,
    abs_of_nonneg (sub_nonneg.2 (le_max_left _ _))]
  rcases le_total |t| (r / 2) with h | h
  · rw [max_eq_right h]; linarith [D.pos]
  · rw [max_eq_left h, sub_self]; exact D.pos

/-- Projected onto the level of the second map, a point keeps a small first phase and a large one
stays large. -/
theorem phase_project {x : N} (hx : |phase g x| < r) :
    phase g (D.right.flow (-phase g x) x) = 0 ∧
      (|phase f x| < r → phase f (D.right.flow (-phase g x) x) = phase f x) ∧
      (r ≤ |phase f x| → r ≤ |phase f (D.right.flow (-phase g x) x)|) := by
  have hs : |-phase g x| < r := by rwa [abs_neg]
  obtain ⟨h1, h2⟩ := D.right.phase_snd x _ hx hs
  refine ⟨by rw [D.right.phase_fst x _ hx hs, add_neg_cancel], h2, fun h => ?_⟩
  by_contra hc
  exact h.not_gt (h1.1 (not_le.1 hc))

/-- The pushed point is on the level, off the half window and on the same side. -/
theorem phase_side {x : N} (hx : |phase g x| < r) (hx' : phase f x ≠ 0) :
    g (D.side x) = 1 ∧ r / 2 ≤ |phase f (D.side x)| ∧
      (|phase f x| < r → (phase f (D.side x) < 0 ↔ phase f x < 0)) := by
  obtain ⟨hv, hu, hu'⟩ := D.phase_project hx
  set y := D.right.flow (-phase g x) x
  have hy0 : phase f y ≠ 0 := fun h0 => by
    rcases lt_or_ge |phase f x| r with h | h
    · exact hx' ((hu h).symm.trans h0)
    · have := hu' h
      rw [h0, abs_zero] at this
      linarith [D.pos]
  have ha := abs_pos.2 hy0
  rcases lt_or_ge |phase f y| r with hy | hy
  · obtain ⟨-, h2⟩ := D.left.phase_snd y _ hy (D.abs_outward_lt hy0)
    have e1 := D.left.phase_fst y _ hy (D.abs_outward_lt hy0)
    have e2 : phase g (D.side x) = 0 := (h2 (by rw [hv, abs_zero]; exact D.pos)).trans hv
    have key : phase f (D.side x) = max |phase f y| (r / 2) * (phase f y / |phase f y|) := by
      refine e1.trans ?_
      rw [outward, sub_mul]
      field_simp
      ring
    refine ⟨phase_eq_zero_iff.1 e2, ?_, fun h => ?_⟩
    · rw [key, abs_mul, abs_div, abs_abs, div_self ha.ne', mul_one]
      exact (le_max_right _ _).trans (le_abs_self _)
    · rw [key, ← hu h]
      rw [mul_div_assoc', div_lt_iff₀ ha, zero_mul]
      have hm : 0 < max |phase f y| (r / 2) := lt_max_of_lt_left ha
      exact ⟨fun hh => neg_of_mul_neg_right hh hm.le, fun hh => mul_neg_of_pos_of_neg hm hh⟩
  · have e : D.side x = y := by
      show D.left.flow (outward r (phase f y)) y = y
      rw [outward_of_le (by linarith [D.pos]), D.left.flow_zero]
    refine ⟨e ▸ phase_eq_zero_iff.1 hv, by rw [e]; linarith [D.pos], fun h => ?_⟩
    rw [hu h] at hy
    exact absurd h hy.not_gt

/-- A point of the level off the half window is fixed. -/
theorem side_of_level {x : N} (hx : g x = 1) (hx' : r / 2 ≤ |phase f x|) : D.side x = x := by
  rw [side, phase_eq_zero_iff.2 hx, neg_zero, D.right.flow_zero, outward_of_le hx',
    D.left.flow_zero]

/-- The push is continuous where the second phase is small and the first is not zero. -/
theorem continuousOn_side :
    ContinuousOn D.side {x : N | |phase g x| < r ∧ phase f x ≠ 0} := fun x ⟨hx, hx'⟩ => by
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨hv, hu, hu'⟩ := D.phase_project hx
  have hg := continuousAt_phase g.continuous (D.abs_lt_half hx)
  have hP : ContinuousAt (fun y => D.right.flow (-phase g y) y) x :=
    ContinuousAt.comp (g := fun p : ℝ × N => D.right.flow p.1 p.2)
      D.right.continuous_flow.continuousAt (hg.neg.prodMk continuousAt_id)
  set y := D.right.flow (-phase g x) x
  have hy0 : phase f y ≠ 0 := fun h0 => by
    rcases lt_or_ge |phase f x| r with h | h
    · exact hx' ((hu h).symm.trans h0)
    · have := hu' h
      rw [h0, abs_zero] at this
      linarith [D.pos]
  have hout : ContinuousAt (fun z => outward r (phase f z)) y := by
    rcases lt_or_ge |phase f y| r with hy | hy
    · have hc := continuousAt_phase f.continuous (D.abs_lt_half hy)
      exact (((hc.abs.max continuousAt_const).sub hc.abs).mul
        (hc.div hc.abs (abs_ne_zero.2 hy0)))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(continuous_abs_phase f.continuous).continuousAt.eventually
        (eventually_gt_nhds (show r / 2 < |phase f y| by linarith [D.pos]))] with z hz
      exact (outward_of_le hz.le).symm
  exact ContinuousAt.comp (g := fun p : ℝ × N => D.left.flow p.1 p.2)
    (f := fun y => (outward r (phase f (D.right.flow (-phase g y) y)),
      D.right.flow (-phase g y) y))
    D.left.continuous_flow.continuousAt
    ((ContinuousAt.comp (g := fun z => outward r (phase f z))
      (f := fun y => D.right.flow (-phase g y) y) hout hP).prodMk hP)

/-- On either half of the square over a crossing point the projection is read at the middle of
the half axis. -/
theorem side_place {c : N} (hc : c ∈ crossingSet f g) {s : ℝ} (hs : |s| = r / 2) :
    D.side (D.place c (s, 0)) = D.place c (s, 0) := by
  have h1 : |s| < r := by linarith [D.pos]
  obtain ⟨e1, e2⟩ := D.phase_place hc (q := (s, 0)) h1 (by simpa using D.pos)
  exact D.side_of_level (phase_eq_zero_iff.1 e2) (by rw [e1, hs])

end CrossingFlows

end Circle

end
