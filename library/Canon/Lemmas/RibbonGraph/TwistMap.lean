/-
A compactly supported map of space that gives a vertical ribbon one full turn.
-/
import Canon.Lemmas.RibbonGraph.FullTwist
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maps of space that twist the vertical ribbon over the centre of the square

Near the centre line of the cube the map `RibbonGraphB.twistMap l` rotates each horizontal plane
by the angle `twistAngle` of its height; away from a tube of radius proportional to the size
`l ≤ 1` it moves nothing, and in between it interpolates linearly.

* It fixes the centre line and every point outside the open cube.
* For `l ≠ 0` it carries the figure of the vertical ribbon onto the figure of the ribbon twisted
  by a full turn.
* For each `l` it is smooth, and it is continuous in `l` and the point together, down to the
  identity at `l = 0`: the twist can be shrunk to the centre line, continuously but not smoothly.

The maps are not injective away from the centre line.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A smooth profile on the plane, `1` near the origin and `0` outside radius `1 / 4`. -/
def twistProfile : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨1 / 10, 1 / 4, by norm_num, by norm_num⟩

/-- The horizontal displacement of a point from the centre line of the cube. -/
def axisOffset (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - 1 / 2, p.2.1 - 1 / 2)

/-- The rotation of each horizontal plane about the centre line by `twistAngle` of its height. -/
def axisTurn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (Real.cos (twistAngle p.2.2) * (p.1 - 1 / 2) -
      Real.sin (twistAngle p.2.2) * (p.2.1 - 1 / 2)),
    1 / 2 + (Real.sin (twistAngle p.2.2) * (p.1 - 1 / 2) +
      Real.cos (twistAngle p.2.2) * (p.2.1 - 1 / 2)), p.2.2)

/-- The cut-off of the twisting map of size `l`: the profile scaled by `min |l| 1`, and `0` at
size `0`. -/
def twistCutoff (l : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  if l = 0 then 0 else twistProfile ((min |l| 1)⁻¹ • axisOffset p)

/-- The twisting map of size `l`. -/
def twistMap (l : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + twistCutoff l p • (axisTurn p - p)

theorem contDiff_axisOffset : ContDiff ℝ ∞ axisOffset := by
  unfold axisOffset
  fun_prop

theorem contDiff_axisTurn : ContDiff ℝ ∞ axisTurn := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.cos (twistAngle p.2.2) :=
    Real.contDiff_cos.comp (contDiff_twistAngle.comp (contDiff_snd.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.sin (twistAngle p.2.2) :=
    Real.contDiff_sin.comp (contDiff_twistAngle.comp (contDiff_snd.comp contDiff_snd))
  unfold axisTurn
  fun_prop

/-- At size `0` the twisting map is the identity. -/
theorem twistMap_zero (p : ℝ × ℝ × ℝ) : twistMap 0 p = p := by
  simp [twistMap, twistCutoff]

/-- The twisting map of each size is smooth. -/
theorem contDiff_twistMap (l : ℝ) : ContDiff ℝ ∞ (twistMap l) := by
  have h : ContDiff ℝ ∞ (twistCutoff l) := by
    unfold twistCutoff
    split_ifs
    · exact contDiff_const
    · exact twistProfile.contDiff.comp (contDiff_axisOffset.const_smul _)
  exact contDiff_id.add (h.smul (contDiff_axisTurn.sub contDiff_id))

/-- A point outside the tube of radius `min |l| 1 / 4` is not cut in. -/
theorem twistCutoff_eq_zero {l : ℝ} {p : ℝ × ℝ × ℝ} (h : min |l| 1 / 4 ≤ ‖axisOffset p‖) :
    twistCutoff l p = 0 := by
  unfold twistCutoff
  split_ifs with hl
  · rfl
  · have hm : 0 < min |l| 1 := lt_min (abs_pos.2 hl) one_pos
    apply twistProfile.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm]
    show (1 / 4 : ℝ) ≤ _
    rw [inv_mul_eq_div, le_div_iff₀ hm]
    linarith

/-- No point is moved further than `|l|`. -/
theorem dist_twistMap_le (l : ℝ) (p : ℝ × ℝ × ℝ) : dist (twistMap l p) p ≤ |l| := by
  rcases le_or_gt (min |l| 1 / 4) ‖axisOffset p‖ with h | h
  · rw [twistMap, twistCutoff_eq_zero h, zero_smul, add_zero, dist_self]
    exact abs_nonneg l
  · have hu : |p.1 - 1 / 2| ≤ |l| / 4 :=
      ((norm_fst_le (axisOffset p)).trans h.le).trans (by linarith [min_le_left |l| 1])
    have hv : |p.2.1 - 1 / 2| ≤ |l| / 4 :=
      ((norm_snd_le (axisOffset p)).trans h.le).trans (by linarith [min_le_left |l| 1])
    have hk : |twistCutoff l p| ≤ 1 := by
      unfold twistCutoff
      split_ifs
      · simp
      · rw [abs_of_nonneg twistProfile.nonneg]
        exact twistProfile.le_one
    have hd : ‖axisTurn p - p‖ ≤ |l| := by
      have hc := Real.abs_cos_le_one (twistAngle p.2.2)
      have hs := Real.abs_sin_le_one (twistAngle p.2.2)
      have m : ∀ a x : ℝ, |a| ≤ 1 → |a * x| ≤ |x| := fun a x ha => by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha
      have := abs_le.1 ((m _ (p.1 - 1 / 2) hc).trans hu)
      have := abs_le.1 ((m _ (p.1 - 1 / 2) hs).trans hu)
      have := abs_le.1 ((m _ (p.2.1 - 1 / 2) hc).trans hv)
      have := abs_le.1 ((m _ (p.2.1 - 1 / 2) hs).trans hv)
      have := abs_le.1 hu
      have := abs_le.1 hv
      simp only [Prod.norm_def, Real.norm_eq_abs, axisTurn, Prod.fst_sub, Prod.snd_sub, sub_self,
        abs_zero, max_le_iff, abs_le]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, abs_nonneg l⟩
    rw [dist_eq_norm, twistMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hk hd (norm_nonneg _) zero_le_one).trans (one_mul _).le

/-- The twisting maps depend continuously on the size and the point together, down to size
`0`. -/
theorem continuous_twistMap : Continuous fun z : ℝ × ℝ × ℝ × ℝ => twistMap z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z.1 = 0
  · have h0 : twistMap z.1 z.2 = z.2 := by rw [hz, twistMap_zero]
    rw [ContinuousAt, h0, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun w => (dist_triangle _ w.2 _).trans
        (add_le_add (dist_twistMap_le w.1 w.2) le_rfl)) ?_
    have hc : Continuous fun w : ℝ × ℝ × ℝ × ℝ => |w.1| + dist w.2 z.2 := by fun_prop
    simpa [hz] using hc.tendsto z
  · have hm : min |z.1| 1 ≠ 0 := (lt_min (abs_pos.2 hz) one_pos).ne'
    have hm' : ContinuousAt (fun w : ℝ × ℝ × ℝ × ℝ => min |w.1| 1) z := by fun_prop
    have h1 : ContinuousAt (fun w : ℝ × ℝ × ℝ × ℝ =>
        twistProfile ((min |w.1| 1)⁻¹ • axisOffset w.2)) z :=
      twistProfile.continuous.continuousAt.comp
        ((hm'.inv₀ hm).smul (contDiff_axisOffset.continuous.comp continuous_snd).continuousAt)
    have h2 : ContinuousAt (fun w : ℝ × ℝ × ℝ × ℝ => axisTurn w.2 - w.2) z :=
      ((contDiff_axisTurn.continuous.comp continuous_snd).sub continuous_snd).continuousAt
    refine (continuousAt_snd.add (h1.smul h2)).congr ?_
    filter_upwards [continuousAt_fst.eventually_ne hz] with w hw
    simp [twistMap, twistCutoff, hw]

/-- The twisting maps fix every point outside the interior of the cube. -/
theorem twistMap_eq_self (l : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∉ interior (Icc (0 : ℝ × ℝ × ℝ) 1)) :
    twistMap l p = p := by
  have e : Icc (0 : ℝ × ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨x, y, z⟩
    simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      mem_prod]
    tauto
  rw [e, interior_prod_eq, interior_prod_eq, interior_Icc] at hp
  simp only [mem_prod, mem_Ioo] at hp
  by_cases hxy : ‖axisOffset p‖ < 1 / 4
  · have hu := abs_lt.1 ((norm_fst_le (axisOffset p)).trans_lt hxy)
    have hv := abs_lt.1 ((norm_snd_le (axisOffset p)).trans_lt hxy)
    simp only [axisOffset] at hu hv
    have hz : p.2.2 ≤ 4 / 9 ∨ 5 / 9 ≤ p.2.2 := by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      exact hp ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have he : axisTurn p = p := by
      rcases hz with hz | hz
      · simp [axisTurn, twistAngle, smoothStep_of_le (by norm_num : (4 / 9 : ℝ) < 5 / 9) hz]
      · simp [axisTurn, twistAngle, smoothStep_of_ge (by norm_num : (4 / 9 : ℝ) < 5 / 9) hz]
    rw [twistMap, he, sub_self, smul_zero, add_zero]
  · rw [twistMap, twistCutoff_eq_zero (le_trans (by linarith [min_le_right |l| 1]) (not_lt.1 hxy)),
      zero_smul, add_zero]

/-- The twisting maps fix the centre line. -/
theorem twistMap_centre (l t : ℝ) : twistMap l (1 / 2, 1 / 2, t) = (1 / 2, 1 / 2, t) := by
  simp [twistMap, axisTurn]

/-- On the centre line the derivative of a twisting map of size not `0` turns the first
coordinate direction by the angle of the height and keeps the vertical direction. -/
theorem fderiv_twistMap_centre {l : ℝ} (hl : l ≠ 0) (t x w : ℝ) :
    fderiv ℝ (twistMap l) (1 / 2, 1 / 2, t) (x, 0, w) =
      (Real.cos (twistAngle t) * x, Real.sin (twistAngle t) * x, w) := by
  have hnear : twistMap l =ᶠ[𝓝 ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ)] axisTurn := by
    have hc : Continuous fun p : ℝ × ℝ × ℝ => (min |l| 1)⁻¹ • axisOffset p :=
      (contDiff_axisOffset.const_smul ((min |l| 1)⁻¹ : ℝ)).continuous
    have h0 : (min |l| 1)⁻¹ • axisOffset ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) = 0 := by
      simp [axisOffset]
    have hone := twistProfile.eventuallyEq_one
    filter_upwards [(h0 ▸ hc.tendsto ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ)).eventually hone] with p hp
    simp only [Pi.one_apply] at hp
    simp [twistMap, twistCutoff, hl, hp]
  rw [hnear.fderiv_eq]
  set q : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, t) with hq
  have hline : HasDerivAt (fun r : ℝ => ((1 / 2 + r * x, 1 / 2, t + r * w) : ℝ × ℝ × ℝ))
      (x, 0, w) 0 := by
    have hx : HasDerivAt (fun r : ℝ => 1 / 2 + r * x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add (1 / 2)
    have hw : HasDerivAt (fun r : ℝ => t + r * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add t
    exact hx.prodMk ((hasDerivAt_const _ _).prodMk hw)
  have hF : HasFDerivAt axisTurn (fderiv ℝ axisTurn q)
      ((fun r : ℝ => ((1 / 2 + r * x, 1 / 2, t + r * w) : ℝ × ℝ × ℝ)) 0) := by
    simpa [hq] using ((contDiff_axisTurn.differentiable (by simp)) q).hasFDerivAt
  refine (hF.comp_hasDerivAt 0 hline).unique ?_
  have hg : HasDerivAt (fun r : ℝ => twistAngle (t + r * w)) (deriv twistAngle t * w) 0 := by
    have hw : HasDerivAt (fun r : ℝ => t + r * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add t
    have ha : HasDerivAt twistAngle (deriv twistAngle t) (t + 0 * w) := by
      simpa using ((contDiff_twistAngle.differentiable (by simp)) t).hasDerivAt
    exact HasDerivAt.comp (h₂ := twistAngle) (0 : ℝ) ha hw
  have hx : HasDerivAt (fun r : ℝ => r * x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const x
  have h1 : HasDerivAt (fun r : ℝ => 1 / 2 + Real.cos (twistAngle (t + r * w)) * (r * x))
      (Real.cos (twistAngle t) * x) 0 := by
    simpa using (hg.cos.mul hx).const_add (1 / 2)
  have h2 : HasDerivAt (fun r : ℝ => 1 / 2 + Real.sin (twistAngle (t + r * w)) * (r * x))
      (Real.sin (twistAngle t) * x) 0 := by
    simpa using (hg.sin.mul hx).const_add (1 / 2)
  have h3 : HasDerivAt (fun r : ℝ => t + r * w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add t
  refine (h1.prodMk (h2.prodMk h3)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  simp [axisTurn]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- A twisting map of size not `0` carries the figure of the vertical ribbon over the centre
onto the figure of the ribbon twisted by a full turn. -/
theorem fullTwist_figure_eq_map_twistMap (X : C) (ε : Bool) {l : ℝ} (hl : l ≠ 0) :
    (fullTwist X ε).figure =
      (vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε).figure.map
        (twistMap l) := by
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · rw [vertical_figure, mem_fullTwist_figure]
    simp only [Figure.map, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
      refine ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, ?_⟩
      simp only [twistMap_centre, mul_one, mul_zero, fderiv_twistMap_centre hl]
      simp [mul_comm]
    · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
      refine ⟨s, hs, a, ha, b, hb, e, ?_⟩
      simp only [twistMap_centre, mul_one, mul_zero, fderiv_twistMap_centre hl]
      simp [mul_comm]
  · rw [fullTwist_figure_snd, vertical_figure]
    simp [Figure.map]

/-- The twisting maps are injective on the points of the vertical ribbon over the centre. -/
theorem injOn_twistMap_support_vertical (X : C) (ε : Bool) (l : ℝ) :
    InjOn (twistMap l)
      (vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε).support := by
  have key : ∀ p ∈ (vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε).support,
      twistMap l p = p := by
    rintro p (hp | hp)
    · obtain ⟨r, s, -, rfl⟩ := mem_iUnion.1 hp
      simpa [vertical, vsegment] using twistMap_centre l s
    · obtain ⟨c, -⟩ := mem_iUnion.1 hp
      exact c.elim0
  intro p hp q hq h
  rw [← key p hp, h, key q hq]

end Diagram

/-- The cube is homeomorphic to the closed unit ball of Euclidean 3-space. -/
theorem nonempty_homeomorph_cube_closedBall :
    Nonempty (Icc (0 : ℝ × ℝ × ℝ) 1 ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hprod : Icc (0 : ℝ × ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨x, y, z⟩
    simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      mem_prod]
    tauto
  have hK : Convex ℝ (Icc (0 : ℝ × ℝ × ℝ) 1) := by
    rw [hprod]
    exact (convex_Icc 0 1).prod ((convex_Icc 0 1).prod (convex_Icc 0 1))
  have hc : IsCompact (Icc (0 : ℝ × ℝ × ℝ) 1) := by
    rw [hprod]
    exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : (interior (Icc (0 : ℝ × ℝ × ℝ) 1)).Nonempty := by
    rw [hprod, interior_prod_eq, interior_prod_eq, interior_Icc]
    exact ⟨(1 / 2, 1 / 2, 1 / 2), by norm_num⟩
  let φ : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 : Convex ℝ (φ '' Icc (0 : ℝ × ℝ × ℝ) 1) := hK.linear_image φ.toLinearMap
  have h2 : (interior (φ '' Icc (0 : ℝ × ℝ × ℝ) 1)).Nonempty := by
    have := φ.toHomeomorph.image_interior (Icc (0 : ℝ × ℝ × ℝ) 1)
    rw [← show φ.toHomeomorph '' interior (Icc (0 : ℝ × ℝ × ℝ) 1) =
      interior (φ '' Icc (0 : ℝ × ℝ × ℝ) 1) from this]
    exact hne.image _
  have h3 : Bornology.IsBounded (φ '' Icc (0 : ℝ × ℝ × ℝ) 1) :=
    (hc.image φ.continuous).isBounded
  obtain ⟨e, -, he, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall h1 h2 h3
  have h4 : IsClosed (φ '' Icc (0 : ℝ × ℝ × ℝ) 1) := (hc.image φ.continuous).isClosed
  rw [h4.closure_eq] at he
  exact ⟨(φ.toHomeomorph.image _).trans ((e.image _).trans (Homeomorph.setCongr he))⟩

end RibbonGraphB

end
