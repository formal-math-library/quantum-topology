/-
The cylinder between two heights as an annulus in the plane.
-/
import Canon.Lemmas.FurtherTheorems.AnnularNets.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Plane.OrientationAxes
import Canon.Other.Proofs.QuantumInvariant.StringNet.Annulus
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The cylinder as a punctured plane

The cylinder below the height `5` is a punctured plane: the height gives the distance to the origin.
The part between the heights `-1` and `2` is the annulus between the radii `1` and `2`.

## Main definitions

* `Links5.StringNet.planeMap`: the map to the plane.
* `Links5.StringNet.polarChart`: the plane with the lower end of the cylinder in the middle.

## Main results

* `Links5.StringNet.isPlaneOrientationPreservingAt_planeMap`: it preserves the orientation.
-/

open Set Filter Topology FurtherTheorems.AnnularNets

noncomputable section

namespace Links5.StringNet

/-- The cylinder between the heights `-1` and `2` as the annulus between the radii `1` and `2`, the
upper circle inside. -/
def planeMap (x : Cylinder) : ℂ :=
  Canon.StringNet.annulusPoint (AddCircle.toCircle x.1) ((1 + x.2) / 3)

/-- The point of the cylinder with given polar coordinates, the lower end in the middle. -/
def polarPoint (w : ℂ) : Cylinder :=
  ((AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (-Complex.arg w)), 5 - 6 / ‖w‖)

theorem planeMap_polarPoint {w : ℂ} (hw : w ≠ 0) : planeMap (polarPoint w) = 2 / w := by
  have h : (AddCircle.toCircle (polarPoint w).1 : ℂ) * w = ‖w‖ := by
    rw [polarPoint, ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply,
      Circle.coe_exp]
    nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_left_comm, ← Complex.exp_add]
    simp
  rw [eq_div_iff hw, planeMap, Canon.StringNet.annulusPoint, mul_assoc, h, polarPoint]
  have hw' := norm_ne_zero_iff.2 hw
  rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat]
  congr 1
  field_simp
  ring

theorem continuous_planeMap : Continuous planeMap :=
  (Complex.continuous_ofReal.comp (continuous_const.sub
    ((continuous_const.add continuous_snd).div_const 3))).mul
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst))

theorem norm_planeMap {x : Cylinder} (hx : x.2 < 5) : ‖planeMap x‖ = (5 - x.2) / 3 := by
  rw [planeMap, Canon.StringNet.norm_annulusPoint _ (by linarith)]
  ring

theorem injOn_planeMap : InjOn planeMap {x | x.2 < 5} := fun x (hx : x.2 < 5) y (hy : y.2 < 5) h =>
  have h' : x.2 = y.2 := by
    have := congrArg norm h
    rw [norm_planeMap hx, norm_planeMap hy] at this
    linarith
  Prod.ext (AddCircle.injective_toCircle one_ne_zero
    (Canon.StringNet.annulusPoint_injective (t := (1 + y.2) / 3) (by linarith)
      (by simpa [planeMap, h'] using h))) h'

theorem planeMap_ne_zero {x : Cylinder} (hx : x.2 < 5) : planeMap x ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_planeMap hx]; linarith)

theorem height_polarPoint {w : ℂ} (hw : w ≠ 0) : (polarPoint w).2 < 5 :=
  sub_lt_self _ (div_pos (by norm_num) (norm_pos_iff.2 hw))

theorem polarPoint_planeMap {x : Cylinder} (hx : x.2 < 5) : polarPoint (2 / planeMap x) = x := by
  have h := div_ne_zero two_ne_zero (planeMap_ne_zero hx)
  refine injOn_planeMap (height_polarPoint h) hx ?_
  rw [planeMap_polarPoint h, div_div_cancel₀ two_ne_zero]

theorem continuousAt_polarPoint {w : ℂ} (hw : w ≠ 0) : ContinuousAt polarPoint w := by
  refine .prodMk ((Homeomorph.continuous _).continuousAt.comp ?_)
    (continuousAt_const.sub (continuousAt_const.div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 hw)))
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 (ContinuousAt.congr
    (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt |>.div
      continuousAt_id hw) ?_)
  filter_upwards [isOpen_ne.mem_nhds hw] with z hz
  refine ((Circle.coe_exp _).trans ((eq_div_iff hz).2 ?_)).symm
  nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_left_comm, ← Complex.exp_add]
  simp

/-- The annulus in the plane is oriented like the cylinder. -/
theorem isPlaneOrientationPreservingAt_planeMap {z : ℂ} (hz : z.im < 5) :
    Canon.IsPlaneOrientationPreservingAt (planeMap ∘ proj) z := by
  have hR : 0 < 5 - z.im := sub_pos.2 hz
  -- the change of the height that makes the map holomorphic
  let β : ℝ → ℝ := fun y => -Real.log (1 - y / (5 - z.im)) / (2 * Real.pi)
  let g : ℂ → ℂ := fun w => w.re + β w.im * Complex.I
  have hpos : ∀ w ∈ Metric.ball (0 : ℂ) (5 - z.im), 0 < 1 - w.im / (5 - z.im) := fun w hw => by
    have h := (le_abs_self _).trans_lt
      ((Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.1 hw))
    rwa [sub_pos, div_lt_one hR]
  have hc : ContinuousOn g (Metric.ball 0 (5 - z.im)) :=
    (Complex.continuous_ofReal.comp Complex.continuous_re).continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn (((ContinuousOn.log
        (continuous_const.sub (Complex.continuous_im.div_const _)).continuousOn
          fun w hw => (hpos w hw).ne').neg).div_const _)).mul continuousOn_const)
  have hre : ∀ w, (g w).re = w.re := fun w => by simp [g]
  have him : ∀ w, (g w).im = β w.im := fun w => by simp [g]
  have hi : InjOn g (Metric.ball 0 (5 - z.im)) := fun w hw w' hw' h => by
    refine Complex.ext (by rw [← hre w, h, hre]) ?_
    have h' : β w.im = β w'.im := by rw [← him w, h, him]
    have := Real.log_injOn_pos (hpos w hw) (hpos w' hw')
      (neg_injective ((div_left_inj' (by positivity)).1 h'))
    exact (div_left_inj' hR.ne').1 (sub_right_injective this)
  have hg : Canon.IsPlaneOrientationPreservingAt g 0 := by
    refine Canon.isPlaneOrientationPreservingAt_of_axes hR hc hi (by simp [g, β])
      (fun t ht _ => ?_) fun t ht htR => ?_
    · rw [hre, him]
      exact ⟨by simpa using mul_self_pos.2 ht, by simp [β]⟩
    · rw [hre, him]
      have ht1 : 0 < 1 - t / (5 - z.im) := by
        rw [sub_pos, div_lt_one hR]
        exact (le_abs_self t).trans_lt htR
      have h : (t * Complex.I).im = t := by simp
      refine ⟨by simp, ?_⟩
      rw [h]
      rcases lt_or_gt_of_ne ht with h0 | h0
      · exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos
          (by linarith [div_neg_of_neg_of_pos h0 hR]))) (by positivity)) h0
      · exact mul_pos (div_pos (neg_pos.2 (Real.log_neg ht1
          (by linarith [div_pos h0 hR]))) (by positivity)) h0
  have h0 : g 0 = 0 := by simp [g, β]
  have hz0 : z - z ∈ Metric.ball 0 (5 - z.im) := by simpa
  have h₁ : Canon.IsPlaneOrientationPreservingAt (fun y => g (y - z)) z :=
    ((Canon.SurfaceOrientation.isPositiveAt_plane
      (hc.continuousAt (Metric.isOpen_ball.mem_nhds hz0)) (by rwa [sub_self])).comp
        (f := fun y => y - z) (by simpa [sub_eq_add_neg] using
          Canon.isPlaneOrientationPreservingAt_affine one_ne_zero (-z) z)
            (continuous_id.sub continuous_const).continuousAt (Metric.isOpen_ball.mem_nhds hz0) hc
              hi).preserves
  set q : ℂ := (5 - z.im) / 3 * Complex.exp (2 * Real.pi * Complex.I * z.re)
  have hq : q ≠ 0 := mul_ne_zero (div_ne_zero (by exact_mod_cast hR.ne') (by norm_num))
    (Complex.exp_ne_zero _)
  let E : ℂ → ℂ := fun y => q * Complex.exp (2 * Real.pi * Complex.I * y)
  have hE : Continuous E := by fun_prop
  have hgc : ContinuousAt (fun y => g (y - z)) z :=
    ContinuousAt.comp (f := fun y => y - z) (hc.continuousAt (Metric.isOpen_ball.mem_nhds hz0))
      (continuous_id.sub continuous_const).continuousAt
  have h₂ : Canon.IsPlaneOrientationPreservingAt (fun y => E (g (y - z))) z := by
    refine ((Canon.SurfaceOrientation.isPositiveAt_plane (f := E) (p := g (z - z)) hE.continuousAt
      ?_).comp (f := fun y => g (y - z)) h₁ hgc (U := {y | |y.re| < 1 / 2})
        ((isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds ?_) hE.continuousOn
          fun y hy y' hy' h => ?_).preserves
    · refine Canon.isPlaneOrientationPreservingAt_of_hasDerivAt
        (((hasDerivAt_id (g (z - z))).const_mul (2 * Real.pi * Complex.I)).cexp.const_mul q) ?_
          (Eventually.of_forall fun _ => hE.continuousAt)
      simp [hq, Real.pi_ne_zero]
    · simp [hre]
    · have hs : ∀ y : ℂ, |y.re| < 1 / 2 → -Real.pi < (2 * Real.pi * Complex.I * y).im ∧
          (2 * Real.pi * Complex.I * y).im ≤ Real.pi := fun y hy => by
        have h : (2 * Real.pi * Complex.I * y).im = 2 * Real.pi * y.re := by simp
        obtain ⟨h1, h2⟩ := abs_lt.1 hy
        rw [h]
        constructor <;> nlinarith [Real.pi_pos]
      have := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hs y hy).1 (hs y hy).2 (hs y' hy').1
        (hs y' hy').2 (mul_left_cancel₀ hq h)
      exact mul_left_cancel₀ (by simp [Real.pi_ne_zero]) this
  refine h₂.congr ?_
  filter_upwards [(Metric.isOpen_ball.preimage (continuous_id.sub continuous_const)).mem_nhds hz0]
    with y hy
  have h : 0 < 1 - (y - z).im / (5 - z.im) := hpos _ hy
  have hb : Complex.exp (2 * Real.pi * Complex.I * g (y - z)) =
      (1 - (y - z).im / (5 - z.im) : ℝ) * Complex.exp (2 * Real.pi * Complex.I * (y - z).re) := by
    rw [← Real.exp_log h, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [g, β]
    generalize Real.log (1 - (y - z).im / (5 - z.im)) = r
    push_cast
    have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    linear_combination (-r : ℂ) * Complex.I_sq
  have hc : (AddCircle.toCircle (y.re : AddCircle (1 : ℝ)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * z.re) *
        Complex.exp (2 * Real.pi * Complex.I * (y - z).re) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_add]
    congr 1
    rw [Complex.sub_re]
    push_cast
    ring
  simp only [E, q, hb]
  change _ = ((2 - (1 + y.im) / 3 : ℝ) : ℂ) * (AddCircle.toCircle (y.re : AddCircle (1 : ℝ)) : ℂ)
  have hR' : (5 - z.im : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [hc, Complex.sub_im]
  push_cast
  field_simp
  ring

/-- The polar coordinates as a chart of the cylinder. -/
def polarChart : OpenPartialHomeomorph Cylinder ℂ where
  toFun x := 2 / planeMap x
  invFun := polarPoint
  source := {x | x.2 < 5}
  target := {0}ᶜ
  map_source' x hx := div_ne_zero two_ne_zero (planeMap_ne_zero hx)
  map_target' _ hw := height_polarPoint hw
  left_inv' _ hx := polarPoint_planeMap hx
  right_inv' w hw := by rw [planeMap_polarPoint hw, div_div_cancel₀ two_ne_zero]
  open_source := isOpen_lt continuous_snd continuous_const
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_const.div continuous_planeMap.continuousOn
    fun x hx => planeMap_ne_zero hx
  continuousOn_invFun w hw := (continuousAt_polarPoint hw).continuousWithinAt

end Links5.StringNet

end
