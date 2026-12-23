import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The unit ball stretched onto space

A radial diffeomorphism of the open unit ball onto space is the identity on the ball of radius one
half and takes `t u` to `(1 - t)⁻¹ u` near the boundary. So the punctured ball, seen from outside,
is the complement of a ball seen from inside.

## Main definitions

* `Canon.stretchRadius`: the profile;
* `Canon.ballStretch`, `Canon.ballShrink`: the map and its inverse.
-/

noncomputable section

open Set Metric Function Filter Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- The radius to which the radius `t < 1` is stretched: `t` up to one half and `(1 - t)⁻¹` from
three quarters on. -/
def stretchRadius (t : ℝ) : ℝ :=
  t + Real.smoothTransition (4 * t - 2) * ((1 - t)⁻¹ - t)

theorem stretchRadius_of_le {t : ℝ} (ht : t ≤ 1 / 2) : stretchRadius t = t := by
  simp [stretchRadius, Real.smoothTransition.zero_of_nonpos (show 4 * t - 2 ≤ 0 by linarith)]

theorem stretchRadius_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : stretchRadius t = (1 - t)⁻¹ := by
  simp [stretchRadius, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 2 by linarith)]

private theorem lt_inv_one_sub {t : ℝ} (ht : t < 1) : t < (1 - t)⁻¹ := by
  rw [inv_eq_one_div, lt_div_iff₀ (sub_pos.2 ht)]
  nlinarith [sq_nonneg (t - 1 / 2)]

theorem self_le_stretchRadius {t : ℝ} (ht : t < 1) : t ≤ stretchRadius t :=
  le_add_of_nonneg_right
    (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (lt_inv_one_sub ht).le))

theorem contDiffAt_stretchRadius {t : ℝ} (ht : t < 1) : ContDiffAt ℝ ∞ stretchRadius t :=
  contDiffAt_id.add (((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt).mul
      ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contDiffAt.inv
        (sub_pos.2 ht).ne').sub contDiffAt_id))

/-- The profile has positive slope. -/
theorem exists_hasDerivAt_stretchRadius {t : ℝ} (ht : t < 1) :
    ∃ d, 0 < d ∧ HasDerivAt stretchRadius d t := by
  have h1 : (0 : ℝ) < 1 - t := sub_pos.2 ht
  have hT : HasDerivAt (fun s => Real.smoothTransition (4 * s - 2))
      (deriv Real.smoothTransition (4 * t - 2) * 4) t :=
    (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul 4).sub_const 2 |>.congr_deriv (mul_one 4))
  have hI : HasDerivAt (fun s : ℝ => (1 - s)⁻¹ - s) (((1 - t) ^ 2)⁻¹ - 1) t := by
    have := (((hasDerivAt_id t).const_sub 1).inv h1.ne').sub (hasDerivAt_id t)
    refine this.congr_deriv ?_
    simp
  refine ⟨_, ?_, (hasDerivAt_id t).add (hT.mul hI)⟩
  have hd := Real.smoothTransition.monotone.deriv_nonneg (x := 4 * t - 2)
  have hT0 := Real.smoothTransition.nonneg (4 * t - 2)
  have hT1 := Real.smoothTransition.le_one (4 * t - 2)
  have hI0 := lt_inv_one_sub ht
  have hsq : 0 < ((1 - t) ^ 2)⁻¹ := by positivity
  rcases hT1.lt_or_eq with h | h
  · nlinarith [mul_nonneg (mul_nonneg hd (show (0 : ℝ) ≤ 4 by norm_num)) (sub_pos.2 hI0).le,
      mul_nonneg hT0 hsq.le]
  · rw [h]
    nlinarith [mul_nonneg (mul_nonneg hd (show (0 : ℝ) ≤ 4 by norm_num)) (sub_pos.2 hI0).le]

theorem strictMonoOn_stretchRadius : StrictMonoOn stretchRadius (Iio 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio 1)
    (fun t ht => (contDiffAt_stretchRadius ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Iio] at ht
  obtain ⟨d, hd, hdt⟩ := exists_hasDerivAt_stretchRadius ht
  rwa [hdt.deriv]

theorem stretchRadius_pos {t : ℝ} (h0 : 0 < t) (ht : t < 1) : 0 < stretchRadius t :=
  h0.trans_le (self_le_stretchRadius ht)

/-- Every non-negative radius is reached. -/
theorem exists_stretchRadius_eq {r : ℝ} (hr : 0 ≤ r) : ∃ t ∈ Ico (0 : ℝ) 1,
    stretchRadius t = r := by
  set t₁ : ℝ := 1 - 1 / (r + 4) with ht₁
  have hr4 : 0 < r + 4 := by linarith
  have h4 : 1 / (r + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ht₁' : t₁ < 1 := by
    have : 0 < 1 / (r + 4) := by positivity
    linarith
  have he : stretchRadius t₁ = r + 4 := by
    rw [stretchRadius_of_ge (by linarith)]
    simp [t₁]
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ t₁ by linarith)
    (fun t ht => (contDiffAt_stretchRadius (ht.2.trans_lt ht₁')).continuousAt.continuousWithinAt)
    (show r ∈ Icc (stretchRadius 0) (stretchRadius t₁) by
      rw [he, stretchRadius_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      exact ⟨hr, by linarith⟩)
  exact ⟨t, ⟨ht.1, ht.2.trans_lt ht₁'⟩, htr⟩

variable {n : ℕ}

/-- The open unit ball stretched radially onto space. -/
def ballStretch (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (stretchRadius ‖v‖ / ‖v‖) • v

theorem ballStretch_smul {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ballStretch (t • u) = stretchRadius t • u := by
  rw [ballStretch, norm_smul, hu, Real.norm_of_nonneg ht, mul_one, smul_smul]
  rcases ht.eq_or_lt with rfl | ht
  · simp [stretchRadius_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  · rw [div_mul_cancel₀ _ ht.ne']

theorem ballStretch_of_norm_le {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ ≤ 1 / 2) : ballStretch v = v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp [ballStretch]
  · rw [ballStretch, stretchRadius_of_le hv, div_self (norm_ne_zero_iff.2 h), one_smul]

theorem norm_ballStretch {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ < 1) : ‖ballStretch v‖ = stretchRadius ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | h
  · simp [ballStretch, stretchRadius_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  · have h' := norm_pos_iff.2 h
    rw [ballStretch, norm_smul, Real.norm_of_nonneg (div_nonneg (stretchRadius_pos h' hv).le h'.le),
      div_mul_cancel₀ _ h'.ne']

theorem contDiffAt_ballStretch {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ < 1) : ContDiffAt ℝ ∞ ballStretch v := by
  rcases eq_or_ne v 0 with rfl | h
  · exact contDiffAt_id.congr_of_eventuallyEq (eventually_of_mem
      (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (show (0 : ℝ) < 1 / 2 by norm_num))
      fun w hw => ballStretch_of_norm_le (mem_ball_zero_iff.1 hw).le)
  · exact ((((contDiffAt_stretchRadius hv).comp v (contDiffAt_norm ℝ h)).div (contDiffAt_norm ℝ h)
      (norm_ne_zero_iff.2 h))).smul contDiffAt_id

theorem injOn_ballStretch : InjOn (ballStretch (n := n)) (ball 0 1) := by
  intro v hv w hw e
  rw [mem_ball_zero_iff] at hv hw
  have hn : ‖v‖ = ‖w‖ := strictMonoOn_stretchRadius.injOn hv hw
    (by rw [← norm_ballStretch hv, ← norm_ballStretch hw, e])
  rcases eq_or_ne v 0 with rfl | h
  · simp only [norm_zero] at hn
    exact (norm_eq_zero.1 hn.symm).symm
  · rw [ballStretch, ballStretch, hn] at e
    exact smul_right_injective (EuclideanSpace ℝ (Fin n))
      (div_pos (stretchRadius_pos (hn ▸ norm_pos_iff.2 h) hw)
      (hn ▸ norm_pos_iff.2 h)).ne' e

theorem surjOn_ballStretch : SurjOn (ballStretch (n := n)) (ball 0 1) univ := fun w _ => by
  rcases eq_or_ne w 0 with rfl | h
  · exact ⟨0, by simp, by simp [ballStretch]⟩
  · have hw := norm_pos_iff.2 h
    have hu : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, hw.ne']
    obtain ⟨t, ht, htw⟩ := exists_stretchRadius_eq (norm_nonneg w)
    refine ⟨t • ‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, hu, Real.norm_of_nonneg ht.1, mul_one]
      exact ht.2
    · rw [ballStretch_smul hu ht.1, htw, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]

/-- The differential of the stretch is invertible. -/
theorem bijective_fderiv_ballStretch {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 1) :
    Bijective (fderiv ℝ (ballStretch (n := n)) v) := by
  rcases eq_or_ne v 0 with rfl | h
  · have : ballStretch (n := n) =ᶠ[𝓝 0] id := eventually_of_mem
      (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (show (0 : ℝ) < 1 / 2 by norm_num))
      fun w hw => ballStretch_of_norm_le (mem_ball_zero_iff.1 hw).le
    rw [this.fderiv_eq, fderiv_id]
    exact bijective_id
  have h' := norm_pos_iff.2 h
  set c : (EuclideanSpace ℝ (Fin n)) → ℝ := fun w => stretchRadius ‖w‖ / ‖w‖ with hc
  have hcd : DifferentiableAt ℝ c v :=
    (((contDiffAt_stretchRadius hv).comp v (contDiffAt_norm ℝ h)).div (contDiffAt_norm ℝ h)
      (norm_ne_zero_iff.2 h)).differentiableAt (by simp)
  have hF : HasFDerivAt (ballStretch (n := n))
      (c v • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + (fderiv ℝ c v).smulRight v) v :=
    hcd.hasFDerivAt.smul (hasFDerivAt_id v)
  rw [hF.fderiv]
  set L := c v • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ
    (Fin n)) + (fderiv ℝ c v).smulRight v with hL
  have hcpos : 0 < c v := div_pos (stretchRadius_pos h' hv) h'
  -- along the radius the differential is the slope of the profile
  obtain ⟨d, hd, hdr⟩ := exists_hasDerivAt_stretchRadius hv
  set u := ‖v‖⁻¹ • v with hu
  have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, h'.ne']
  have hvu : ‖v‖ • u = v := by rw [hu, smul_smul, mul_inv_cancel₀ h'.ne', one_smul]
  have hline : HasDerivAt (fun t : ℝ => ballStretch (t • u)) (L u) ‖v‖ := by
    have := hF.comp_hasDerivAt_of_eq (x := ‖v‖) ((hasDerivAt_id ‖v‖).smul_const u) hvu.symm
    simpa [Function.comp_def] using this
  have hLu : L u = d • u := hline.unique ((hdr.smul_const u).congr_of_eventuallyEq
    (eventually_of_mem (lt_mem_nhds h') fun t ht => ballStretch_smul hu1 (le_of_lt ht)))
  have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
    have e : c v • w + fderiv ℝ c v w • v = 0 := by simpa [hL] using hw
    have hwv : w = (-(fderiv ℝ c v w) * ‖v‖ / c v) • u := by
      have : c v • w = -(fderiv ℝ c v w) • v := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left e
      rw [div_eq_inv_mul, ← smul_smul, ← smul_smul, hvu, ← this, smul_smul,
        inv_mul_cancel₀ hcpos.ne', one_smul]
    rw [hwv, map_smul, hLu, smul_smul] at hw
    rcases smul_eq_zero.1 hw with h0 | h0
    · rw [hwv, (mul_eq_zero.1 h0).resolve_right hd.ne', zero_smul]
    · rw [h0, norm_zero] at hu1
      exact absurd hu1 one_ne_zero.symm
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- The stretch is a local diffeomorphism of the ball. -/
theorem isLocalDiffeomorphAt_ballStretch {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 1) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ ballStretch v :=
  isLocalDiffeomorphAt_of_injOn isOpen_ball
    (fun w hw => (contDiffAt_ballStretch (mem_ball_zero_iff.1 hw)).contMDiffAt.contMDiffWithinAt)
    injOn_ballStretch
    (fun w hw => by
      rw [mfderiv_eq_fderiv]
      exact bijective_fderiv_ballStretch (mem_ball_zero_iff.1 hw))
    (mem_ball_zero_iff.2 hv)

/-- Space shrunk radially into the open unit ball: the inverse of the stretch. -/
def ballShrink (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  invFunOn ballStretch (ball 0 1) w

theorem norm_ballShrink_lt (w : EuclideanSpace ℝ (Fin n)) : ‖ballShrink w‖ < 1 :=
  mem_ball_zero_iff.1 (invFunOn_mem (surjOn_ballStretch (mem_univ w)))

theorem ballStretch_ballShrink (w : EuclideanSpace ℝ (Fin n)) : ballStretch (ballShrink w) = w :=
  invFunOn_eq (surjOn_ballStretch (mem_univ w))

theorem ballShrink_ballStretch {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ < 1) : ballShrink (ballStretch v) = v :=
  injOn_ballStretch.leftInvOn_invFunOn (mem_ball_zero_iff.2 hv)

theorem ballShrink_injective : Injective (ballShrink (n := n)) := fun a b e => by
  rw [← ballStretch_ballShrink a, e, ballStretch_ballShrink]

theorem ballShrink_of_norm_le {w : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ ≤ 1 / 2) : ballShrink w = w := by
  conv_lhs => rw [← ballStretch_of_norm_le hw]
  exact ballShrink_ballStretch (by linarith)

/-- The inverse is a local diffeomorphism. -/
theorem isLocalDiffeomorph_ballShrink : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (ballShrink (n := n)) := by
  intro w
  obtain ⟨Φ, hΦ, he⟩ := isLocalDiffeomorphAt_ballStretch (norm_ballShrink_lt w)
  have hw : Φ (ballShrink w) = w := (he hΦ).symm.trans (ballStretch_ballShrink w)
  have hwt : w ∈ Φ.target := hw ▸ Φ.map_source hΦ
  have hws : Φ.symm w = ballShrink w := by
    conv_lhs => rw [← hw]
    exact Φ.left_inv hΦ
  have hev : ballShrink =ᶠ[𝓝 w] Φ.symm := by
    have hc : ContinuousAt Φ.symm w :=
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hwt)).continuousAt
    filter_upwards [Φ.open_target.mem_nhds hwt, hc.preimage_mem_nhds (isOpen_ball.mem_nhds
      (show Φ.symm w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 by
        rw [hws, mem_ball_zero_iff]; exact norm_ballShrink_lt w))] with x hx hxb
    have hsx : ballStretch (Φ.symm x) = x := (he (Φ.map_target hx)).trans (Φ.right_inv hx)
    conv_lhs => rw [← hsx]
    exact ballShrink_ballStretch (mem_ball_zero_iff.1 hxb)
  exact IsLocalDiffeomorphAt.congr_of_eventuallyEq ⟨Φ.symm, hwt, fun _ _ => rfl⟩ hev

end Canon

end
