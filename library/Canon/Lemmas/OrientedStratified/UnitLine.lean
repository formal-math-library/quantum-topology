/-
The change of coordinate that absorbs a cylinder into a collar.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Absorbing a cylinder into a collar

A cylinder glued to a collar of the half line is a half line with coordinate `L`: the cylinder is
`L ∈ [0, 1]`, and the point `t` of the collar is at `L = (1 + exp t) / 2`. The germ of the collar
of the cylinder at `L = 0` is `t = -log (1 - 2 L)`.

* `OrientedStratified.UnitLine.line`: a diffeomorphism of the line that is `-log (1 - 2 L)` for
  small `L` and `log (2 L - 1)` for large `L`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace OrientedStratified.UnitLine

/-- The step from `1 / (1 - 2 L)` to `2 + L`. -/
def low (L : ℝ) : ℝ :=
  (1 - Real.smoothTransition (8 * L - 1)) * (1 - 2 * L)⁻¹ +
    Real.smoothTransition (8 * L - 1) * (2 + L)

/-- The step from `2 + L` to `2 L - 1`. -/
def high (L : ℝ) : ℝ :=
  (1 - Real.smoothTransition (L - 3)) * (2 + L) + Real.smoothTransition (L - 3) * (2 * L - 1)

/-- The two steps joined; its logarithm is the change of coordinate. -/
def profile (L : ℝ) : ℝ := if L ≤ 3 / 8 then low L else high L

theorem high_eq_mid {L : ℝ} (h : L ≤ 3) : high L = 2 + L := by
  simp [high, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

theorem low_eq_mid {L : ℝ} (h : 1 / 4 ≤ L) : low L = 2 + L := by
  simp [low, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 8 * L - 1 by linarith)]

theorem profile_of_le {L : ℝ} (h : L ≤ 1 / 8) : profile L = (1 - 2 * L)⁻¹ := by
  rw [profile, if_pos (by linarith)]
  simp [low, Real.smoothTransition.zero_of_nonpos (show 8 * L - 1 ≤ 0 by linarith)]

theorem profile_of_ge {L : ℝ} (h : 4 ≤ L) : profile L = 2 * L - 1 := by
  rw [profile, if_neg (by linarith)]
  simp [high, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ L - 3 by linarith)]

theorem profile_eventuallyEq_low {L : ℝ} (h : L < 1 / 2) : profile =ᶠ[𝓝 L] low := by
  filter_upwards [Iio_mem_nhds h] with x hx
  by_cases hx' : x ≤ 3 / 8
  · exact if_pos hx'
  · rw [profile, if_neg hx', low_eq_mid (by linarith [not_le.1 hx']),
      high_eq_mid (by linarith [mem_Iio.1 hx])]

theorem profile_eventuallyEq_high {L : ℝ} (h : 3 / 8 < L) : profile =ᶠ[𝓝 L] high := by
  filter_upwards [Ioi_mem_nhds h] with x hx
  exact if_neg (not_le.2 hx)

theorem hasDerivAt_inv_sub {L : ℝ} (h : L < 1 / 2) :
    HasDerivAt (fun x : ℝ => (1 - 2 * x)⁻¹) (2 / (1 - 2 * L) ^ 2) L := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) L := by
    simpa using ((hasDerivAt_id L).const_mul 2).const_sub 1
  simpa [Pi.inv_def, neg_neg] using h1.fun_inv (by linarith)

theorem contDiffAt_low {L : ℝ} (h : L < 1 / 2) : ContDiffAt ℝ ∞ low L := by
  have hs : ContDiffAt ℝ ∞ (fun x : ℝ => Real.smoothTransition (8 * x - 1)) L :=
    Real.smoothTransition.contDiff.contDiffAt.comp L (by fun_prop)
  exact ((contDiffAt_const.sub hs).mul ((contDiffAt_const.sub (contDiffAt_const.mul
    contDiffAt_id)).inv (by simp; linarith))).add (hs.mul (contDiffAt_const.add contDiffAt_id))

theorem contDiff_high : ContDiff ℝ ∞ high := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (x - 3)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact ((contDiff_const.sub hs).mul (contDiff_const.add contDiff_id)).add
    (hs.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem deriv_low_pos {L : ℝ} (h : L < 1 / 2) : 0 < deriv low L := by
  obtain ⟨c, hc, hc0⟩ : ∃ c, HasDerivAt (fun x : ℝ => Real.smoothTransition (8 * x - 1)) c L ∧
      0 ≤ c := by
    have hd : DifferentiableAt ℝ (fun x : ℝ => Real.smoothTransition (8 * x - 1)) L :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.comp L
        (by fun_prop)
    exact ⟨_, hd.hasDerivAt, (Real.smoothTransition.monotone.comp
      fun a b hab => by linarith).deriv_nonneg⟩
  have hm : HasDerivAt (fun x : ℝ => 2 + x) 1 L := by simpa using (hasDerivAt_id L).const_add 2
  have hd : HasDerivAt low (-c * (1 - 2 * L)⁻¹ +
      (1 - Real.smoothTransition (8 * L - 1)) * (2 / (1 - 2 * L) ^ 2) +
      (c * (2 + L) + Real.smoothTransition (8 * L - 1) * 1)) L :=
    ((hc.const_sub 1).mul (hasDerivAt_inv_sub h)).add (hc.mul hm)
  rw [hd.deriv]
  set χ := Real.smoothTransition (8 * L - 1) with hχ
  have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
  have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
  have hpos : 0 < 1 - 2 * L := by linarith
  have hq : 0 < 2 / (1 - 2 * L) ^ 2 := by positivity
  have hgain : 0 ≤ c * (2 + L - (1 - 2 * L)⁻¹) := by
    rcases hc0.lt_or_eq with hc' | hc'
    · refine mul_nonneg hc0 (sub_nonneg.2 ?_)
      -- the derivative of the transition vanishes outside `[1/8, 1/4]`
      have h8 : 1 / 8 ≤ L := by
        by_contra hlt
        refine hc'.ne' (hc.unique ((hasDerivAt_const L (0 : ℝ)).congr_of_eventuallyEq ?_))
        filter_upwards [Iio_mem_nhds (not_le.1 hlt)] with x hx
        exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hx])
      have h4 : L ≤ 1 / 4 := by
        by_contra hlt
        refine hc'.ne' (hc.unique ((hasDerivAt_const L (1 : ℝ)).congr_of_eventuallyEq ?_))
        filter_upwards [Ioi_mem_nhds (not_le.1 hlt)] with x hx
        exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hx])
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    · rw [← hc', zero_mul]
  rcases hχ1.lt_or_eq with hlt | heq
  · nlinarith [mul_pos (sub_pos.2 hlt) hq]
  · rw [heq]
    nlinarith

theorem deriv_high_pos (L : ℝ) : 0 < deriv high L := by
  obtain ⟨c, hc, hc0⟩ : ∃ c, HasDerivAt (fun x : ℝ => Real.smoothTransition (x - 3)) c L ∧
      0 ≤ c := by
    have hd : DifferentiableAt ℝ (fun x : ℝ => Real.smoothTransition (x - 3)) L :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.comp L
        (by fun_prop)
    exact ⟨_, hd.hasDerivAt, (Real.smoothTransition.monotone.comp
      fun a b hab => by linarith).deriv_nonneg⟩
  have hm : HasDerivAt (fun x : ℝ => 2 + x) 1 L := by simpa using (hasDerivAt_id L).const_add 2
  have hh : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 L := by
    simpa using ((hasDerivAt_id L).const_mul 2).sub_const 1
  have hd : HasDerivAt high (-c * (2 + L) + (1 - Real.smoothTransition (L - 3)) * 1 +
      (c * (2 * L - 1) + Real.smoothTransition (L - 3) * 2)) L :=
    ((hc.const_sub 1).mul hm).add (hc.mul hh)
  rw [hd.deriv]
  have hgain : 0 ≤ c * (L - 3) := by
    rcases hc0.lt_or_eq with hc' | hc'
    · refine mul_nonneg hc0 (sub_nonneg.2 ?_)
      by_contra hlt
      refine hc'.ne' (hc.unique ((hasDerivAt_const L (0 : ℝ)).congr_of_eventuallyEq ?_))
      filter_upwards [Iio_mem_nhds (not_le.1 hlt)] with x hx
      exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hx])
    · rw [← hc', zero_mul]
  nlinarith [Real.smoothTransition.nonneg (L - 3)]

theorem profile_pos (L : ℝ) : 0 < profile L := by
  by_cases h : L ≤ 3 / 8
  · rw [profile, if_pos h, low]
    have h1 : 0 < (1 - 2 * L)⁻¹ := inv_pos.2 (by linarith)
    by_cases h' : L ≤ 1 / 8
    · rw [Real.smoothTransition.zero_of_nonpos (show 8 * L - 1 ≤ 0 by linarith)]
      simpa using h1
    · rcases (Real.smoothTransition.le_one (8 * L - 1)).lt_or_eq with h2 | h2
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h2) h1)
          (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [not_le.1 h']))
      · rw [h2]
        linarith [not_le.1 h']
  · rw [profile, if_neg h, high]
    rcases le_total L 3 with h' | h'
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h')]
      linarith [not_le.1 h]
    · nlinarith [Real.smoothTransition.nonneg (L - 3), Real.smoothTransition.le_one (L - 3)]

theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  refine contDiff_iff_contDiffAt.2 fun L => ?_
  rcases le_or_gt L (3 / 8) with h | h
  · exact (contDiffAt_low (by linarith)).congr_of_eventuallyEq
      (profile_eventuallyEq_low (by linarith))
  · exact contDiff_high.contDiffAt.congr_of_eventuallyEq (profile_eventuallyEq_high h)

theorem deriv_profile_pos (L : ℝ) : 0 < deriv profile L := by
  rcases le_or_gt L (3 / 8) with h | h
  · rw [(profile_eventuallyEq_low (show L < 1 / 2 by linarith)).deriv_eq]
    exact deriv_low_pos (by linarith)
  · rw [(profile_eventuallyEq_high h).deriv_eq]
    exact deriv_high_pos L

theorem strictMono_log_profile : StrictMono fun L => Real.log (profile L) := by
  refine fun a b h => Real.log_lt_log (profile_pos a) ?_
  exact strictMono_of_deriv_pos deriv_profile_pos h

theorem surjective_log_profile : Function.Surjective fun L => Real.log (profile L) := by
  intro t
  have hcont : Continuous fun L => Real.log (profile L) :=
    contDiff_profile.continuous.log fun L => (profile_pos L).ne'
  refine hcont.surjective ?_ ?_ t
  · refine Real.tendsto_log_atTop.comp ((tendsto_atTop_mono' _
      ((eventually_ge_atTop 4).mono fun L hL => ?_)) tendsto_id)
    show id L ≤ profile L
    rw [profile_of_ge hL, id]
    linarith
  · refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall fun L => profile_pos L⟩)
    have h : Tendsto (fun L : ℝ => (1 - 2 * L)⁻¹) atBot (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' _
        ((eventually_le_atBot 0).mono fun L hL => ?_) tendsto_neg_atBot_atTop)
      show -L ≤ 1 - 2 * L
      linarith
    exact h.congr' ((eventually_le_atBot (1 / 8)).mono fun L hL => (profile_of_le hL).symm)

/-- The change of coordinate `L ↦ log (profile L)`. -/
def line : OpenPartialHomeomorph ℝ ℝ :=
  (StrictMono.orderIsoOfSurjective _ strictMono_log_profile
    surjective_log_profile).toHomeomorph.toOpenPartialHomeomorph

theorem line_apply (L : ℝ) : line L = Real.log (profile L) := rfl

theorem line_source : line.source = univ := rfl

theorem line_target : line.target = univ := rfl

theorem contDiff_line : ContDiff ℝ ∞ line :=
  contDiff_profile.log fun L => (profile_pos L).ne'

theorem deriv_line_pos (L : ℝ) : 0 < deriv line L := by
  show 0 < deriv (fun L => Real.log (profile L)) L
  rw [((contDiff_profile.differentiable (by simp)).differentiableAt.hasDerivAt.log
    (profile_pos L).ne').deriv]
  exact div_pos (deriv_profile_pos L) (profile_pos L)

theorem contDiffOn_line_symm : ContDiffOn ℝ ∞ line.symm line.target := fun t _ =>
  (line.contDiffAt_symm_deriv (deriv_line_pos _).ne' (mem_univ t)
    (contDiff_line.differentiable (by simp)).differentiableAt.hasDerivAt
    contDiff_line.contDiffAt).contDiffWithinAt

theorem line_of_le {L : ℝ} (h : L ≤ 1 / 8) : line L = -Real.log (1 - 2 * L) := by
  rw [line_apply, profile_of_le h, Real.log_inv]

theorem line_of_ge {L : ℝ} (h : 4 ≤ L) : line L = Real.log (2 * L - 1) := by
  rw [line_apply, profile_of_ge h]

theorem line_zero : line (0 : ℝ) = 0 := by rw [line_of_le (by norm_num)]; simp

theorem line_pos_iff (L : ℝ) : 0 < line L ↔ 0 < L := by
  conv_lhs => rw [← line_zero]
  exact strictMono_log_profile.lt_iff_lt

theorem line_eq_zero_iff (L : ℝ) : L = 0 ↔ line L = 0 := by
  refine ⟨fun h => h ▸ line_zero, fun h => ?_⟩
  exact strictMono_log_profile.injective (h.trans line_zero.symm)

end OrientedStratified.UnitLine

end
