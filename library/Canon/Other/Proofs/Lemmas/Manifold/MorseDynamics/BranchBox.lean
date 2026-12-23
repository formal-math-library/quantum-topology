import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bending one branch of a saddle of index one

In coordinates in which the field is linear with rate `-1` on the first axis and `1` on the others,
a correction supported in a thin box around a piece of that axis makes a given nearby point flow
onto the axis.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.MorseDynamics

variable {n : ℕ}

/-- The linear field of index one. -/
def saddleField (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  y - (2 * y 0) • EuclideanSpace.single 0 1

/-- The part of a vector off the first axis. -/
def perp (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  y - y 0 • EuclideanSpace.single 0 1

/-- A thin box around a piece of the axis on the side of the sign `s`. -/
def box (s x₀ x₁ δ : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | s * y 0 ∈ Icc x₀ x₁ ∧ ‖perp y‖ ≤ δ}

/-- The transition along the axis. -/
def ramp (x₀ x₁ x : ℝ) : ℝ := Real.smoothTransition ((x - x₀) / (x₁ - x₀))

/-- The correction that bends the branch towards the offset `b`, cut off at distance `δ`. -/
def pushField (s x₀ x₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) (b : EuclideanSpace ℝ (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (-deriv (ramp x₀ x₁) (s * y 0) *
    (⟨δ / 2, δ, by linarith, by linarith⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))))
      (perp y)) • b

/-- The bent branch through the point at parameter `x₂` on the side `s` with offset `b / x₂`. -/
def pushCurve (s x₀ x₁ x₂ : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (s * (x₂ * Real.exp (-t))) • EuclideanSpace.single 0 1 +
    (ramp x₀ x₁ (x₂ * Real.exp (-t)) / (x₂ * Real.exp (-t))) • b

variable {s x₀ x₁ x₂ δ : ℝ} {b : EuclideanSpace ℝ (Fin (n + 1))}

/-- The first coordinate of the part off the axis is zero. -/
theorem perp_apply_zero (y : EuclideanSpace ℝ (Fin (n + 1))) : perp y 0 = 0 := by simp [perp]

/-- A vector is its axial part plus the part off the axis. -/
theorem smul_single_add_perp (y : EuclideanSpace ℝ (Fin (n + 1))) :
    y 0 • EuclideanSpace.single 0 1 + perp y = y :=
  add_sub_cancel _ _

/-- The ramp is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ (ramp x₀ x₁) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The ramp vanishes below. -/
theorem ramp_eq_zero (h : x₀ < x₁) {x : ℝ} (hx : x ≤ x₀) : ramp x₀ x₁ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The ramp is one above. -/
theorem ramp_eq_one (h : x₀ < x₁) {x : ℝ} (hx : x₁ ≤ x) : ramp x₀ x₁ x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

/-- The ramp lies between zero and one. -/
theorem abs_ramp_le_one (x : ℝ) : |ramp x₀ x₁ x| ≤ 1 := by
  rw [ramp, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The derivative of the ramp vanishes outside the interval. -/
theorem deriv_ramp_eq_zero (h : x₀ < x₁) {x : ℝ} (hx : x ∉ Icc x₀ x₁) :
    deriv (ramp x₀ x₁) x = 0 := by
  rcases not_and_or.1 hx with hx | hx <;> rw [not_le] at hx
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
    exact Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun z hz => ramp_eq_zero h hz.le
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
    exact Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun z hz => ramp_eq_one h hz.le

/-- The correction vanishes off the box. -/
theorem pushField_eq_zero (h : x₀ < x₁) (hδ : 0 < δ) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∉ box s x₀ x₁ δ) :
    pushField s x₀ x₁ hδ b y = 0 := by
  rw [pushField]
  by_cases hI : s * y 0 ∈ Icc x₀ x₁
  · rw [ContDiffBump.zero_of_le_dist, mul_zero, zero_smul]
    rw [dist_zero_right]
    exact (not_le.1 fun h' => hy ⟨hI, h'⟩).le
  · rw [deriv_ramp_eq_zero h hI, neg_zero, zero_mul, zero_smul]

/-- The box is compact. -/
theorem isCompact_box (hs : |s| = 1) :
    IsCompact (box s x₀ x₁ δ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc : Continuous fun y : EuclideanSpace ℝ (Fin (n + 1)) => ‖perp y‖ := by
      unfold perp; fun_prop
    exact (isClosed_Icc.preimage (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
        s * y 0)).inter
      (isClosed_le hc continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (n + 1))))
      (r := |x₀| + |x₁| + δ)).subset
      fun y hy => mem_closedBall_zero_iff.2 ?_
    rw [← smul_single_add_perp y]
    refine (norm_add_le _ _).trans (add_le_add ?_ hy.2)
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      ← one_mul |y 0|, ← hs, ← abs_mul]
    exact abs_le.2 ⟨by linarith [hy.1.1, neg_abs_le x₀, abs_nonneg x₁],
      by linarith [hy.1.2, le_abs_self x₁, abs_nonneg x₀]⟩

/-- The correction is smooth. -/
theorem contDiff_pushField (hδ : 0 < δ) : ContDiff ℝ ∞ (pushField s x₀ x₁ hδ b) := by
  have hd : ContDiff ℝ ∞ (deriv (ramp x₀ x₁)) := (contDiff_infty_iff_deriv.1 contDiff_ramp).2
  have hp : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0 := contDiff_euclidean.1
    contDiff_id 0
  refine ((hd.comp (contDiff_const.mul hp)).neg.mul ((ContDiffBump.contDiff _).comp ?_)).smul
    contDiff_const
  exact contDiff_id.sub (hp.smul contDiff_const)

/-- The correction is bounded by a multiple of the offset. -/
theorem exists_norm_pushField_le (h : x₀ < x₁) :
    ∃ C, ∀ (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (b y : EuclideanSpace ℝ (Fin (n + 1))),
      ‖pushField s x₀ x₁ hδ b y‖ ≤ C * ‖b‖ := by
  have hd : Continuous (deriv (ramp x₀ x₁)) :=
    (contDiff_ramp (x₀ := x₀) (x₁ := x₁)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc x₀ x₁) hd.continuousOn
  refine ⟨max C 0, fun s δ hδ b y => ?_⟩
  rw [pushField, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (ContDiffBump.nonneg _)]
  gcongr
  refine (mul_le_of_le_one_right (abs_nonneg _) (ContDiffBump.le_one _)).trans ?_
  by_cases hI : s * y 0 ∈ Icc x₀ x₁
  · exact (Real.norm_eq_abs _ ▸ hC _ hI).trans (le_max_left _ _)
  · rw [deriv_ramp_eq_zero h hI, abs_zero]
    exact le_max_right _ _

/-- The part of the bent branch off the axis. -/
theorem perp_pushCurve (hb : b 0 = 0) (t : ℝ) :
    perp (pushCurve s x₀ x₁ x₂ b t) =
      (ramp x₀ x₁ (x₂ * Real.exp (-t)) / (x₂ * Real.exp (-t))) • b := by
  simp [perp, pushCurve, hb]

/-- The axial coordinate of the bent branch. -/
theorem pushCurve_apply_zero (hb : b 0 = 0) (t : ℝ) :
    pushCurve s x₀ x₁ x₂ b t 0 = s * (x₂ * Real.exp (-t)) := by
  simp [pushCurve, hb]

/-- The bent branch follows the corrected field where the cut-off is one. -/
theorem hasDerivAt_pushCurve (hs : s * s = 1) (hb : b 0 = 0) (hx₂ : 0 < x₂) (hδ : 0 < δ) {t : ℝ}
    (hcut : x₂ * Real.exp (-t) ∈ Icc x₀ x₁ → ‖perp (pushCurve s x₀ x₁ x₂ b t)‖ ≤ δ / 2)
    (h : x₀ < x₁) :
    HasDerivAt (pushCurve s x₀ x₁ x₂ b)
      (saddleField (pushCurve s x₀ x₁ x₂ b t) + pushField s x₀ x₁ hδ b (pushCurve s x₀ x₁ x₂ b t))
      t := by
  set x := x₂ * Real.exp (-t) with hx
  have hx0 : 0 < x := mul_pos hx₂ (Real.exp_pos _)
  have hxd : HasDerivAt (fun u => x₂ * Real.exp (-u)) (-x) t := by
    simpa [hx] using ((hasDerivAt_neg t).exp).const_mul x₂
  have hr : HasDerivAt (ramp x₀ x₁) (deriv (ramp x₀ x₁) x) x :=
    ((contDiff_ramp).differentiable (by simp) x).hasDerivAt
  have hd := ((hxd.const_mul s).smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))).add
    (((hr.comp t hxd).div hxd hx0.ne').smul_const b)
  have hp : pushField s x₀ x₁ hδ b (pushCurve s x₀ x₁ x₂ b t) = (-deriv (ramp x₀ x₁) x) • b := by
    have hsx : s * pushCurve s x₀ x₁ x₂ b t 0 = x := by
      rw [pushCurve_apply_zero hb, ← mul_assoc, hs, one_mul]
    rw [pushField, hsx]
    by_cases hI : x ∈ Icc x₀ x₁
    · rw [ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_zero_iff.2 (hcut hI)), mul_one]
    · rw [deriv_ramp_eq_zero h hI, neg_zero, zero_mul]
  refine hd.congr_deriv ?_
  rw [hp, saddleField, pushCurve_apply_zero hb]
  simp only [pushCurve, ← hx, Function.comp_apply]
  match_scalars <;> field_simp <;> ring

end Canon.MorseDynamics
