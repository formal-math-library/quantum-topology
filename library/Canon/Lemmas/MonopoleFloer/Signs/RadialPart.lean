/-
The direction normal to the boundary for the operators of reducible trajectories.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointObstruction
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.BlownUp.TangentFlow
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate
import Canon.Lemmas.MonopoleFloer.Signs.PathOperator
import Canon.Lemmas.FurtherNotions.MongeAmpere.Weights
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeDefect
import Canon.MonopoleFloer.Orientation

/-!
# The radial part along trajectories in the boundary

The operator which orients a trajectory acts on paths of triples.  Along a trajectory in the
boundary of the blow-up the part of these paths normal to the boundary solves a scalar equation
`τ' + Λ τ = g`, where `Λ` is the rate.  So solutions stay in the boundary, except from a boundary
unstable to a boundary stable class, where there is one more.  From a boundary stable to a boundary
unstable class the equation is obstructed by a vector normal to the boundary.

## Main results

* `MonopoleFloer.hasDerivAt_radialPart`: the scalar equation.
* `MonopoleFloer.toTangent_radial_eq_zero`, `MonopoleFloer.exists_normal_solution`: the solutions.
* `MonopoleFloer.eq_zero_of_pathOperator_add_obstructing`,
  `MonopoleFloer.exists_linearisedFlow_add_obstructing`: the obstruction.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FurtherNotions.MongeAmpere (contDiff_integral)

noncomputable section

namespace MonopoleFloer

/-- **Late**, functions whose derivative has a negative limit decrease at a positive rate. -/
private theorem exists_le_sub_mul {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {r : ℝ}
    (hr : r < 0) (h : Tendsto f' atTop (𝓝 r)) : ∃ m > 0, ∃ C : ℝ, ∀ t ≥ 0, f t ≤ C - m * t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually_le_const (show r < r / 2 by linarith))
  have hg (t : ℝ) : HasDerivAt (fun t => f t - r / 2 * t) (f' t - r / 2) t :=
    ((hf t).sub ((hasDerivAt_id t).const_mul (r / 2))).congr_deriv (by rw [mul_one])
  have hc : Continuous fun t => f t - r / 2 * t := continuous_iff_continuousAt.2 fun t =>
    (hg t).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := |T|)).exists_bound_of_continuousOn hc.continuousOn
  have hm : AntitoneOn (fun t => f t - r / 2 * t) (Ici |T|) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(hg t).deriv, sub_nonpos]
        exact hT t ((le_abs_self T).trans (interior_subset ht))
  refine ⟨-(r / 2), by linarith, C, fun t ht => ?_⟩
  have h0 {s : ℝ} (hs : s ∈ Icc 0 |T|) : f s - r / 2 * s ≤ C := (abs_le.1 (hC s hs)).2
  rcases le_total t |T| with h1 | h1
  · linarith [h0 ⟨ht, h1⟩]
  · have h2 : f t - r / 2 * t ≤ f |T| - r / 2 * |T| := hm self_mem_Ici h1 h1
    linarith [h0 ⟨abs_nonneg T, le_rfl⟩]

/-- **Early**, functions whose derivative has a positive limit increase at a positive rate. -/
private theorem exists_le_add_mul {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {r : ℝ}
    (hr : 0 < r) (h : Tendsto f' atBot (𝓝 r)) : ∃ m > 0, ∃ C : ℝ, ∀ t ≤ 0, f t ≤ C + m * t := by
  obtain ⟨m, hm, C, hC⟩ := exists_le_sub_mul (f := fun t => f (-t)) (f' := fun t => -f' (-t))
    (fun t => ((hf (-t)).comp t (hasDerivAt_neg t)).congr_deriv (mul_neg_one _)) (neg_lt_zero.2 hr)
    (h.comp tendsto_neg_atTop_atBot).neg
  exact ⟨m, hm, C, fun t ht => by simpa using hC (-t) (neg_nonneg.2 ht)⟩

/-- Products of slow functions and exponentials which decay tend to zero. -/
private theorem tendsto_mul_exp {l : Filter ℝ} (hl : l ≤ cocompact ℝ) {f g : ℝ → ℝ} {m C : ℝ}
    (hm : 0 < m) (hg : ∀ᶠ t in l, g t ≤ C - m * |t|)
    (hf : ∃ A, ∀ t, |f t| ≤ A * Real.exp (m / 2 * |t|)) :
    Tendsto (fun t => f t * Real.exp (g t)) l (𝓝 0) := by
  obtain ⟨A, hA⟩ := hf
  have h1 : Tendsto (fun t => Real.exp (-(m / 2) * |t|)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (((tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop_of_neg
      (neg_lt_zero.2 (half_pos hm))).mono_left hl)
  refine squeeze_zero_norm' ?_ (by simpa using h1.const_mul (A * Real.exp C))
  filter_upwards [hg] with t ht
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  refine (mul_le_mul (hA t) (Real.exp_le_exp.2 ht) (Real.exp_pos _).le
    ((abs_nonneg _).trans (hA t))).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- The equation `τ' + Λ τ = g + p χ` has a solution with compact support for one number `p`. -/
private theorem exists_solution_add_mul {Λ g χ : ℝ → ℝ} (hΛ : ContDiff ℝ ∞ Λ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : χ ≠ 0) :
    ∃ (p : ℝ) (τ : ℝ → ℝ), ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧
      ∀ t, deriv τ t + Λ t * τ t = g t + p * χ t := by
  obtain ⟨hL, hL'⟩ := contDiff_integral hΛ 0
  set L : ℝ → ℝ := fun t => ∫ x in 0..t, Λ x
  have hE : ContDiff ℝ ∞ fun t => Real.exp (L t) := Real.contDiff_exp.comp hL
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hχ1
  have hH : 0 < ∫ t, Real.exp (L t) * χ t :=
    (hE.continuous.mul hχ.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hχc.mul_left (fun t => mul_nonneg (Real.exp_pos _).le (hχ0 t))
      (mul_ne_zero (Real.exp_pos (L s)).ne' hs)
  set p := -(∫ t, Real.exp (L t) * g t) / ∫ t, Real.exp (L t) * χ t with hp
  set f : ℝ → ℝ := fun t => Real.exp (L t) * g t + p * (Real.exp (L t) * χ t)
  have hf : ContDiff ℝ ∞ f := (hE.mul hg).add (contDiff_const.mul (hE.mul hχ))
  have i1 : Integrable fun t => Real.exp (L t) * g t :=
    (hE.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have i2 : Integrable fun t => Real.exp (L t) * χ t :=
    (hE.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hχc.mul_left
  have hf0 : ∫ t, f t = 0 := (integral_add i1 (i2.const_mul p)).trans (by
    rw [integral_const_mul, hp, div_mul_cancel₀ _ hH.ne', add_neg_cancel])
  have hfc : HasCompactSupport f := hgc.mul_left.add hχc.mul_left.mul_left
  obtain ⟨S, hS⟩ := hfc.isBounded.subset_ball 0
  have h0 {t : ℝ} (ht : S ≤ |t|) : f t = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hS h
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at this
    exact this.not_ge ht
  obtain ⟨hK, hK'⟩ := contDiff_integral hf (-S)
  set K : ℝ → ℝ := fun t => ∫ x in (-S)..t, f x
  have hK0 (t : ℝ) (ht : S < |t|) : K t = 0 := by
    rcases lt_abs.1 ht with h1 | h1
    · refine (intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_).trans hf0
      have h2 := lt_of_not_ge (mt h0 hx)
      exact ⟨(abs_lt.1 h2).1, (abs_lt.1 h2).2.le.trans h1.le⟩
    · refine (intervalIntegral.integral_congr fun x hx => h0 ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_ge (by linarith)] at hx
      linarith [neg_abs_le x, hx.2]
  refine ⟨p, fun t => Real.exp (-L t) * K t, (Real.contDiff_exp.comp hL.neg).mul hK, ?_,
    fun t => ?_⟩
  · exact (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) S) fun t ht => hK0 t (by
      simpa using ht)).mul_left
  · have h1 : HasDerivAt (fun t => Real.exp (-L t) * K t) _ t :=
      (hL.differentiable (by simp) t).hasDerivAt.neg.exp.mul
        (hK.differentiable (by simp) t).hasDerivAt
    rw [h1.deriv, hL', hK']
    have h2 : Real.exp (-L t) * Real.exp (L t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [f, Pi.neg_apply]
    linear_combination (g t + p * χ t) * h2

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  (hr : ∀ t, (γ t).radius = 0)

include hu hu0 hq hγ hr

/-- **The radial part** of a path of triples along a trajectory in the boundary solves a scalar
equation. -/
theorem hasDerivAt_radialPart {w : ExtendedPath Y}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (w p.1).1 p.2)
    (hw' : IsSmoothFamily fun t => (w t).2) (t : ℝ) :
    HasDerivAt (fun t => (toTangent e (γ t) (w t).2).2.1)
      ((toTangent e (γ t) (pathOperator he u q γ (fun _ => 0) w t).2).2.1 -
        rate he u q (γ t) * (toTangent e (γ t) (w t).2).2.1) t := by
  have hv := isTangentAlong_of_isSmoothFamily he hγ.1 hγ.2.1 hw'
  have hL := (hv.linearisedFlow hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1).2 t
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (w t).1 := hw.comp (contMDiff_const.prodMk contMDiff_id)
  have hS : IsTangent e (γ t) (gaugeDirection (e := e) he u (γ t) (w t).1) :=
    ⟨isSmoothField_gaugeDirection he (SeibergWitten.contMDiff_direction he u hu hu0) (hγ.2.1 t).1
      hf, integral_inner_gaugeDirection _ _⟩
  have h1 := isTangent_add_smul he (hγ.2.1 t) hL hS 1
  rw [one_smul] at h1
  rw [pathOperator_apply he hγ.1 hγ.2.1 hw' hγ.2.2.1 t]
  dsimp only
  rw [toTangent_of_isTangent he (hγ.2.1 t) h1]
  refine (hv.1.2.differentiable (by simp) t).hasDerivAt.congr_deriv ?_
  have h3 : γ t = ⟨(γ t).form, 0, (γ t).spinor⟩ := BlownUp.ext rfl (hr t) rfl
  have h4 := hessian_boundary hu hu0 hq (hγ.2.1 t).1.1 (hv.2 t).1.1 (hγ.2.1 t).1.2 (hv.2 t).1.2
    (toTangent e (γ t) (w t).2).2.1
  rw [← h3] at h4
  have h5 : hessian he u q (γ t) (toTangent e (γ t) (w t).2) = _ := h4
  rw [linearisedFlow, h5]
  exact (add_sub_cancel_right _ _).symm.trans (congrArg (· - _) (add_zero _).symm)

omit [T2Space Y] hu hu0 hq hr in
/-- The spinors of a trajectory are bounded. -/
theorem IsTrajectory.exists_norm_spinor_le : ∃ C : ℝ, ∀ t y, ‖(γ t).spinor y‖ ≤ C := by
  obtain ⟨-, -, -, ⟨c, hc, h⟩, d, hd, h'⟩ := id hγ
  exact exists_norm_le_of_eventually hγ.1.1.2.continuous hc.1.1.1.2.continuous
    hd.1.1.1.2.continuous (h.2.2 [] 1 one_pos) (h'.2.2 [] 1 one_pos)

omit [T2Space Y] hu hu0 hq hγ hr in
include he in
/-- The variation held by a multiple of the spinor. -/
private theorem toTangent_smul_spinor {c : BlownUp Y} (hc : IsConfiguration e c) (s : ℝ) :
    toTangent e c (0, fun y => s • c.spinor y) = (0, s, 0) := by
  have h := toTangent_of_isTangent he hc (v := (0, s, 0))
    ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩
  simpa only [Pi.zero_apply, zero_add] using h

omit [T2Space Y] hu hu0 hq hr in
/-- The radial part of a path of triples is bounded by the path. -/
private theorem exists_abs_radialPart_le : ∃ K : ℝ, ∀ (w : ExtendedPath Y) (t B : ℝ),
    (∀ y, |(w t).1 y| + ‖(w t).2.1 y‖ + ‖(w t).2.2 y‖ ≤ B) →
      |(toTangent e (γ t) (w t).2).2.1| ≤ K * B := by
  obtain ⟨C, hC⟩ := hγ.exists_norm_spinor_le
  have : IsFiniteMeasure (frameVolume e) := SeibergWitten.isFiniteMeasure_frameVolume he
  refine ⟨|C| * (frameVolume e).real univ, fun w t B hB => ?_⟩
  have h1 (y : Y) : ‖⟪(γ t).spinor y, (w t).2.2 y⟫‖ ≤ |C| * B := (norm_inner_le_norm _ _).trans
    (mul_le_mul ((hC t y).trans (le_abs_self C)) ((le_add_of_nonneg_left (by positivity)).trans
      (hB y)) (norm_nonneg _) (abs_nonneg C))
  exact (norm_integral_le_of_norm_le_const (.of_forall h1)).trans_eq (mul_right_comm _ _ _)

/-- The rates along a trajectory in the boundary tend to those of its ends. -/
private theorem tendsto_rate_of_isRepresentedBy [ConnectedSpace Y] {l : Filter ℝ} [l.NeBot]
    [l.IsCountablyGenerated] {a : CriticalClass he u q}
    (h : ∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c) {c : BlownUp Y}
    (hc : a.IsRepresentedBy he u q c) :
    Tendsto (fun t => rate he u q (γ t)) l (𝓝 (rate he u q c)) := by
  obtain ⟨d, hd, h⟩ := h
  rw [← (hc.rate_eq hu hu0 hq hd).2]
  exact tendsto_rate hu hu0 hq (fun t => (hγ.2.1 t).1) (fun t => (hr t).ge) hd.1.1.1
    (tendsto_nhds_unique h.2.1 (by simp [hr])) h

omit [T2Space Y] hu hu0 hq hr in
/-- The radial part of a path of triples grows less than every exponential. -/
private theorem exists_abs_radialPart_le_exp {w : ExtendedPath Y} (hw : w ∈ weightedPaths Y) {η : ℝ}
    (hη : 0 < η) : ∃ A : ℝ, ∀ t, |(toTangent e (γ t) (w t).2).2.1| ≤ A * Real.exp (η * |t|) := by
  obtain ⟨K, hK⟩ := exists_abs_radialPart_le hγ
  obtain ⟨-, -, ⟨δ, hδ, C, hC⟩, h⟩ := hw
  obtain ⟨D, hD⟩ := h η hη
  refine ⟨K * (|C| + |D|), fun t => (hK w t ((|C| + |D|) * Real.exp (η * |t|)) fun y => ?_).trans_eq
    (mul_assoc _ _ _).symm⟩
  rcases le_total 0 t with ht | ht
  · refine (hC t ht y).trans (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_right
      (abs_nonneg D))) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
    nlinarith [abs_nonneg t]
  · refine (hD t ht y).trans (mul_le_mul ((le_abs_self D).trans (le_add_of_nonneg_left
      (abs_nonneg C))) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
    rw [abs_of_nonpos ht, neg_mul_comm]

/-- The radial part of a path of triples against the motion normal to the boundary. -/
private theorem hasDerivAt_radialPart_mul {L : ℝ → ℝ}
    (hL : ∀ t, HasDerivAt L (rate he u q (γ t)) t) {w : ExtendedPath Y} (hw : w ∈ weightedPaths Y)
    (t : ℝ) : HasDerivAt (fun t => (toTangent e (γ t) (w t).2).2.1 * Real.exp (L t))
      ((toTangent e (γ t) (pathOperator he u q γ (fun _ => 0) w t).2).2.1 * Real.exp (L t)) t :=
  ((hasDerivAt_radialPart hu hu0 hq hγ hr hw.1 hw.2.1 t).mul (hL t).exp).congr_deriv (by ring)

omit hr in
/-- The motion normal to the boundary along a trajectory. -/
private theorem exists_hasDerivAt_rate : ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧
    ∀ t, HasDerivAt L (rate he u q (γ t)) t := by
  obtain ⟨h, h'⟩ := contDiff_integral (contDiff_rate hu hu0 hq hγ.1) 0
  exact ⟨_, h, fun t => (h.differentiable (by simp) t).hasDerivAt.congr_deriv (congrFun h' t)⟩

/-- **Late**, the radial part of a path of triples is small against the motion normal to the
boundary near a boundary unstable end. -/
private theorem tendsto_radialPart_atTop [ConnectedSpace Y] (hb : b ∈ unstableClasses he u q)
    {L : ℝ → ℝ} (hL : ∀ t, HasDerivAt L (rate he u q (γ t)) t) {w : ExtendedPath Y}
    (hw : w ∈ weightedPaths Y) :
    Tendsto (fun t => (toTangent e (γ t) (w t).2).2.1 * Real.exp (L t)) atTop (𝓝 0) := by
  obtain ⟨c, hc, -, hc1⟩ := hb
  obtain ⟨m, hm, C, hC⟩ := exists_le_sub_mul hL hc1
    (tendsto_rate_of_isRepresentedBy hu hu0 hq hγ hr hγ.2.2.2.2 hc)
  refine tendsto_mul_exp (C := C) atTop_le_cocompact hm ?_
    (exists_abs_radialPart_le_exp hγ hw (half_pos hm))
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [abs_of_nonneg ht]
  exact hC t ht

/-- **Early**, the radial part of a path of triples is small against the motion normal to the
boundary near a boundary stable end. -/
private theorem tendsto_radialPart_atBot [ConnectedSpace Y] (ha : a ∈ stableClasses he u q)
    {L : ℝ → ℝ} (hL : ∀ t, HasDerivAt L (rate he u q (γ t)) t) {w : ExtendedPath Y}
    (hw : w ∈ weightedPaths Y) :
    Tendsto (fun t => (toTangent e (γ t) (w t).2).2.1 * Real.exp (L t)) atBot (𝓝 0) := by
  obtain ⟨c, hc, -, hc1⟩ := ha
  obtain ⟨m, hm, C, hC⟩ := exists_le_add_mul hL hc1
    (tendsto_rate_of_isRepresentedBy hu hu0 hq hγ hr hγ.2.2.2.1 hc)
  refine tendsto_mul_exp (C := C) atBot_le_cocompact hm ?_
    (exists_abs_radialPart_le_exp hγ hw (half_pos hm))
  filter_upwards [eventually_le_atBot 0] with t ht
  rw [abs_of_nonpos ht, mul_neg, sub_neg_eq_add]
  exact hC t ht

omit hγ hr in
/-- No class is both boundary stable and boundary unstable. -/
theorem notMem_unstableClasses (h : a ∈ stableClasses he u q) : a ∉ unstableClasses he u q := by
  obtain ⟨c, hc, -, h⟩ := h
  rintro ⟨c', hc', -, h'⟩
  linarith [(hc.rate_eq hu hu0 hq hc').2]

omit hγ in
/-- The ends of a trajectory in the boundary are boundary stable or boundary unstable. -/
theorem mem_stableClasses_or [ConnectedSpace Y]
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {l : Filter ℝ} [l.NeBot]
    {a : CriticalClass he u q} (h : ∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c) :
    a ∈ stableClasses he u q ∨ a ∈ unstableClasses he u q := by
  obtain ⟨c, hc, h⟩ := h
  have h0 : c.radius = 0 := tendsto_nhds_unique h.2.1 (by simp [hr])
  have h1 : c = ⟨c.form, 0, c.spinor⟩ := BlownUp.ext rfl h0 rfl
  have h2 : rate he u q c ≠ 0 := by
    have hcc := hc.1
    rw [h1] at hcc ⊢
    exact ((isNondegenerate_reducible_iff hu hu0 hq hcc).1 (hN _ hcc)).2.1
  exact h2.lt_or_gt.symm.imp (fun h => ⟨c, hc, h0, h⟩) fun h => ⟨c, hc, h0, h⟩

/-- **Solutions along a trajectory in the boundary** stay in the boundary, except from a boundary
unstable to a boundary stable class. -/
theorem toTangent_radial_eq_zero [ConnectedSpace Y]
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    (hab : ¬(a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q)) {w : ExtendedPath Y}
    (hw : w ∈ weightedPaths Y) (h : pathOperator he u q γ (fun _ => 0) w = 0) (t : ℝ) :
    (toTangent e (γ t) (w t).2).2.1 = 0 := by
  obtain ⟨L, -, hL⟩ := exists_hasDerivAt_rate hu hu0 hq hγ
  set E : ℝ → ℝ := fun t => (toTangent e (γ t) (w t).2).2.1 * Real.exp (L t)
  have hE (t : ℝ) : HasDerivAt E 0 t :=
    (hasDerivAt_radialPart_mul hu hu0 hq hγ hr hL hw t).congr_deriv (by simp [h, toTangent])
  have h0 (s : ℝ) : E t = E s := is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
    (fun t => (hE t).deriv) t s
  have key {l : Filter ℝ} [l.NeBot] (hl : Tendsto E l (𝓝 0)) :
      (toTangent e (γ t) (w t).2).2.1 = 0 :=
    (mul_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr fun s => h0 s) hl)).resolve_right
      (Real.exp_pos _).ne'
  by_cases ha : a ∈ stableClasses he u q
  · exact key (tendsto_radialPart_atBot hu hu0 hq hγ hr ha hL hw)
  by_cases hb : b ∈ unstableClasses he u q
  · exact key (tendsto_radialPart_atTop hu hu0 hq hγ hr hb hL hw)
  exact absurd ⟨(mem_stableClasses_or hu hu0 hq hr hN hγ.2.2.2.1).resolve_left ha,
    (mem_stableClasses_or hu hu0 hq hr hN hγ.2.2.2.2).resolve_right hb⟩ hab

/-- **The obstruction**: from a boundary stable to a boundary unstable class, obstructing vectors
are no right-hand sides. -/
theorem eq_zero_of_pathOperator_add_obstructing [ConnectedSpace Y] (ha : a ∈ stableClasses he u q)
    (hb : b ∈ unstableClasses he u q) {ψ : ExtendedPath Y} (hψ : IsObstructingVector γ ψ)
    {w : ExtendedPath Y} (hw : w ∈ weightedPaths Y) {p : ℝ}
    (h : pathOperator he u q γ (fun _ => 0) w + p • ψ = 0) : p = 0 := by
  obtain ⟨χ, -, -, hχ0, hχ1, rfl⟩ := hψ
  obtain ⟨L, -, hL⟩ := exists_hasDerivAt_rate hu hu0 hq hγ
  by_contra hp
  set E : ℝ → ℝ := fun t => p⁻¹ * ((toTangent e (γ t) (w t).2).2.1 * Real.exp (L t))
  have hE (t : ℝ) : HasDerivAt E (χ t * Real.exp (L t)) t := by
    refine ((hasDerivAt_radialPart_mul hu hu0 hq hγ hr hL hw t).const_mul p⁻¹).congr_deriv ?_
    have h1 : (pathOperator he u q γ (fun _ => 0) w t).2 =
        (0, fun y => (p * χ t) • (γ t).spinor y) := by
      rw [eq_neg_of_add_eq_zero_left h]
      refine Prod.ext ?_ (funext fun y => ?_)
      · simp
      · simp [mul_smul]
    rw [h1, toTangent_smul_spinor (he := he) (hγ.2.1 t)]
    field_simp
  have hm : Monotone E := monotone_of_deriv_nonneg (fun t => (hE t).differentiableAt) fun t => by
    rw [(hE t).deriv]
    exact mul_nonneg (hχ0 t) (Real.exp_pos _).le
  have h1 := (tendsto_radialPart_atTop hu hu0 hq hγ hr hb hL hw).const_mul p⁻¹
  have h2 := (tendsto_radialPart_atBot hu hu0 hq hγ hr ha hL hw).const_mul p⁻¹
  rw [mul_zero] at h1 h2
  have h0 (t : ℝ) : E t = 0 := le_antisymm (hm.ge_of_tendsto h1 t) (hm.le_of_tendsto h2 t)
  refine hχ1 (funext fun t => (mul_eq_zero.1 ((hE t).unique ?_)).resolve_right (Real.exp_pos _).ne')
  rw [funext h0]
  exact hasDerivAt_const t 0

omit [T2Space Y] [CompactSpace Y] hu hu0 hq hγ hr in
/-- The gauge fixing of a multiple of the spinor. -/
private theorem gaugeFixing_smul_spinor (c : BlownUp Y) (s : ℝ) :
    gaugeFixing he u c (0, fun y => s • c.spinor y) = 0 := funext fun y => by
  have h (y : Y) : ⟪SeibergWitten.spinorSMul (SeibergWitten.direction he u y) Complex.I
      (c.spinor y), s • c.spinor y⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, inner_spinorSMul_I, mul_zero]
  simp only [gaugeFixing, h, Pi.zero_apply, frameDeriv_fun_const, mul_zero, add_zero,
    Finset.sum_const_zero, integral_zero]

omit hγ hr in
/-- The derivative of the vector field in the direction normal to the boundary. -/
private theorem hessian_smul_normal {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor))
    (hr : c.radius = 0) (s : ℝ) : hessian he u q c (0, s, 0) = (0, rate he u q c * s, 0) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have h := hessian_smul (he := e.isFrame) (u := u) (q := q) c s (0, 1, 0)
  rw [hessian_normal hu hu0 hq hc hr] at h
  simpa [mul_comm] using h

/-- **The normal solution**: from a boundary unstable to a boundary stable class there is one more
solution, up to multiples. -/
theorem exists_normal_solution [ConnectedSpace Y] (ha : a ∈ unstableClasses he u q)
    (hb : b ∈ stableClasses he u q) :
    ∃ w₀ ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) w₀ = 0 ∧
      (∀ t, (toTangent e (γ t) (w₀ t).2).2.1 < 0) ∧
      ∀ w ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) w = 0 → ∃ s : ℝ, ∀ t,
        (toTangent e (γ t) (w t).2).2.1 = s * (toTangent e (γ t) (w₀ t).2).2.1 := by
  obtain ⟨L, hLs, hL⟩ := exists_hasDerivAt_rate hu hu0 hq hγ
  obtain ⟨C, hC⟩ := hγ.exists_norm_spinor_le
  set w₀ : ExtendedPath Y := fun t => (0, (0, fun y => (-Real.exp (-L t)) • (γ t).spinor y))
  have hw₀ (t : ℝ) : toTangent e (γ t) (w₀ t).2 = (0, -Real.exp (-L t), 0) :=
    toTangent_smul_spinor (he := he) (hγ.2.1 t) _
  have hs : IsSmoothFamily fun t => (w₀ t).2 := ⟨contMDiff_const,
    ((Real.contDiff_exp.comp hLs.neg).neg.contMDiff.comp contMDiff_fst).smul hγ.1.1.2⟩
  have hle {t : ℝ} {y : Y} {x : ℝ} (h : -L t ≤ x) :
      |(w₀ t).1 y| + ‖(w₀ t).2.1 y‖ + ‖(w₀ t).2.2 y‖ ≤ |C| * Real.exp x := by
    have h1 : |(w₀ t).1 y| + ‖(w₀ t).2.1 y‖ + ‖(w₀ t).2.2 y‖ =
        ‖(γ t).spinor y‖ * Real.exp (-L t) := by
      simp [w₀, norm_smul, mul_comm]
    rw [h1]
    exact mul_le_mul ((hC t y).trans (le_abs_self C)) (Real.exp_le_exp.2 h) (Real.exp_pos _).le
      (abs_nonneg C)
  have hmem : w₀ ∈ weightedPaths Y := by
    refine ⟨contMDiff_const, hs, ?_, fun η hη => ?_⟩
    · obtain ⟨c, hc, -, hc1⟩ := hb
      obtain ⟨m, hm, D, hD⟩ := exists_le_sub_mul (fun t => (hL t).neg) (neg_lt_zero.2 hc1)
        (tendsto_rate_of_isRepresentedBy hu hu0 hq hγ hr hγ.2.2.2.2 hc).neg
      refine ⟨m, hm, |C| * Real.exp D, fun t ht y => (hle (hD t ht)).trans_eq ?_⟩
      rw [sub_eq_add_neg, Real.exp_add, mul_assoc, neg_mul]
    · obtain ⟨c, hc, -, hc1⟩ := ha
      obtain ⟨m, hm, D, hD⟩ := exists_le_add_mul (fun t => (hL t).neg) (neg_pos.2 hc1)
        (tendsto_rate_of_isRepresentedBy hu hu0 hq hγ hr hγ.2.2.2.1 hc).neg
      refine ⟨|C| * Real.exp D, fun t ht y =>
        (hle (x := D + -η * t) ((hD t ht).trans ?_)).trans_eq ?_⟩
      · nlinarith
      · rw [Real.exp_add, mul_assoc]
  refine ⟨w₀, hmem, funext fun t => ?_, fun t => ?_, fun w hw h => ?_⟩
  · have h1 : linearisedFlow he u q γ (fun t => toTangent e (γ t) (w₀ t).2) t = 0 := by
      have h2 : HasDerivAt (fun t => -Real.exp (-L t)) (Real.exp (-L t) * rate he u q (γ t)) t :=
        (hL t).neg.exp.neg.congr_deriv (by simp)
      rw [funext hw₀, linearisedFlow, hessian_smul_normal hu hu0 hq (hγ.2.1 t).1 (hr t)]
      refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
      · exact (add_zero _).trans (deriv_const t _)
      · exact (congrArg (· + _) h2.deriv).trans (by simp [mul_comm])
      · exact (add_zero _).trans (deriv_const t _)
    have h2 : gaugeDirection (e := e) he u (γ t) 0 = 0 := by
      have h := orbitDirection_zero (he := he) (u := u) (x := ((γ t).form, (γ t).spinor))
      exact Prod.ext (congrArg Prod.fst h :) (Prod.ext rfl (congrArg Prod.snd h :))
    rw [pathOperator_apply he hγ.1 hγ.2.1 hs hγ.2.2.1 t]
    dsimp only
    rw [h1, h2, add_zero, gaugeFixing_smul_spinor]
    exact Prod.ext (funext fun y => (add_zero _).trans (deriv_const t _))
      (Prod.ext rfl (funext fun y => by simp))
  · rw [hw₀]
    exact neg_lt_zero.2 (Real.exp_pos _)
  · set E : ℝ → ℝ := fun t => (toTangent e (γ t) (w t).2).2.1 * Real.exp (L t)
    have hE (t : ℝ) : HasDerivAt E 0 t :=
      (hasDerivAt_radialPart_mul hu hu0 hq hγ hr hL hw t).congr_deriv (by simp [h, toTangent])
    refine ⟨-E 0, fun t => ?_⟩
    rw [hw₀, is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
      (fun t => (hE t).deriv) 0 t]
    change _ = -(_ * Real.exp (L t)) * -Real.exp (-L t)
    rw [neg_mul_neg, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **The linearised equation in the boundary obstructed case**: if a trajectory is regular inside
the boundary, the equation is solvable up to a multiple of each obstructing vector. -/
theorem exists_linearisedFlow_add_obstructing (hreg : IsRegularWithin he u q boundaryVariations γ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t)
    (hχ1 : χ ≠ 0) {f : ℝ → Tangent Y} (hf : IsTangentAlong e γ f)
    (hfR : ∃ R : ℝ, ∀ t, R ≤ |t| → f t = 0) :
    ∃ v, IsDecaying he u γ v ∧ ∃ p : ℝ,
      linearisedFlow he u q γ v = fun t => f t + p • (0, χ t, 0) := by
  obtain ⟨R, hR⟩ := hfR
  obtain ⟨v, -, hv, hvf⟩ := hreg (fun t => ((f t).1, 0, (f t).2.2)) (fun _ => rfl)
    ⟨⟨⟨hf.1.1.1, hf.1.1.2⟩, contDiff_const⟩, hf.2⟩ ⟨R, fun t ht => by rw [hR t ht]; rfl⟩
  obtain ⟨p, τ, hτ, hτc, hτ'⟩ := exists_solution_add_mul (contDiff_rate hu hu0 hq hγ.1) hf.1.2
    (.intro (isCompact_closedBall (0 : ℝ) R) fun t ht => by
      rw [hR t (by simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 ht)).le)]
      rfl) hχ hχc hχ0 hχ1
  have h0 {l : Filter ℝ} (hl : l ≤ cocompact ℝ) : Tendsto τ l (𝓝 0) :=
    (hτc.is_zero_at_infty).mono_left hl
  refine ⟨fun t => ((v t).1, τ t, (v t).2.2), ⟨⟨⟨hv.1.1.1, hτ⟩, hv.1.2⟩, ?_, ?_⟩, p,
    funext fun t => ?_⟩
  · obtain ⟨c, z, h3, ⟨f, hf, rfl⟩, h4⟩ := hv.2.1
    exact ⟨c, _, h3, ⟨f, hf, rfl⟩, h4.1, h0 atBot_le_cocompact, h4.2.2⟩
  · obtain ⟨c, z, h3, ⟨f, hf, rfl⟩, h4⟩ := hv.2.2
    exact ⟨c, _, h3, ⟨f, hf, rfl⟩, h4.1, h0 atTop_le_cocompact, h4.2.2⟩
  · have h3 : γ t = ⟨(γ t).form, 0, (γ t).spinor⟩ := BlownUp.ext rfl (hr t) rfl
    have h4 := hessian_boundary hu hu0 hq (hγ.2.1 t).1.1 (hv.1.2 t).1.1 (hγ.2.1 t).1.2
      (hv.1.2 t).1.2
    rw [← h3] at h4
    have h5 := congrFun hvf t
    have h6 : hessian he u q (γ t) (v t) = _ := h4 (v t).2.1
    rw [linearisedFlow, h6] at h5
    rw [linearisedFlow, h4]
    refine Prod.ext ((congrArg Prod.fst h5 :).trans ?_) (Prod.ext (hτ' t)
      ((congrArg (fun v => v.2.2) h5 :).trans ?_))
    · simp
    · simp

end MonopoleFloer
