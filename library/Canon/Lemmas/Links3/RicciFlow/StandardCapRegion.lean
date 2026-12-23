/-
The standard cap contains caps.
-/
import Canon.Lemmas.Links3.RicciFlow.CapEnd
import Canon.Lemmas.Links3.RicciFlow.CapRegion
import Canon.Lemmas.Links3.RicciFlow.Neck
import Canon.Lemmas.Links3.Riemannian.SegmentLength
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Balls of the standard cap

The standard cap is a metric on `ℝ³` that is a round cylinder outside of the unit ball. A large ball
about the origin is closed off by a neck.

* `Published3.RicciFlow.nonempty_diffeomorph_ball`: the ball is diffeomorphic to `ℝ³`.
* `Published3.RicciFlow.isNeck_smul_cap`: the dilations of the standard neck are necks of the cap.
* `Published3.RicciFlow.diameter_ball_cap_ne_top`: the diameter of the ball is finite.
* `Published3.RicciFlow.exists_closure_ball_subset`: the neck at the end of the ball is far from the
  other points, on the scale of the curvature.
-/

open Bundle Filter Metric Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

open _root_.Riemannian.StandardCap (capMetric capCoord)

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- An open ball in Euclidean space is diffeomorphic to the whole space. -/
theorem nonempty_diffeomorph_ball {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ρ : ℝ} (hρ : 0 < ρ) :
    Nonempty ((⟨ball 0 ρ, isOpen_ball⟩ : Opens F) ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F) := by
  let e := OpenPartialHomeomorph.univBall (0 : F) ρ
  have hs (y : F) : y ∈ e.source :=
    (OpenPartialHomeomorph.univBall_source (0 : F) ρ).ge (mem_univ y)
  have ht : e.target = ball 0 ρ := OpenPartialHomeomorph.univBall_target _ hρ
  refine ⟨{ toFun := fun x => e.symm x
            invFun := fun y => ⟨e y, ht.le (e.map_source (hs y))⟩
            left_inv := fun x => Subtype.ext (e.right_inv (ht.ge x.2))
            right_inv := fun y => e.left_inv (hs y)
            contMDiff_toFun := fun x => ?_
            contMDiff_invFun := ?_ }⟩
  · exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contDiffAt
      (isOpen_ball.mem_nhds x.2)).contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt
  · rw [← ContMDiff.subtypeVal_comp_iff]
    exact (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).contMDiff

section Neck

variable {ε r : ℝ}

/-- A dilation takes the standard neck to a shell. -/
theorem smul_image_standardNeck (hr : 0 < r) :
    (fun y : E3 => r • y) '' standardNeck ε =
      {x | r * Real.exp (-(1 / (√2 * ε))) < ‖x‖ ∧ ‖x‖ < r * Real.exp (1 / (√2 * ε))} := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have key (y : E3) (hy : y ≠ 0) : √2 * |Real.log ‖y‖| < 1 / ε ↔
      Real.exp (-(1 / (√2 * ε))) < ‖y‖ ∧ ‖y‖ < Real.exp (1 / (√2 * ε)) := by
    rw [← Real.lt_log_iff_exp_lt (norm_pos_iff.2 hy), ← Real.log_lt_iff_lt_exp (norm_pos_iff.2 hy),
      ← abs_lt, ← lt_div_iff₀' h2, div_div, mul_comm ε]
  ext x
  constructor
  · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (key y hy0).1 hy
    simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨mul_lt_mul_of_pos_left h1 hr, mul_lt_mul_of_pos_left h2 hr⟩
  · rintro ⟨h1, h2⟩
    have hx : 0 < ‖x‖ := lt_trans (by positivity) h1
    have hn : ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    have h0 : r⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') (norm_pos_iff.1 hx)
    refine ⟨r⁻¹ • x, ⟨h0, (key _ h0).2 ?_⟩, smul_inv_smul₀ hr.ne' x⟩
    rw [hn, lt_inv_mul_iff₀ hr, inv_mul_lt_iff₀ hr]
    exact ⟨h1, h2⟩

/-- In the end of the standard cap the dilations parametrise necks of every quality. -/
theorem isNeck_smul_cap (hε : 0 < ε) (hr : Real.exp (1 / (√2 * ε)) ≤ r) :
    IsNeck (capMetric 3) ε 1 fun y : E3 => r • y where
  quality_pos := hε
  scale_pos := one_pos
  contMDiffOn := (contDiff_id.const_smul r).contMDiff.contMDiffOn
  injOn := (smul_right_injective E3 ((Real.exp_pos _).trans_le hr).ne').injOn
  close y hy k _ := by
    have hr0 : 0 < r := (Real.exp_pos _).trans_le hr
    have hy1 : 1 < ‖r • y‖ := by
      refine lt_of_le_of_lt ?_
        ((smul_image_standardNeck hr0).le (mem_image_of_mem (fun y : E3 => r • y) hy)).1
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      exact hr
    have h : (fun z => (1 : ℝ) • Riemannian.pullbackMetric (capMetric 3)
        (fun z : E3 => r • z) z - roundCylinder z) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const_smul _).norm).mem_nhds
        hy1] with z hz
      rw [one_smul, pullbackMetric_cap (le_of_lt hz), roundCylinder_eq_cylinder, sub_self]
    rw [(h.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using hε.le

end Neck

section Distance

/-- The radial function `log (1 + |x|²) / 2` does not increase the distances of the standard cap. -/
theorem log_le_add_of_mem_ball {x y : E3} {D : ℝ}
    (h : y ∈ _root_.Riemannian.ball (capMetric 3) x D) :
    Real.log (1 + ‖y‖ ^ 2) / 2 ≤ Real.log (1 + ‖x‖ ^ 2) / 2 + D := by
  let _ : RiemannianBundle (fun x : E3 => TangentSpace (𝓡 3) x) :=
    ⟨(capMetric 3).toRiemannianMetric⟩
  have hne (x : E3) : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hd (x : E3) : HasFDerivAt (fun x : E3 => 2⁻¹ * Real.log (1 + ‖x‖ ^ 2))
      ((1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x := by
    refine ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).log (hne x)).const_mul
      2⁻¹).congr_fderiv ?_
    ext v
    simp
    ring
  have hc : ContDiff ℝ 1 fun x : E3 => 2⁻¹ * Real.log (1 + ‖x‖ ^ 2) :=
    contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log hne)
  have h1 := _root_.Riemannian.ofReal_abs_sub_le_riemannianEDist_of_mfderiv hc.contMDiff
    (fun x v => ?_) x y
  · have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).1 (h1.trans_lt h)
    linarith [(abs_lt.1 h2).1]
  rw [← ofReal_norm, norm_eq_sqrt_real_inner, mfderiv_eq_fderiv, (hd x).fderiv]
  refine ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt ?_)
  let w : E3 := v
  change ((1 + ‖x‖ ^ 2)⁻¹ * ⟪x, w⟫) ^ 2 ≤ capCoord x w w
  rw [_root_.Riemannian.StandardCap.capCoord_apply, real_inner_self_eq_norm_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (_root_.Riemannian.StandardCap.two_div_le_factor _ (sq_nonneg _)) (sq_nonneg _))
  have hcs : ⟪x, w⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x w) 2
  rw [mul_pow, inv_pow, inv_mul_eq_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hcs (show (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 by positivity),
    sq_nonneg ‖x‖, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg ‖x‖)]

/-- The diameter of a ball of the standard cap is finite. -/
theorem diameter_ball_cap_ne_top (ρ : ℝ) : Riemannian.diameter (capMetric 3) (ball 0 ρ) ≠ ⊤ := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E3) ρ).exists_bound_of_continuousOn
    ((_root_.Riemannian.StandardCap.isMetricOn_capCoord (E := E3)).contDiffOn.continuousOn.mono
      (subset_univ _))
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (√|L| * (2 * ρ))) ENNReal.ofReal_ne_top
    (iSup₂_le fun x hx => iSup₂_le fun y hy => ?_)
  refine (Riemannian.distanceIn_le_of_segment isOpen_ball (f := id) contMDiffOn_id (mapsTo_id _)
    (Real.sqrt_nonneg |L|) (fun z hz v => ?_) ((convex_ball 0 ρ).segment_subset hx hy)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rw [mfderiv_id, mul_pow, Real.sq_sqrt (abs_nonneg L)]
    refine (le_abs_self (capCoord z v v)).trans (((capCoord z).le_opNorm₂ v v).trans ?_)
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right ((hL z (ball_subset_closedBall hz)).trans (le_abs_self L))
      (sq_nonneg _)
  · refine mul_le_mul_of_nonneg_left ((norm_sub_le y x).trans ?_) (Real.sqrt_nonneg _)
    linarith [mem_ball_zero_iff.1 hx, mem_ball_zero_iff.1 hy]

end Distance

/-- The scalar curvature of the standard cap. -/
theorem scalarCurvatureAt_cap_eq_scal (x : E3) :
    Riemannian.scalarCurvatureAt (capMetric 3) x = _root_.Riemannian.Coord.scal capCoord x := by
  rw [← scal_eq_scalarCurvatureAt, _root_.Riemannian.Global.scal, _root_.Riemannian.Global.chartG,
    chartMetric_cap]
  rfl

/-- For `ε ≤ 1` there is a ball about the tip of the standard cap such that the balls of radius
`R(y)^{-1/2}` about its points `y` do not reach the end of the `ε`-neck that surrounds it. -/
theorem exists_closure_ball_subset {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ r ≥ Real.exp (1 / (√2 * ε)), ∀ y ∈ ball (0 : E3) r,
      closure (_root_.Riemannian.ball (capMetric 3) y
        (√(Riemannian.scalarCurvatureAt (capMetric 3) y))⁻¹) ⊆
        ball 0 (r * Real.exp (1 / (√2 * ε)) ^ 2) := by
  obtain ⟨c, hc, hcR⟩ := _root_.Riemannian.StandardCap.exists_pos_le_scal_capCoord (n := 3) le_rfl
  set a := Real.exp (1 / (√2 * ε)) with ha
  have h2 : √2 ≤ 1.42 := Real.sqrt_le_iff.2 (by norm_num)
  have ha1 : 1.7 ≤ a := by
    have h : 0.7 ≤ 1 / (√2 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg 2]
    linarith [Real.add_one_le_exp (1 / (√2 * ε))]
  have ha4 : 1.8 * Real.exp 1 ^ 2 ≤ a ^ 4 := by
    have h : 2.8 ≤ 4 * (1 / (√2 * ε)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg 2]
    calc 1.8 * Real.exp 1 ^ 2 ≤ Real.exp 0.8 * Real.exp 1 ^ 2 := by
          gcongr
          linarith [Real.add_one_le_exp (0.8 : ℝ)]
      _ = Real.exp 2.8 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      _ ≤ a ^ 4 := by
          rw [ha, ← Real.exp_nat_mul]
          exact Real.exp_le_exp.2 (by exact_mod_cast h)
  set r := max a (Real.exp ((√c)⁻¹ + 1)) with hr
  have hra : a ≤ r := le_max_left _ _
  have hr0 : 0 < r := by linarith
  refine ⟨r, hra, fun y hy => ?_⟩
  rw [mem_ball_zero_iff] at hy
  set D := (√(Riemannian.scalarCurvatureAt (capMetric 3) y))⁻¹ with hD
  have hcl : closure (_root_.Riemannian.ball (capMetric 3) y D) ⊆
      {z | Real.log (1 + ‖z‖ ^ 2) / 2 ≤ Real.log (1 + ‖y‖ ^ 2) / 2 + D} :=
    closure_minimal (fun z hz => log_le_add_of_mem_ball hz) (isClosed_le
      (((continuous_const.add (continuous_norm.pow 2)).log fun z =>
        (show 1 + ‖z‖ ^ 2 ≠ 0 by positivity)).div_const 2) continuous_const)
  -- it is enough to compare the radial function with its value at the end of the neck
  suffices h : Real.log (1 + ‖y‖ ^ 2) / 2 + D < Real.log (1 + (r * a ^ 2) ^ 2) / 2 by
    intro z hz
    have h1 := (hcl hz).trans_lt h
    rw [div_lt_div_iff_of_pos_right two_pos,
      Real.log_lt_log_iff (by positivity) (by positivity)] at h1
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
  rcases le_or_gt ‖y‖ 1 with hy1 | hy1
  · have hDc : D ≤ (√c)⁻¹ := by
      rw [hD, scalarCurvatureAt_cap_eq_scal]
      exact inv_anti₀ (Real.sqrt_pos.2 hc) (Real.sqrt_le_sqrt (hcR y))
    have hlog : Real.log (1 + ‖y‖ ^ 2) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖y‖ ^ 2 by positivity)
      nlinarith [norm_nonneg y]
    have h3 : Real.exp ((√c)⁻¹ + 1) ≤ r * a ^ 2 := (le_max_right _ _).trans
      (le_mul_of_one_le_right hr0.le (one_le_pow₀ (by linarith)))
    have h4 : 2 * ((√c)⁻¹ + 1) < Real.log (1 + (r * a ^ 2) ^ 2) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have h5 := pow_le_pow_left₀ (Real.exp_pos _).le h3 2
      rw [← Real.exp_nat_mul] at h5
      push_cast at h5
      linarith
    linarith
  · have hD1 : D = 1 := by rw [hD, scalarCurvatureAt_cap hy1, Real.sqrt_one, inv_one]
    have h3 : 2 + Real.log (1 + ‖y‖ ^ 2) < Real.log (1 + (r * a ^ 2) ^ 2) := by
      rw [← Real.log_exp 2, ← Real.log_mul (Real.exp_ne_zero _) (by positivity)]
      refine Real.log_lt_log (by positivity) ?_
      have he : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hy2 : ‖y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy.le 2
      have hr2 : 2.8 ≤ r ^ 2 := by nlinarith
      have hE : 0 < Real.exp 1 ^ 2 := by positivity
      rw [he, mul_pow, ← pow_mul, show 2 * 2 = 4 from rfl]
      nlinarith [mul_le_mul_of_nonneg_left ha4 (sq_nonneg r),
        mul_le_mul_of_nonneg_left hy2 hE.le, mul_le_mul_of_nonneg_left hr2 hE.le]
    rw [hD1]
    linarith

end Published3.RicciFlow
