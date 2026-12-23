/-
Paths of Sobolev class that move against the gradient are smooth on bounded intervals of times.
-/
import Canon.Lemmas.MonopoleFloer.Limits.IntervalTrajectories
import Canon.Lemmas.MonopoleFloer.Limits.LineTrajectories
import Canon.Lemmas.MonopoleFloer.Sobolev.CoclosedBound
import Canon.Lemmas.MonopoleFloer.Sobolev.TripleSequences
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Trajectories of Sobolev class on bounded intervals

Let a path of class `L²_k` on the blow-up move against the gradient, and let its one-form at the
time zero be co-closed.  Then it is a smooth trajectory on every bounded interval.  The triples in
Coulomb gauge satisfy an elliptic equation on the cylinder, so their limit is smooth.  The functions
of the Coulomb gauge are found again from the triples, so their limit is smooth, too.

## Main results

* `MonopoleFloer.IsSobolevTrajectory.exists_isSmoothLine`: the limit in Coulomb gauge.
* `MonopoleFloer.IsSobolevTrajectory.exists_isTrajectoryOn_Icc`: **the trajectory**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm contMDiff_slice jetNorm_add_le jetNorm_mono
  jetNorm_clm_le)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {q : Field Y → Field Y} {c : ℕ → ℝ → BlownUp Y}
include hu hu0

/-- **The limit in Coulomb gauge** of a path of Sobolev class, on a bounded interval. -/
theorem IsSobolevTrajectory.exists_isSmoothLine (hq : IsTame e.isFrame u q) {m : ℕ}
    (h : IsSobolevTrajectory e.isFrame u q (m + 4) c fun _ _ => 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) {S : ℝ} (hS : 0 < S) :
    ∃ (θ : ℕ → ℝ → Y → ℝ) (v : ℕ → ℝ → FrameFields e.isFrame SpinorPair)
      (w : ℝ → FrameFields e.isFrame SpinorPair),
      (∀ n, IsCoulombPath u (c n) (θ n) (v n)) ∧
      (∀ r > 0, ∀ᶠ p : ℕ × ℕ in atTop, jetNorm e.toFun (m + 3) (θ p.2 0 - θ p.1 0) < r) ∧
      IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) (Icc (-S) S) w ∧
      (∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(w t)).2).radius) ∧
      ∀ t ∈ Icc (-S) S, Tendsto (fun p : ℕ × ℝ => hT.embed (m + 2) (v p.1 p.2)) (atTop ×ˢ 𝓝 t)
        (𝓝 (hT.embed (m + 2) (w t))) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨Q, -⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨ι, b, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  have hq0 : q + Q.map 0 = q := by rw [map_zero, add_zero]
  -- the Coulomb gauges
  obtain ⟨θ, hθ, hm, h2, hθc⟩ := exists_coulombGauge_cauchy (e := e) hu hu0 (m + 2) (T := S + 2)
    (by linarith) (a := fun n t => (c n t).form) (fun n => (h.isSmoothTangentPath n).1.1)
    fun t r hr => (h.isNear t r hr).mono fun p hp => by
      have hc := h.isConfiguration p.1.1 p.2
      have hc' := h.isConfiguration p.1.2 p.2
      exact (fieldNorm_fst_le e.isFrame (x := ((c p.1.2 p.2).form - (c p.1.1 p.2).form,
        (c p.1.2 p.2).spinor - (c p.1.1 p.2).spinor)) ⟨hc'.1.1.sub hc.1.1,
          hc'.1.2.sub hc.1.2⟩).trans_lt hp.1
  have hvs (n : ℕ) := isSmoothFamily_coulomb (e := e) hu hu0 (h.isSmoothTangentPath n) (hθ n)
  let v (n : ℕ) (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
    (contMDiff_slice (hvs n) t)
  have hv (n : ℕ) : IsCoulombPath u (c n) (θ n) (v n) := ⟨hθ n, fun _ => rfl⟩
  choose y hy using h.exists_tendsto_triple hu hu0 (hT := hT) hv hθc
  obtain ⟨d, hd, hd0⟩ := h.exists_error hu hu0 hq hv hm (I := Ioo (-(S + 2)) (S + 2))
    fun n t ht y => h2 n t y (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
  -- the radii
  have hrc : Continuous (orderRadius hT J (m + 2)) :=
    (J.continuous.comp (hT.inclusion ^ (m + 2)).continuous).norm.sub continuous_const
  have hr (t : ℝ) : 0 ≤ orderRadius hT J (m + 2) (y t) :=
    ge_of_tendsto' ((hrc.tendsto (y t)).comp (hy t)) fun p => by
      have h3 := (h.isConfiguration p.1 p.2).gauge hn ((hv p.1).mem_gaugeGroup p.2) hu0
      rw [Function.comp_apply, orderRadius_embed hu0 hF.exists_phase, (hv p.1).coe_eq,
        LinearEquiv.symm_apply_apply, pairPoint_toPair h3]
      exact h3.2.1
  have hJ (t : ℝ) : J (y t) ≠ 0 := fun h3 => by
    have h4 := hr t
    rw [orderRadius, phase_inclusion_pow hF.exists_phase, h3, map_zero, norm_zero] at h4
    linarith
  -- the line
  obtain ⟨w, hw, hwy⟩ := hF.exists_isSmoothLine_of_tendsto hu hu0 (m := m) (ε := 0)
    (I := Ioo (-(S + 2)) (S + 2)) isOpen_Ioo (v := v) (d := d) (y := y) hvs
    (fun n t => (hv n).spinor_ne_zero hn hu0 (h.isConfiguration n) t) (by simpa only [hq0] using hd)
    (fun t _ => hd0 t) (fun t _ => hy t) (fun t _ => hJ t) (K := Icc (-(S + 1)) (S + 1))
    isClosed_Icc (Icc_subset_Ioo (by linarith) (by linarith))
  -- the times outside the interval
  let χ : ContDiffBump (0 : ℝ) := ⟨S + 1 / 2, S + 1, by linarith, by linarith⟩
  have hχ (t : ℝ) : χ t * t ∈ Icc (-(S + 1)) (S + 1) := by
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    rcases le_total |t| (S + 1) with ht | ht
    · exact (mul_le_of_le_one_left (abs_nonneg t) χ.le_one).trans ht
    · rw [χ.zero_of_le_dist (by rwa [Real.dist_0_eq_abs]), zero_mul]
      linarith
  have hχ1 {t : ℝ} (ht : t ∈ Icc (-S) S) : (fun s => χ s * s) =ᶠ[𝓝 t] id := by
    filter_upwards [Ioo_mem_nhds (show -(S + 1 / 2) < t by linarith [ht.1])
      (show t < S + 1 / 2 by linarith [ht.2])] with s hs
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (abs_le.2 ⟨hs.1.le, hs.2.le⟩)), one_mul,
      id_eq]
  have hK {t : ℝ} (ht : t ∈ Icc (-S) S) : t ∈ Icc (-(S + 1)) (S + 1) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨θ, v, fun t => w (χ t * t), hv, fun r hr => (hθc r hr).mono fun p hp => (hp 0).1,
    ⟨?_, fun t z ht => ?_⟩, fun t => ?_, fun t ht => ?_⟩
  · exact hw.isSmoothFamily.comp (((χ.contDiff.mul contDiff_id).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  · have h3 := (hw.hasDerivAt t z (hK ht)).congr_of_eventuallyEq
      ((hχ1 ht).mono fun s hs => congrArg (fun s => w s z) hs)
    have h4 : χ t * t = t := (hχ1 ht).eq_of_nhds
    simpa only [h4, hq0] using h3
  · have h3 := hr (χ t * t)
    rwa [← hwy _ (hχ t), orderRadius_embed hu0 hF.exists_phase] at h3
  · have h4 : χ t * t = t := (hχ1 ht).eq_of_nhds
    simpa only [h4, hwy t (hK ht)] using hy t

omit [ConnectedSpace Y] [T2Space Y] hu hu0 in
/-- **The functions of the Coulomb gauge** converge with the triples, up to functions that are
constant in the time. -/
theorem IsCoulombPath.eventually_jetNorm_lt
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hj : IsJetScale hT) {m : ℕ}
    {θ : ℕ → ℝ → Y → ℝ} {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsCoulombPath u (c n) (θ n) (v n)) {ϑ : ℝ → Y → ℝ}
    (hϑ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ϑ p.1 p.2)
    {w : ℝ → FrameFields e.isFrame SpinorPair}
    (hw : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(w t))
    (hd : ∀ t y, HasDerivAt (fun s => ϑ s y) (-(extendedSection.symm ⇑(w t)).1 y) t) {S : ℝ}
    (hl : ∀ t ∈ Icc (-S) S, Tendsto (fun p : ℕ × ℝ => hT.embed m (v p.1 p.2)) (atTop ×ˢ 𝓝 t)
      (𝓝 (hT.embed m (w t)))) {t : ℝ} (ht : t ∈ Icc (-S) S) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, jetNorm e.toFun m (θ n t - ϑ t - (θ n 0 - ϑ 0)) < r := by
  set E := SolvableOperator.scaleMap (isScaleBounded_extendedFunction (e := e) hj m)
  obtain ⟨C, hC, h1⟩ := exists_jetNorm_function_le hj m
  have hFs (n : ℕ) : FarTopology.InstantonClosed.IsSmoothFamily fun t =>
      extendedSection (θ n t - ϑ t, (0 : Field Y)) :=
    isSmoothFamily_extendedSection_iff.2 ⟨(hv n).contMDiff.sub hϑ, contMDiff_const, contMDiff_const⟩
  let F (n : ℕ) (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
    (contMDiff_slice (hFs n) t)
  have hF (n : ℕ) (t : ℝ) : HasDerivAt (fun s => hT.embed m (F n s))
      (E (hT.embed m (w t) - hT.embed m (v n t))) t := by
    rw [← map_sub, SolvableOperator.scaleMap_embed]
    refine hj.hasDerivAt_embed (hFs n) (fun y => ?_) m
    have h2 := coe_extendedFunction (e := e) (v := w t - v n t)
      (extendedSection.apply_symm_apply _).symm
    rw [h2]
    have h3 : (extendedSection.symm ⇑(w t - v n t)).1 y =
        deriv (fun s => θ n s y) t - -(extendedSection.symm ⇑(w t)).1 y := by
      have h4 : (extendedSection.symm ⇑(v n t)).1 = fun y => -deriv (fun s => θ n s y) t := by
        rw [(hv n).coe_eq, LinearEquiv.symm_apply_apply]
      rw [FrameFields.coe_sub, map_sub extendedSection.symm]
      simp only [Prod.fst_sub, Pi.sub_apply, h4]
      ring
    have h4 : DifferentiableAt ℝ (fun s => θ n s y) t :=
      ((hv n).contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff
        |>.differentiable (by simp) t
    refine hasDerivAt_extendedSection_iff.2 ⟨?_, hasDerivAt_const t _, hasDerivAt_const t _⟩
    rw [h3]
    exact h4.hasDerivAt.sub (hd t y)
  have hS : 0 ≤ S := by linarith [ht.1, ht.2]
  have h2 := eventually_forall_mem_of_prod (isCompact_Icc (a := -S) (b := S)) (l := atTop)
    (P := fun n s => ‖hT.embed m (w s) - hT.embed m (v n s)‖ < r / (C * (‖E‖ * S) + 1))
    fun s hs => by
      have h3 := (((hj.continuous_embed hw m).tendsto s).comp tendsto_snd).sub (hl s hs)
      rw [sub_self] at h3
      exact (tendsto_zero_iff_norm_tendsto_zero.1 h3).eventually_lt_const (by positivity)
  filter_upwards [h2] with n hn
  have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-S) S)
    (fun s _ => (hF n s).hasDerivWithinAt) (fun s hs => E.le_opNorm_of_le (hn s hs).le)
    (convex_Icc _ _) (show (0 : ℝ) ∈ Icc (-S) S from ⟨by linarith, hS⟩) ht
  have h4 := h1 _ (F n t - F n 0) ((map_sub extendedSection _ _).symm.trans
    (congrArg extendedSection (Prod.ext (rfl : _ = θ n t - ϑ t - (θ n 0 - ϑ 0)) (sub_self _))))
  rw [map_sub] at h4
  rw [sub_zero, Real.norm_eq_abs] at h3
  have h5 : C * (‖E‖ * (r / (C * (‖E‖ * S) + 1)) * S) < r := by
    have h6 : 0 ≤ C * (‖E‖ * S) := by positivity
    rw [show C * (‖E‖ * (r / (C * (‖E‖ * S) + 1)) * S) =
      C * (‖E‖ * S) * r / (C * (‖E‖ * S) + 1) by ring, div_lt_iff₀ (by linarith)]
    linarith
  have h6 : ‖E‖ * (r / (C * (‖E‖ * S) + 1)) * |t| ≤ ‖E‖ * (r / (C * (‖E‖ * S) + 1)) * S :=
    mul_le_mul_of_nonneg_left (abs_le.2 ht) (by positivity)
  exact (h4.trans (mul_le_mul_of_nonneg_left (h3.trans h6) hC)).trans_lt h5

/-- **Paths of Sobolev class are smooth trajectories** on bounded intervals, in temporal gauge, if
the one-form at the time zero is co-closed. -/
theorem IsSobolevTrajectory.exists_isTrajectoryOn_Icc (hq : IsTame e.isFrame u q) {m : ℕ}
    (hm : 1 ≤ m) (h : IsSobolevTrajectory e.isFrame u q (m + 4) c fun _ _ => 0)
    (h0 : ∀ n, orbitAdjoint e.isFrame u 0 ((c n 0).form, 0) = 0) {S : ℝ} (hS : 0 < S) :
    ∃ γ, IsTrajectoryOn e.isFrame u (fun _ => q) (Icc (-S) S) γ ∧
      ∀ t ∈ Icc (-S) S, ∀ r > 0, ∀ᶠ n in atTop, IsNear e.toFun 0 r (γ t) (c n t) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨θ, v, w, hv, hθ, hw, hr', hl⟩ := h.exists_isSmoothLine hu hu0 hq hT hS
  obtain ⟨ϑ, hϑ0, hϑd, hγv, hγ⟩ := hw.exists_isTrajectoryOn hu hu0 (fun _ => hq) hr'
  have hS0 : (0 : ℝ) ∈ Icc (-S) S := ⟨by linarith, hS.le⟩
  obtain ⟨C, hC, hC'⟩ := exists_fieldNorm_triple_le hj (m + 2)
  have hvs (n : ℕ) (t : ℝ) := ((h.isConfiguration n t).gauge hn ((hv n).mem_gaugeGroup t)
    hu0).isSmoothField_toPair
  have hws (t : ℝ) := (isSmoothExtended_symm (w t).contMDiff).2
  -- the pairs converge
  have h1 {t : ℝ} (ht : t ∈ Icc (-S) S) {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop,
      fieldNorm e.toFun (m + 2) (((c n t).gauge e.isFrame u fun y =>
        Complex.exp (θ n t y * Complex.I)).toPair - (extendedSection.symm ⇑(w t)).2) < r := by
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1
      (tendsto_apply_of_prod (f := fun n t => hT.embed (m + 2) (v n t)) (hl t ht))
    filter_upwards [h2.eventually_lt_const (show 0 < r / (C + 1) by positivity)] with n hn
    have h3 := (hC' (v n t - w t)).2
    rw [FrameFields.coe_sub, map_sub extendedSection.symm, (hv n).coe_eq,
      LinearEquiv.symm_apply_apply, map_sub] at h3
    refine h3.trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at hn
    nlinarith [norm_nonneg (hT.embed (m + 2) (v n t) - hT.embed (m + 2) (w t))]
  -- the function at the time zero
  obtain ⟨y₀⟩ : Nonempty Y := ConnectedSpace.toNonempty
  obtain ⟨f₀, hf₀, hf₀'⟩ := exists_tendsto_of_coclosed (e := e) hu hu0 (k := m + 1)
    (b := fun n => ((c n 0).gauge e.isFrame u fun y => Complex.exp (θ n 0 y * Complex.I)).form)
    (b₀ := (extendedSection.symm ⇑(w 0)).2.1) (fun n => (hvs n 0).1) (hws 0).1 (f := fun n => θ n 0)
    (fun n => contMDiff_slice (hv n).contMDiff 0) (fun n => by
      have h2 := gaugeField_exp_fst (he := e.isFrame) (u := u)
        (contMDiff_slice (hv n).contMDiff 0) ((c n 0).form, (c n 0).spinor)
      refine (congrArg (fun b => orbitAdjoint e.isFrame u 0 (b, 0)) ?_).trans (h0 n)
      refine (congrArg (· - (orbitDirection e.isFrame u 0 (θ n 0)).1) h2).trans ?_
      refine funext fun y => funext fun k => ?_
      simp [orbitDirection]) (fun r hr => by
      filter_upwards [h1 hS0 hr] with n hn
      exact (fieldNorm_fst_le e.isFrame (isSmoothField_sub (hvs n 0) (hws 0))).trans_lt hn)
    (y₀ := y₀) (Metric.cauchySeq_iff.2 fun r hr => by
      obtain ⟨D, hD, hD'⟩ := FarTopology.InstantonClosed.exists_norm_le_jetNorm (V := ℝ) e.isFrame
        finrank_euclideanSpace_fin
      obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 (hθ (r / (D + 1)) (by positivity))
      refine ⟨N, fun a ha b hb => ?_⟩
      have h2 := hN b a hb ha
      rw [lt_div_iff₀ (by positivity)] at h2
      have h3 := hD' _ ((contMDiff_slice (hv a).contMDiff 0).sub
        (contMDiff_slice (hv b).contMDiff 0)) y₀
      have h4 := jetNorm_mono (e := e.toFun) (show 2 ≤ m + 3 by omega) (θ a 0 - θ b 0)
      have h5 := mul_le_mul_of_nonneg_left h4 hD
      have h6 := FarTopology.InstantonClosed.jetNorm_nonneg (e := e.toFun) (m + 3) (θ a 0 - θ b 0)
      rw [Real.dist_eq]
      exact (h3.trans h5).trans_lt (by linarith))
  have hg₀ : (fun y => Complex.exp ((-f₀ y : ℝ) * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf₀.neg 1
  refine ⟨_, hγ.gauge hu hu0 (fun _ => hq) hg₀, fun t ht r hr => ?_⟩
  have hc := isConfiguration_pairPoint e.isFrame (hws t) (hr' t)
  have hϑs := contMDiff_slice hγv.contMDiff t
  have hcw : (pairPoint e.toFun (extendedSection.symm ⇑(w t)).2).toPair =
      (extendedSection.symm ⇑(w t)).2 :=
    toPair_pairPoint e.isFrame (hws t) (ne_zero_of_radius_pairPoint_nonneg (hr' t))
  set c₀ := pairPoint e.toFun (extendedSection.symm ⇑(w t)).2
  have h2 := eventually_isNear_gauge (he := e.isFrame) (α := ℕ) (l := atTop) (k := 2) hu hu0 le_rfl
    (c := fun _ => c₀)
    (c' := fun n => (c n t).gauge e.isFrame u fun y => Complex.exp (θ n t y * Complex.I))
    (f := fun _ y => -ϑ t y + -f₀ y) (f' := fun n y => -θ n t y)
    (R := max (fieldNorm e.toFun 2 (c₀.form, c₀.spinor))
      (jetNorm e.toFun (2 + 1) fun y => -ϑ t y + -f₀ y)) (fun _ => hc)
    (fun n => (h.isConfiguration n t).gauge hn ((hv n).mem_gaugeGroup t) hu0)
    (fun _ => hϑs.neg.add hf₀.neg) (fun n => (contMDiff_slice (hv n).contMDiff t).neg)
    (.of_forall fun n => ⟨le_max_left _ _, le_max_right _ _⟩) (fun r hr => ?_) hr
  · filter_upwards [h2] with n hn
    have h3 : (fun y => Complex.exp ((-ϑ t y : ℝ) * Complex.I)) ∈ gaugeGroup Y := by
      simpa only [one_mul] using exp_mem_gaugeGroup hϑs.neg 1
    have h4 := gauge_inv_gauge (he := e.isFrame) hu0 ((hv n).mem_gaugeGroup t) (c n t)
    have h5 : (fun y => (Complex.exp (θ n t y * Complex.I))⁻¹) =
        fun y => Complex.exp ((-θ n t y : ℝ) * Complex.I) := funext fun y => by
      rw [← Complex.exp_neg]
      simp
    rw [h5] at h4
    have h6 : (fun y => Complex.exp ((-ϑ t y + -f₀ y : ℝ) * Complex.I)) = fun y =>
        Complex.exp ((-ϑ t y : ℝ) * Complex.I) * Complex.exp ((-f₀ y : ℝ) * Complex.I) :=
      funext fun y => by rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [h4, h6, ← gauge_gauge_point hu0 hg₀ h3] at hn
    exact ⟨(fieldNorm_mono (Nat.zero_le 2) _).trans_lt hn.1, hn.2⟩
  · have hR : 0 ≤ fieldNorm e.toFun 2 c₀.toPair := Real.sqrt_nonneg _
    have h3 : 0 < r / (2 + fieldNorm e.toFun 2 c₀.toPair) := by positivity
    filter_upwards [h1 ht h3, hf₀' (r / 2) (half_pos hr), IsCoulombPath.eventually_jetNorm_lt hj hv
      hγv.contMDiff hw.isSmoothFamily hϑd hl ht (half_pos hr)] with n h4 h5 h6
    constructor
    · have h7 := isNear_of_toPair (m := 2) e.isFrame hc ((h.isConfiguration n t).gauge hn
        ((hv n).mem_gaugeGroup t) hu0) (by
          rw [hcw]
          exact (fieldNorm_mono (by omega) _).trans_lt h4) le_rfl
      rwa [mul_div_cancel₀ r (by positivity)] at h7
    · have hθs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ n t) := contMDiff_slice (hv n).contMDiff t
      have h7 : (fun y => -θ n t y) - (fun y => -ϑ t y + -f₀ y) = fun y =>
          (-ContinuousLinearMap.id ℝ ℝ)
            ((θ n t - ϑ t - (θ n 0 - ϑ 0) + (θ n 0 - f₀)) y) := funext fun y => by
        simp [hϑ0]
        ring
      have h8 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ n t - ϑ t - (θ n 0 - ϑ 0)) :=
        ((hθs t).sub hϑs).sub ((hθs 0).sub (contMDiff_slice hγv.contMDiff 0))
      have h8' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ n 0 - f₀) := (hθs 0).sub hf₀
      have h9 := jetNorm_clm_le e.isFrame (-ContinuousLinearMap.id ℝ ℝ) (2 + 1) (h8.add h8')
      rw [norm_neg, ContinuousLinearMap.norm_id, one_mul] at h9
      have h10 := jetNorm_add_le e.isFrame (2 + 1) h8 h8'
      have h11 := jetNorm_mono (e := e.toFun) (show 2 + 1 ≤ m + 2 by omega)
        (θ n t - ϑ t - (θ n 0 - ϑ 0))
      have h12 := jetNorm_mono (e := e.toFun) (show 2 + 1 ≤ m + 1 + 2 by omega) (θ n 0 - f₀)
      rw [h7]
      exact h9.trans_lt (h10.trans_lt (by linarith))

end MonopoleFloer
