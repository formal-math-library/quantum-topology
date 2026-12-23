/-
The shrinking product of a circle and a round sphere.
-/
import Canon.Lemmas.Links3.RicciFlow.PuncturedSpace
import Canon.Lemmas.Links3.RicciFlow.ShrinkingCylinder
import Canon.Lemmas.Links3.Riemannian.IdentityChart
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.SpaceForm
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitFlow
import Canon.Published3.Riemannian.SectionalCurvatureIn
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The shrinking product of a circle and a sphere

The shrinking cylinder is invariant under the dilations of `ℝ³`. So it gives a Ricci flow on the
quotient of `ℝ³` without the origin by the powers of one dilation, which is the product of a circle
and a two-sphere.

* `Published3.RicciFlow.SphereTimesCircle c`: the quotient by the dilation by the factor `c`.
* `Published3.RicciFlow.SphereTimesCircle.metric c t`: its metric at the time `t`, a Ricci flow.
* `Published3.RicciFlow.SphereTimesCircle.isNeckCentre_metric`: if the circle is long, then every
  point is the centre of a neck.
* `Published3.RicciFlow.SphereTimesCircle.not_hasConstantCurvature`: it has no metric of constant
  positive curvature.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set Riemannian.Coord

set_option maxSynthPendingDepth 3

namespace Published3.RicciFlow

open _root_.Riemannian (PullsBackNear IsRicciFlowOn)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.Riemannian.StandardCap (stretch stretch_ne_zero stretchFactor)

variable {t c : ℝ} {y z : Space 3}

/-! ### The shrinking cylinder -/

/-- Dilations are isometries of the shrinking cylinder. -/
theorem shrinkingCylinder_smul (hc : c ≠ 0) (hy : y ≠ 0) (u v : Space 3) :
    shrinkingCylinder t (c • y) (c • u) (c • v) = shrinkingCylinder t y u v := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  simp only [shrinkingCylinder_apply t (smul_ne_zero hc hy), shrinkingCylinder_apply t hy,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- The derivative of a dilation. -/
theorem hasFDerivAt_smul (c : ℝ) (y : Space 3) :
    HasFDerivAt (fun z : Space 3 => c • z) (c • ContinuousLinearMap.id ℝ (Space 3)) y :=
  (hasFDerivAt_id y).const_smul c

/-- The shrinking cylinder is its own pullback by a dilation. -/
theorem pullsBackNear_smul (hc : c ≠ 0) (hy : y ≠ 0) :
    PullsBackNear (shrinkingCylinder t) (shrinkingCylinder t) (fun z => c • z) y := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz u v
  rw [(hasFDerivAt_smul c z).fderiv]
  exact (shrinkingCylinder_smul hc hz u v).symm

/-- **The shrinking cylinder is a Ricci flow**, here between the times `-1` and `1/2`. -/
theorem isFlowOn_shrinkingCylinder {U : Set (Space 3)} (hU : IsOpen U) (hU0 : ∀ y ∈ U, y ≠ 0) :
    IsFlowOn (fun t => shrinkingCylinder (min t (1 / 2))) (Icc (-1) (1 / 2)) U where
  isMetricOn t :=
    have h := isMetricOn_shrinkingCylinder ((min_le_right t (1 / 2)).trans_lt one_half_lt_one)
    ⟨hU, h.contDiffOn.mono hU0, h.symm, fun y hy => h.pos y (hU0 y hy)⟩
  contDiffOn := by
    refine ((_root_.Riemannian.Neck.isMetricOn_cylinder.contDiffOn.comp contDiffOn_snd
      fun p hp => hU0 _ hp.2).add (contDiffOn_fst.smul
        (_root_.Riemannian.StandardCap.contDiffOn_shrinking_rate.comp contDiffOn_snd
          fun p hp => hU0 _ hp.2))).congr fun p hp => ?_
    rw [min_eq_left hp.1.2, shrinkingCylinder_eq p.1 (hU0 _ hp.2)]
    rfl
  hasDerivWithinAt t ht y hy i j := by
    have hy0 := hU0 y hy
    have h1 (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) (1 / 2)) :
        gram (shrinkingCylinder (min s (1 / 2))) y i j =
          2 / ‖y‖ ^ 2 * (⟪(vec i : Space 3), vec j⟫ +
            s * (⟪y, vec i⟫ * ⟪y, vec j⟫ / ‖y‖ ^ 2 - ⟪(vec i : Space 3), vec j⟫)) := by
      rw [min_eq_left hs.2]
      refine (shrinkingCylinder_apply s hy0 _ _).trans ?_
      ring
    have h2 : ric (shrinkingCylinder (min t (1 / 2))) i j y =
        (⟪(vec i : Space 3), vec j⟫ - ⟪y, vec i⟫ * ⟪y, vec j⟫ / ‖y‖ ^ 2) / ‖y‖ ^ 2 :=
      ricci_shrinkingCylinder ((min_le_right t (1 / 2)).trans_lt one_half_lt_one) hy0 _ _
    rw [h2]
    refine HasDerivWithinAt.congr ?_ h1 (h1 t ht)
    refine ((((hasDerivWithinAt_id t _).mul_const _).const_add _).const_mul _).congr_deriv ?_
    ring

/-- The shrinking cylinder is the round cylinder at the time `0`. -/
theorem shrinkingCylinder_zero : shrinkingCylinder 0 = roundCylinder := by
  funext y
  simp [shrinkingCylinder]

/-- The shrinking cylinder looks the same at all times: up to a stretch, its metrics from the time
`t` on are those from the time `0` on, multiplied by `1 - t`. -/
theorem shrinkingCylinder_stretch (ht : t ≤ 1) (s : ℝ) (hy : y ≠ 0) (u v : Space 3) :
    shrinkingCylinder (t + s * (1 - t)) (stretch √(1 - t) y) (fderiv ℝ (stretch √(1 - t)) y u)
        (fderiv ℝ (stretch √(1 - t)) y v) = (1 - t) * shrinkingCylinder s y u v := by
  have ha2 : √(1 - t) * √(1 - t) = 1 - t := Real.mul_self_sqrt (sub_nonneg.2 ht)
  rw [shrinkingCylinder_apply _ (stretch_ne_zero _ hy), shrinkingCylinder_apply _ hy,
    _root_.Riemannian.StandardCap.fderiv_stretch _ hy,
    _root_.Riemannian.StandardCap.fderiv_stretch _ hy, stretch]
  have hc0 : 0 < stretchFactor √(1 - t) y := Real.exp_pos _
  have hS : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_comm y u]
  generalize stretchFactor √(1 - t) y = f at hc0 ⊢
  generalize √(1 - t) = a at ha2 ⊢
  field_simp
  linear_combination (⟪y, u⟫ * ⟪y, v⟫) * ha2

/-- Standard necks are open. -/
theorem isOpen_standardNeck (ε : ℝ) : IsOpen (standardNeck ε) := by
  rw [standardNeck_eq_shell]
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

/-! ### The quotient by a dilation -/

/-- The infinite cyclic group that is generated by the dilation of `ℝ³` by the factor `c`. -/
def DilationGroup (_c : ℝ) : Type := Multiplicative ℤ

namespace DilationGroup

instance : Group (DilationGroup c) := inferInstanceAs (Group (Multiplicative ℤ))

/-- The exponent of a power of the dilation. -/
def exponent (k : DilationGroup c) : ℤ := Multiplicative.toAdd k

/-- A power of the dilation is determined by its exponent. -/
theorem exponent_injective : Function.Injective (exponent (c := c)) :=
  Multiplicative.toAdd.injective

variable [hc : Fact (1 < c)]

/-- The factor of the dilation is positive. -/
theorem factor_pos (c : ℝ) [hc : Fact (1 < c)] : 0 < c := one_pos.trans hc.out

noncomputable instance : MulAction (DilationGroup c) puncturedSpace where
  smul k a := ⟨c ^ k.exponent • (a : Space 3),
    smul_ne_zero (zpow_pos (factor_pos c) _).ne' a.2⟩
  one_smul a := Subtype.ext (by
    change c ^ (0 : ℤ) • (a : Space 3) = a
    rw [zpow_zero, one_smul])
  mul_smul k l a := Subtype.ext (by
    change c ^ (k.exponent + l.exponent) • (a : Space 3) =
      c ^ k.exponent • c ^ l.exponent • (a : Space 3)
    rw [smul_smul, zpow_add₀ (factor_pos c).ne'])

variable (k : DilationGroup c) (a : puncturedSpace)

/-- The action is by powers of the dilation. -/
theorem coe_smul : ((k • a : puncturedSpace) : Space 3) = c ^ k.exponent • (a : Space 3) := rfl

/-- The norms are multiplied by the powers of `c`. -/
theorem norm_smul : ‖((k • a : puncturedSpace) : Space 3)‖ = c ^ k.exponent * ‖(a : Space 3)‖ := by
  rw [coe_smul, _root_.norm_smul, Real.norm_of_nonneg (zpow_pos (factor_pos c) _).le]

/-- The action is smooth. -/
theorem contMDiff_smul : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun a : puncturedSpace => k • a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (contDiff_const_smul (c ^ k.exponent)).contMDiff.comp
    (contMDiff_subtype_val (U := puncturedSpace) (I := 𝓡 3))

instance : ContinuousConstSMul (DilationGroup c) puncturedSpace :=
  ⟨fun k => (contMDiff_smul k).continuous⟩

instance : IsCancelSMul (DilationGroup c) puncturedSpace :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun k a h => by
    have h1 := norm_smul k a
    rw [h] at h1
    have h2 : c ^ k.exponent = c ^ (0 : ℤ) := by
      rw [zpow_zero]
      exact (mul_eq_right₀ (norm_ne_zero_iff.2 a.2)).1 h1.symm
    exact exponent_injective (zpow_right_injective₀ (factor_pos c) hc.out.ne' h2)

instance : ProperlyDiscontinuousSMul (DilationGroup c) puncturedSpace := ⟨fun {K L} hK hL => by
  have hn (a : puncturedSpace) : ‖(a : Space 3)‖ ≠ 0 := norm_ne_zero_iff.2 a.2
  have hlog : Continuous fun a : puncturedSpace => Real.log ‖(a : Space 3)‖ :=
    continuous_subtype_val.norm.log hn
  obtain ⟨B, hB⟩ := (hK.union hL).exists_bound_of_continuousOn hlog.continuousOn
  refine ((finite_Icc (-⌈2 * B / Real.log c⌉) ⌈2 * B / Real.log c⌉).preimage
    exponent_injective.injOn).subset ?_
  rintro k ⟨_, ⟨a, ha, rfl⟩, hk⟩
  have h1 := abs_le.1 (hB a (Or.inl ha))
  have h2 := abs_le.1 (hB _ (Or.inr hk))
  have hlc := Real.log_pos hc.out
  simp only [norm_smul, Real.log_mul (zpow_pos (factor_pos c) _).ne' (hn a), Real.log_zpow] at h2
  have h3 : |(k.exponent : ℝ)| ≤ 2 * B / Real.log c := by
    rw [le_div_iff₀ hlc, ← abs_of_pos hlc, ← abs_mul, abs_le]
    constructor <;> linarith
  have h4 := abs_le.1 (h3.trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩⟩

end DilationGroup

instance : LocallyCompactSpace puncturedSpace := puncturedSpace.isOpen.locallyCompactSpace

/-- The **product of a circle and a two-sphere**, as the quotient of `ℝ³` without the origin by the
powers of the dilation by the factor `c`. -/
abbrev SphereTimesCircle (c : ℝ) [Fact (1 < c)] : Type :=
  MulAction.orbitRel.Quotient (DilationGroup c) puncturedSpace

namespace SphereTimesCircle

open DilationGroup (factor_pos)

variable [hc : Fact (1 < c)]

instance : IsManifold (𝓡 3) ∞ (SphereTimesCircle c) :=
  MulAction.isManifold_orbitRelQuotient DilationGroup.contMDiff_smul

variable (c) in
/-- The projection from `ℝ³`; the image of the origin is arbitrary. -/
noncomputable def mk (y : Space 3) : SphereTimesCircle c := Quotient.mk _ (toPunctured y)

/-- The projection on the punctured space. -/
theorem mk_coe (a : puncturedSpace) : mk c a = Quotient.mk _ a :=
  congrArg _ (toPunctured_of_ne a.2)

/-- The projection is a covering map away from the origin. -/
theorem isCoveringMap : IsCoveringMap (fun a : puncturedSpace => mk c a) := by
  rw [funext mk_coe]
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := DilationGroup c) (E := puncturedSpace)).isCoveringMap

/-- Every point comes from a point of `ℝ³` without the origin. -/
theorem surjective : Function.Surjective (fun a : puncturedSpace => mk c a) := by
  rw [funext mk_coe]
  exact Quotient.mk_surjective

/-- Two points have the same image if and only if a power of the dilation moves one to the other. -/
theorem mk_eq_mk_iff (hy : y ≠ 0) (hz : z ≠ 0) : mk c y = mk c z ↔ ∃ k : ℤ, z = c ^ k • y := by
  have h0 := (factor_pos c).ne'
  rw [mk, mk, toPunctured_of_ne hy, toPunctured_of_ne hz]
  refine Quotient.eq''.trans ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    have h1 : c ^ k.exponent • z = y := congrArg Subtype.val hk
    refine ⟨-k.exponent, ?_⟩
    rw [← h1, smul_smul, ← zpow_add₀ h0, neg_add_cancel, zpow_zero, one_smul]
  · rintro ⟨k, rfl⟩
    refine ⟨Multiplicative.ofAdd (-k), Subtype.ext ?_⟩
    change c ^ (-k) • c ^ k • y = y
    rw [smul_smul, ← zpow_add₀ h0, neg_add_cancel, zpow_zero, one_smul]

/-- The projection is smooth away from the origin. -/
theorem contMDiffAt_mk (hy : y ≠ 0) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (mk c) y :=
  (MulAction.isLocalDiffeomorph_quotientMk (G := DilationGroup c)
    DilationGroup.contMDiff_smul).contMDiff.contMDiffAt.comp y (contMDiffAt_toPunctured hy)

instance : CompactSpace (SphereTimesCircle c) := by
  have h0 := factor_pos c
  let K : Set (Space 3) := Metric.closedBall 0 c \ Metric.ball 0 1
  have hK : ∀ y ∈ K, y ≠ 0 := by
    rintro y ⟨-, hy⟩ rfl
    exact hy (Metric.mem_ball_self one_pos)
  refine ⟨(((isCompact_closedBall 0 c).diff Metric.isOpen_ball).image_of_continuousOn fun y hy =>
    (contMDiffAt_mk (hK y hy)).continuousAt.continuousWithinAt).of_isClosed_subset isClosed_univ
      fun x _ => ?_⟩
  obtain ⟨a, rfl⟩ := surjective x
  have ha : 0 < ‖(a : Space 3)‖ := norm_pos_iff.2 a.2
  obtain ⟨k, hk⟩ := exists_mem_Ico_zpow ha hc.out
  have h1 : ‖c ^ (-k) • (a : Space 3)‖ ∈ Ico 1 c := by
    rw [norm_smul, Real.norm_of_nonneg (zpow_pos h0 _).le, zpow_neg]
    have h2 := zpow_pos h0 k
    refine ⟨(one_le_inv_mul₀ h2).2 hk.1, (inv_mul_lt_iff₀ h2).2 ?_⟩
    rw [← zpow_add_one₀ h0.ne']
    exact hk.2
  have h3 : c ^ (-k) • (a : Space 3) ∈ K :=
    ⟨mem_closedBall_zero_iff.2 h1.2.le, fun h => (mem_ball_zero_iff.1 h).not_ge h1.1⟩
  exact ⟨_, h3, ((mk_eq_mk_iff a.2 (hK _ h3)).2 ⟨-k, rfl⟩).symm⟩

instance : ConnectedSpace (SphereTimesCircle c) := by
  have h : IsConnected ({0}ᶜ : Set (Space 3)) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp [← Module.finrank_eq_rank]) 0
  have : ConnectedSpace puncturedSpace := isConnected_iff_connectedSpace.1 h
  exact surjective.connectedSpace isCoveringMap.continuous

/-! ### The Ricci flow -/

/-- The charts are local inverses of the projection. -/
theorem chartAt_symm_eq (x : SphereTimesCircle c) (hy : y ∈ (chartAt (Space 3) x).target) :
    y ≠ 0 ∧ (chartAt (Space 3) x).symm y = mk c y := by
  have hloc : IsLocalHomeomorph (Quotient.mk _ : puncturedSpace → SphereTimesCircle c) := by
    rw [← funext mk_coe]
    exact isCoveringMap.isLocalHomeomorph
  rw [hloc.chartAt_chartedSpaceOfRightInverse
    (Quotient.mk_surjective (s := MulAction.orbitRel (DilationGroup c) puncturedSpace)
      ).hasRightInverse.choose_spec rfl x] at hy ⊢
  set a : puncturedSpace := (chartAt (Space 3) _).symm y
  have ha : (a : Space 3) = y := OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hy.1
  refine ⟨ha ▸ a.2, ?_⟩
  rw [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, hloc.localInverseAt_symm]
  exact (mk_coe (c := c) a).symm.trans (congrArg (mk c) ha)

/-- In a chart the projection is a power of the dilation. -/
theorem exists_chartAt_mk_eq (x : SphereTimesCircle c) (hy : y ≠ 0)
    (hx : mk c y ∈ (chartAt (Space 3) x).source) :
    ∃ k : ℤ, (fun w => chartAt (Space 3) x (mk c w)) =ᶠ[𝓝 y] fun w => c ^ k • w := by
  have hz := (chartAt (Space 3) x).map_source hx
  obtain ⟨k, hk⟩ := (mk_eq_mk_iff hy (chartAt_symm_eq x hz).1).1
    (((chartAt (Space 3) x).left_inv hx).symm.trans (chartAt_symm_eq x hz).2)
  refine ⟨k, ?_⟩
  filter_upwards [isOpen_compl_singleton.mem_nhds hy,
    (continuous_const_smul (c ^ k)).continuousAt.preimage_mem_nhds
      ((chartAt (Space 3) x).open_target.mem_nhds (hk ▸ hz))] with w hw hw'
  rw [(mk_eq_mk_iff hw (chartAt_symm_eq x hw').1).2 ⟨k, rfl⟩, ← (chartAt_symm_eq x hw').2,
    (chartAt _ x).right_inv hw']

/-- A Ricci flow that is the shrinking cylinder in every chart. -/
private theorem exists_isRicciFlowOn (c : ℝ) [Fact (1 < c)] :
    ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : SphereTimesCircle c => TangentSpace (𝓡 3) x),
      IsRicciFlowOn g (Icc (-1) (1 / 2)) ∧ ∀ t ∈ Icc (-1 : ℝ) (1 / 2), ∀ x : SphereTimesCircle c,
        ∀ y ∈ (chartAt (Space 3) x).target,
          chartMetric (g t).inner (chartAt (Space 3) x) y = shrinkingCylinder t y := by
  obtain ⟨g, hg, hgc⟩ := _root_.Riemannian.exists_isRicciFlowOn_of_charts
    (P := fun x : SphereTimesCircle c => (chartAt (Space 3) x).symm) (fun x => by simp)
    (iUnion_eq_univ_iff.2 fun x => ⟨x, mem_chart_source _ x⟩)
    (fun _ t => shrinkingCylinder (min t (1 / 2))) (ordConnected_Icc (a := (-1 : ℝ)) (b := 1 / 2))
    ⟨-1, ⟨le_rfl, by norm_num⟩, 1 / 2, ⟨by norm_num, le_rfl⟩, by norm_num⟩
    (fun x => isFlowOn_shrinkingCylinder (chartAt _ x).open_target
      fun y hy => (chartAt_symm_eq x hy).1)
    fun t ht a b y hy hyb => by
      have hy' : y ∈ (chartAt (Space 3) a).target := hy
      obtain ⟨hy0, h1⟩ := chartAt_symm_eq a hy'
      obtain ⟨k, hk⟩ := exists_chartAt_mk_eq b hy0 (h1 ▸ hyb)
      refine (pullsBackNear_smul (zpow_pos (factor_pos c) k).ne' hy0).congr ?_
      filter_upwards [(chartAt _ a).open_target.mem_nhds hy', hk] with w hw hw'
      rw [← hw', ← (chartAt_symm_eq a hw).2]
      rfl
  refine ⟨g, hg, fun t ht x y hy => (hgc t ht x y hy).trans ?_⟩
  rw [min_eq_left ht.2]

/-- **The shrinking metrics** on the product of a circle and a two-sphere. -/
noncomputable def metric (c : ℝ) [Fact (1 < c)] :
    ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : SphereTimesCircle c => TangentSpace (𝓡 3) x) :=
  (exists_isRicciFlowOn c).choose

/-- The shrinking metrics are a Ricci flow. -/
theorem isRicciFlowOn_metric (c : ℝ) [Fact (1 < c)] :
    IsRicciFlowOn (metric c) (Icc (-1) (1 / 2)) :=
  (exists_isRicciFlowOn c).choose_spec.1

/-- In the charts they are the shrinking cylinder. -/
theorem chartMetric_metric (ht : t ∈ Icc (-1 : ℝ) (1 / 2)) (x : SphereTimesCircle c)
    (hy : y ∈ (chartAt (Space 3) x).target) :
    chartMetric (metric c t).inner (chartAt (Space 3) x) y = shrinkingCylinder t y :=
  (exists_isRicciFlowOn c).choose_spec.2 t ht x y hy

/-- The projection, after a dilation, pulls them back to the shrinking cylinder. -/
theorem pullbackMetric_metric (ht : t ∈ Icc (-1 : ℝ) (1 / 2)) {r : ℝ} (hr : r ≠ 0) (hy : y ≠ 0) :
    Riemannian.pullbackMetric (metric c t) (fun z => mk c (r • z)) y = shrinkingCylinder t y := by
  have hry : r • y ≠ 0 := smul_ne_zero hr hy
  obtain ⟨k, hk⟩ := exists_chartAt_mk_eq (mk c (r • y)) hry (mem_chart_source _ _)
  have hk0 : c ^ k * r ≠ 0 := mul_ne_zero (zpow_pos (factor_pos c) k).ne' hr
  have hk' : (fun w => chartAt (Space 3) (mk c (r • y)) (mk c (r • w))) =ᶠ[𝓝 y]
      fun w => (c ^ k * r) • w :=
    ((continuous_const_smul r).tendsto y |>.eventually hk).mono fun w hw =>
      hw.trans (mul_smul _ _ w).symm
  let G (z : Space 3) : TangentSpace (𝓡 3) z →L[ℝ] TangentSpace (𝓡 3) z →L[ℝ] ℝ :=
    Riemannian.pullbackMetric (F := Space 3) (metric c t) (fun z => mk c (r • z)) z
  have hp := (_root_.Riemannian.pullsBackNear_chartMetric_comap G (metric c t).inner
    (f := fun z => mk c (r • z)) (y := y) (chart_mem_atlas _ y) (chart_mem_atlas _ (mk c (r • y)))
    (mem_univ y) (mem_chart_source _ _) isOpen_compl_singleton hy
    (fun z hz => ((contMDiffAt_mk (smul_ne_zero hr hz)).comp z
      (contDiff_const_smul r).contMDiff.contMDiffAt).contMDiffWithinAt) fun _ _ _ _ => rfl).2
  have hp' : PullsBackNear (Riemannian.pullbackMetric (metric c t) (fun z => mk c (r • z)))
      (chartMetric (metric c t).inner (chartAt (Space 3) (mk c (r • y))))
      (fun w => (c ^ k * r) • w) y := by
    rw [← IdentityChart.chartMetric_chartAt
      (Riemannian.pullbackMetric (metric c t) (fun z => mk c (r • z))) y]
    exact hp.congr hk'.symm
  have hk1 : chartAt (Space 3) (mk c (r • y)) (mk c (r • y)) = (c ^ k * r) • y := hk'.self_of_nhds
  have h1 := chartMetric_metric ht (mk c (r • y)) (y := (c ^ k * r) • y)
    (hk1 ▸ (chartAt _ (mk c (r • y))).map_source (mem_chart_source _ _))
  ext u v
  rw [hp'.self_of_nhds u v, (hasFDerivAt_smul _ y).fderiv, ← shrinkingCylinder_smul hk0 hy]
  exact congrArg (fun B : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ =>
    B ((c ^ k * r) • u) ((c ^ k * r) • v)) h1

/-- Their scalar curvature is `1/(1 - t)`. -/
theorem scalarCurvatureAt_metric (ht : t ∈ Icc (-1 : ℝ) (1 / 2)) (x : SphereTimesCircle c) :
    Riemannian.scalarCurvatureAt (metric c t) x = 1 / (1 - t) := by
  have hx := (chartAt (Space 3) x).map_source (mem_chart_source _ x)
  have hx0 : chartAt (Space 3) x x ≠ 0 := (chartAt_symm_eq x hx).1
  have ht1 : t < 1 := ht.2.trans_lt one_half_lt_one
  have hm := _root_.Riemannian.isMetricOn_chartMetric (metric c t) (chart_mem_atlas (Space 3) x)
  have hp : PullsBackNear (chartMetric (metric c t).inner (chartAt (Space 3) x))
      (shrinkingCylinder t) id (chartAt (Space 3) x x) :=
    (_root_.Riemannian.pullsBackNear_id _ _).congr_left (Filter.eventually_of_mem
      ((chartAt (Space 3) x).open_target.mem_nhds hx) fun y hy => chartMetric_metric ht x hy)
  rw [Riemannian.scalarCurvatureAt, ← scal_eq_scalarCurvature hm hx,
    scal_pullback hm (isMetricOn_shrinkingCylinder ht1) hx hx0 contDiffAt_id hp, id_eq,
    scal_eq_scalarCurvature (isMetricOn_shrinkingCylinder ht1) hx0]
  exact scalarCurvature_shrinkingCylinder ht1 hx0

/-- If the circle is long, then a standard neck of the cylinder is embedded. -/
theorem injOn_mk {ε r : ℝ} (hε : √2 / ε ≤ Real.log c) (hr : r ≠ 0) :
    InjOn (fun z => mk c (r • z)) (standardNeck ε) := fun y hy z hz h => by
  obtain ⟨k, hk⟩ := (mk_eq_mk_iff (smul_ne_zero hr hy.1) (smul_ne_zero hr hz.1)).1 h
  have hz' : z = c ^ k • y := smul_right_injective _ hr (hk.trans (smul_comm _ _ _))
  have h1 := hz.2
  have h2 := hy.2
  rw [hz', norm_smul, Real.norm_of_nonneg (zpow_pos (factor_pos c) k).le,
    Real.log_mul (zpow_pos (factor_pos c) k).ne' (norm_ne_zero_iff.2 hy.1), Real.log_zpow] at h1
  have h3 : |k * Real.log c| ≤ |k * Real.log c + Real.log ‖y‖| + |Real.log ‖y‖| := by
    simpa using abs_sub (k * Real.log c + Real.log ‖y‖) (Real.log ‖y‖)
  have h4 : √2 * |k * Real.log c| < √2 * (√2 / ε) := by
    have h5 : √2 * (√2 / ε) = 1 / ε + 1 / ε := by
      rw [mul_div_assoc', Real.mul_self_sqrt zero_le_two]
      ring
    rw [h5]
    refine (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg 2)).trans_lt ?_
    rw [mul_add]
    exact add_lt_add h1 h2
  have hlc := Real.log_pos hc.out
  have h6 := (lt_of_mul_lt_mul_left h4 (Real.sqrt_nonneg 2)).trans_le hε
  rw [abs_mul, abs_of_pos hlc, mul_lt_iff_lt_one_left hlc] at h6
  have h7 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
  rw [hz', h7, zpow_zero, one_smul]

/-! ### Necks -/

/-- The pullback of a metric by a composition. -/
theorem pullbackMetric_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) {f : Space 3 → M} {τ : Space 3 → Space 3}
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (τ y)) (hτ : DifferentiableAt ℝ τ y) (u v : Space 3) :
    Riemannian.pullbackMetric g (f ∘ τ) y u v =
      Riemannian.pullbackMetric g f (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v) := by
  have h : mfderiv (𝓡 3) (𝓡 3) (f ∘ τ) y = (mfderiv (𝓡 3) (𝓡 3) f (τ y)).comp (fderiv ℝ τ y) := by
    rw [mfderiv_comp y hf hτ.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  simp only [Riemannian.pullbackMetric, h]
  rfl

/-- A contracting stretch maps a standard neck into itself. -/
theorem stretch_mem_standardNeck {ε a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hy : y ∈ standardNeck ε) :
    stretch a y ∈ standardNeck ε := by
  refine ⟨stretch_ne_zero a hy.1, lt_of_le_of_lt ?_ hy.2⟩
  have h := _root_.Riemannian.StandardCap.log_norm_sq_stretch a hy.1
  simp only [Real.log_pow, Nat.cast_ofNat] at h
  have h1 : Real.log ‖stretch a y‖ = a * Real.log ‖y‖ := by linarith
  rw [h1, abs_mul, abs_of_nonneg ha]
  gcongr
  exact mul_le_of_le_one_left (abs_nonneg _) ha1

/-- **Necks.** If the circle is long, then at each time `t ≥ 0` every point lies on the middle sphere
of an embedded neck. There the metrics between the times `t - (1 - t)` and `t` are `1 - t` times those
of the shrinking cylinder between the times `-1` and `0`. -/
theorem exists_neck {ε : ℝ} (hc : √2 / ε ≤ Real.log c) (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (x : SphereTimesCircle c) : ∃ φ : Space 3 → SphereTimesCircle c,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (standardNeck ε) ∧ InjOn φ (standardNeck ε) ∧
        (∃ y, ‖y‖ = 1 ∧ φ y = x) ∧ ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ≠ 0,
          Riemannian.pullbackMetric (metric c (t + s * (1 - t))) φ y =
            (1 - t) • shrinkingCylinder s y := by
  obtain ⟨a, rfl⟩ := surjective x
  have hr : ‖(a : Space 3)‖ ≠ 0 := norm_ne_zero_iff.2 a.2
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have hs0 : 0 < √(1 - t) := Real.sqrt_pos.2 ht1
  have hs1 : √(1 - t) ≤ 1 := Real.sqrt_le_one.2 (by linarith [ht.1])
  have hmk (z : Space 3) (hz : z ≠ 0) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => mk c (‖(a : Space 3)‖ • z)) z :=
    (contMDiffAt_mk (smul_ne_zero hr hz)).comp z (contDiff_const_smul _).contMDiff.contMDiffAt
  have hst (z : Space 3) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (stretch √(1 - t)) z :=
    (_root_.Riemannian.StandardCap.contDiffOn_stretch_slice _).contDiffAt
      (isOpen_compl_singleton.mem_nhds hz)
  refine ⟨(fun z => mk c (‖(a : Space 3)‖ • z)) ∘ stretch √(1 - t), fun z hz =>
    ((hmk _ (stretch_ne_zero _ hz.1)).comp z (hst z hz.1).contMDiffAt).contMDiffWithinAt,
    (injOn_mk hc hr).comp ((_root_.Riemannian.StandardCap.injOn_stretch hs0.ne').mono
      fun z hz => hz.1) fun z hz => stretch_mem_standardNeck hs0.le hs1 hz,
    ⟨‖(a : Space 3)‖⁻¹ • a, ?_⟩, fun s hs z hz => ?_⟩
  · have h : ‖‖(a : Space 3)‖⁻¹ • (a : Space 3)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr]
    refine ⟨h, ?_⟩
    rw [Function.comp_apply, stretch, stretchFactor, h]
    simp [smul_smul, hr]
  · have ht' : t + s * (1 - t) ∈ Icc (-1 : ℝ) (1 / 2) := by
      constructor <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
    ext u v
    rw [pullbackMetric_comp _ ((hmk _ (stretch_ne_zero √(1 - t) hz)).mdifferentiableAt (by simp))
      ((hst z hz).differentiableAt (by simp)), pullbackMetric_metric ht' hr (stretch_ne_zero _ hz),
      shrinkingCylinder_stretch (by linarith) s hz]
    rfl

/-- In particular every point is the centre of a neck. -/
theorem isNeckCentre_metric {ε : ℝ} (hε : 0 < ε) (hc : √2 / ε ≤ Real.log c)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (x : SphereTimesCircle c) :
    IsNeckCentre (metric c t) ε x := by
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_neck hc ht x
  refine ⟨(1 - t)⁻¹, φ, ⟨hε, inv_pos.2 ht1, h1, h2, fun z hz k _ => ?_⟩, h3⟩
  have h : (fun z => (1 - t)⁻¹ • Riemannian.pullbackMetric (metric c t) φ z - roundCylinder z)
      =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz.1] with w hw
    have h5 := h4 0 (by norm_num) w hw
    rw [zero_mul, add_zero] at h5
    rw [h5, inv_smul_smul₀ ht1.ne', shrinkingCylinder_zero, sub_self]
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
  simpa using hε.le

/-! ### No constant positive curvature -/

/-- The product of a circle and a two-sphere has no metric of constant positive curvature: its
universal covering would be a sphere, but it is not compact. -/
theorem not_hasConstantCurvature {κ : ℝ} (hκ : 0 < κ)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : SphereTimesCircle c => TangentSpace (𝓡 3) x)) :
    ¬ _root_.Riemannian.HasConstantCurvature g κ := fun hg => by
  obtain ⟨-, -, -, p, -, hp, -⟩ :=
    _root_.Riemannian.SphereGeometry.isSphericalSpaceForm_of_hasConstantCurvature
      (by norm_num) hκ hg
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1
  have : SimplyConnectedSpace S := EuclideanSpace.simplyConnectedSpace_sphere (by norm_num)
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  let a : S := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
  obtain ⟨b, hb⟩ := surjective (p a)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap.existsUnique_continuousMap_lifts
    ⟨p, hp.contMDiff.continuous⟩ a b hb
  have hF' : IsLocalHomeomorph F := .of_comp (by rw [hF]; exact hp.isLocalHomeomorph)
    isCoveringMap.isLocalHomeomorph F.continuous
  have : ConnectedSpace puncturedSpace := isConnected_iff_connectedSpace.1
    (isConnected_compl_singleton_of_one_lt_rank (by simp [← Module.finrank_eq_rank]) 0)
  have h1 : range F = univ := IsClopen.eq_univ
    ⟨(isCompact_range F.continuous).isClosed, hF'.isOpenMap.isOpen_range⟩ ⟨_, a, rfl⟩
  obtain ⟨B, hB⟩ := (h1 ▸ isCompact_range F.continuous).exists_bound_of_continuousOn
    (f := (Subtype.val : puncturedSpace → Space 3)) continuous_subtype_val.continuousOn
  have h2 := hB ⟨EuclideanSpace.single 0 (|B| + 1), by simp; positivity⟩ (mem_univ _)
  rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)] at h2
  linarith [le_abs_self B]

/-- In other words, its sectional curvatures are not all equal to a positive number. -/
theorem not_sectionalCurvatureIn {κ : ℝ} (hκ : 0 < κ)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : SphereTimesCircle c => TangentSpace (𝓡 3) x)) :
    ¬ Riemannian.SectionalCurvatureIn g univ {κ} := fun h =>
  not_hasConstantCurvature hκ g <| _root_.Riemannian.hasConstantCurvature_of_ricciTensor_eq g
    fun x v => by
      have hx := chart_mem_atlas (Space 3) x
      refine (_root_.Riemannian.ricciTensor_eq_ricci g hx (mem_chart_source _ x) v v).trans
        (((_root_.Riemannian.isMetricOn_chartMetric g hx).ricci_eq
          ((chartAt (Space 3) x).map_source (mem_chart_source _ x)) (h x (mem_univ x)) _ _).trans
            ((congrArg (_ * ·) (_root_.Riemannian.chartMetric_form_mfderiv g.inner hx
              (mem_chart_source _ x) v v)).trans ?_))
      push_cast
      ring

end SphereTimesCircle

end Published3.RicciFlow
