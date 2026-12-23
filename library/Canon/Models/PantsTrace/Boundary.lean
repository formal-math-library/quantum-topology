import Canon.Models.PantsTrace.Lemmas

open Set Function Metric Topology Module Manifold PlaneCircles
open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "HM" => ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)

namespace PantsTrace

/-- The inverse of a collar chart about `c` with direction `u`: `(t, m) ↦ c + √(m - t²) u + t u^⊥`,
where `t` is the tangential coordinate and `m` the squared distance to `c`. -/
def collarInv (c u : E2) (t m : ℝ) : E2 := c + (√(m - t ^ 2) • u + t • perp u)

/-- For a unit `u`, `‖v‖² - ⟪v, u^⊥⟫² = ⟪v, u⟫²`. -/
theorem norm_sq_sub_inner_perp {u : E2} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (v : E2) :
    ‖v‖ ^ 2 - inner ℝ v (perp u) ^ 2 = inner ℝ v u ^ 2 := by
  rw [norm_sq_coords, inner_coords, inner_coords, perp_zero, perp_one]
  linear_combination (-(v 0 ^ 2 + v 1 ^ 2)) * hu

/-- The collar inverse recovers a point `q` with `⟪q - c, u⟫ > 0` from its tangential
coordinate and its squared distance to `c`. -/
theorem collarInv_eq {c u q : E2} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hq : 0 < inner ℝ (q - c) u) :
    collarInv c u (inner ℝ (q - c) (perp u)) (‖q - c‖ ^ 2) = q := by
  rw [inner_coords] at hq
  rw [collarInv, norm_sq_sub_inner_perp hu, Real.sqrt_sq (by rw [inner_coords]; exact hq.le),
    inner_coords, inner_coords]
  refine ext2 ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, perp_zero,
      perp_one]
  · linear_combination (q 0 - c 0) * hu
  · linear_combination (q 1 - c 1) * hu

/-- The collar inverse is smooth where the square root has a positive argument. -/
theorem contDiffAt_collarInv (c u : E2) {f g : E1 × E1 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {y : E1 × E1} (hy : g y - f y ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => collarInv c u (f y) (g y)) y := by
  unfold collarInv
  have hs : ContDiffAt ℝ ∞ (fun y => √(g y - f y ^ 2)) y :=
    (hg.contDiffAt.sub (hf.contDiffAt.pow 2)).sqrt hy
  exact contDiffAt_const.add ((hs.smul contDiffAt_const).add (hf.contDiffAt.smul contDiffAt_const))

/-- A nonzero `chartDir p` is a unit vector. -/
theorem chartDir_sq {p : E2} (h : chartDir p ≠ 0) : chartDir p 0 ^ 2 + chartDir p 1 ^ 2 = 1 := by
  have hw : p - kindCentre (chartKind p) ≠ 0 := by
    intro hw
    apply h
    rw [chartDir, hw, smul_zero]
  rw [← norm_sq_coords, chartDir, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), one_pow]

/-- `chartDir p` is a unit vector once some `⟪v, chartDir p⟫` is positive. -/
theorem chartDir_sq_of_inner {p v : E2} (h : 0 < inner ℝ v (chartDir p)) :
    chartDir p 0 ^ 2 + chartDir p 1 ^ 2 = 1 := by
  refine chartDir_sq fun hu => ?_
  rw [hu, inner_zero_right] at h
  exact lt_irrefl _ h

/-- The planar inverse of a chart formula of the given kind with direction `u`. -/
def invOfKind (k : ChartKind) (u : E2) (y : E1 × E1) : E2 :=
  match k with
  | .outer => collarInv 0 u (y.1 0) (R ^ 2 - y.2 0)
  | .right => collarInv cP u (y.1 0) (y.2 0 + 1)
  | .left => collarInv cM u (y.1 0) (y.2 0 + 1)
  | .inner => pt (y.1 0) (y.2 0 - 6)

/-- The planar inverse of the chart formula at `p`. -/
def invFormula (p : E2) : E1 × E1 → E2 := invOfKind (chartKind p) (chartDir p)

/-- `invFormula p` inverts `chartFormula p` on the chart source. -/
theorem invFormula_chartFormula {p q : E2} (hq : q ∈ chartSrc p) :
    invFormula p (chartFormula p q) = q := by
  unfold invFormula chartFormula
  unfold chartSrc at hq
  rcases hk : chartKind p with _ | _ | _ | _ <;> simp only [hk] at hq ⊢ <;>
    simp only [invOfKind, single0_apply]
  · have h := collarInv_eq (c := 0) (chartDir_sq_of_inner hq.2.1) (by rw [sub_zero]; exact hq.2.1)
    rw [sub_zero] at h
    rw [sub_sub_cancel]
    exact h
  · rw [sub_add_cancel]
    exact collarInv_eq (chartDir_sq_of_inner hq.2.1) hq.2.1
  · rw [sub_add_cancel]
    exact collarInv_eq (chartDir_sq_of_inner hq.2.1) hq.2.1
  · refine ext2 ?_ ?_
    · rw [pt_zero]
    · rw [pt_one, add_sub_cancel_right]

/-- `invFormula p` is smooth at the chart image of every point of the chart source. -/
theorem contDiffAt_invFormula {p q : E2} (hq : q ∈ chartSrc p) :
    ContDiffAt ℝ ∞ (invFormula p) (chartFormula p q) := by
  unfold invFormula chartFormula
  unfold chartSrc at hq
  rcases hk : chartKind p with _ | _ | _ | _ <;> simp only [hk] at hq ⊢
  · refine contDiffAt_collarInv 0 _ (f := fun y => y.1 0) (g := fun y => R ^ 2 - y.2 0)
      contDiff_fst0 (contDiff_const.sub contDiff_snd0) ?_
    rw [single0_apply, single0_apply, sub_sub_cancel,
      norm_sq_sub_inner_perp (chartDir_sq_of_inner hq.2.1)]
    exact (pow_pos hq.2.1 2).ne'
  · refine contDiffAt_collarInv cP _ (f := fun y => y.1 0) (g := fun y => y.2 0 + 1)
      contDiff_fst0 (contDiff_snd0.add contDiff_const) ?_
    rw [single0_apply, single0_apply, sub_add_cancel,
      norm_sq_sub_inner_perp (chartDir_sq_of_inner hq.2.1)]
    exact (pow_pos hq.2.1 2).ne'
  · refine contDiffAt_collarInv cM _ (f := fun y => y.1 0) (g := fun y => y.2 0 + 1)
      contDiff_fst0 (contDiff_snd0.add contDiff_const) ?_
    rw [single0_apply, single0_apply, sub_add_cancel,
      norm_sq_sub_inner_perp (chartDir_sq_of_inner hq.2.1)]
    exact (pow_pos hq.2.1 2).ne'
  · have h : ContDiff ℝ ∞ (fun y : E1 × E1 => y.1 0 • eX + (y.2 0 - 6) • eY) :=
      (contDiff_fst0.smul contDiff_const).add ((contDiff_snd0.sub contDiff_const).smul
        contDiff_const)
    exact h.contDiffAt

/-- Every chart formula is a smooth map `ℝ² → ℝ¹ × ℝ¹`. -/
theorem contDiff_chartFormula (p : E2) : ContDiff ℝ ∞ (chartFormula p) := by
  have hs : ∀ c : E2, ContDiff ℝ ∞ (fun q : E2 => ‖q - c‖ ^ 2) := fun c =>
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hi : ∀ c w : E2, ContDiff ℝ ∞ (fun q : E2 => inner ℝ (q - c) w) := fun c w =>
    (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  unfold chartFormula
  rcases chartKind p with _ | _ | _ | _
  · exact (contDiff_single0 ((contDiff_id.inner ℝ contDiff_const))).prodMk
      (contDiff_single0 (contDiff_const.sub (contDiff_norm_sq ℝ)))
  · exact (contDiff_single0 (hi _ _)).prodMk
      (contDiff_single0 ((hs _).sub contDiff_const))
  · exact (contDiff_single0 (hi _ _)).prodMk
      (contDiff_single0 ((hs _).sub contDiff_const))
  · exact (contDiff_single0 (contDiff_c2 0)).prodMk
      (contDiff_single0 ((contDiff_c2 1).add contDiff_const))

/-- The norm of the centre `cP`. -/
theorem norm_cP : ‖cP‖ = a := by
  rw [cP, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [a])]
  simp only [eX, PiLp.norm_single, norm_one, mul_one]

/-- The norm of the centre `cM`. -/
theorem norm_cM : ‖cM‖ = a := by
  rw [cM, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num [a])]
  simp only [eX, PiLp.norm_single, norm_one, mul_one]

/-- Membership in the three circles. -/
theorem mem_boundarySet_iff (p : E2) :
    p ∈ boundarySet ↔ ‖p‖ = R ∨ dist p cP = 1 ∨ dist p cM = 1 := by
  rw [boundarySet, mem_union, mem_union, mem_sphere, mem_sphere, mem_sphere, dist_zero_right,
    or_assoc]

/-- A point of the pants lies on the three circles iff the second coordinate of its own chart
formula vanishes. -/
theorem chartFormula_self_eq_zero_iff {p : E2} (hp : p ∈ pantsSet) :
    (chartFormula p p).2 0 = 0 ↔ p ∈ boundarySet := by
  have hpa : ‖p‖ ≤ R := hp.1
  have h1P : 1 ≤ dist p cP := hp.2.1
  have h1M : 1 ≤ dist p cM := hp.2.2
  have hPM : dist cP cM = 2 * a := by
    have hX : ‖eX‖ = 1 := by simp only [eX, PiLp.norm_single, norm_one]
    rw [dist_eq_norm, cP, cM, ← sub_smul, norm_smul, Real.norm_eq_abs, hX,
      abs_of_pos (by norm_num [a])]
    ring
  have tP := dist_triangle cP p cM
  have tM := dist_triangle cM p cP
  rw [dist_comm cP p] at tP
  rw [dist_comm cM p, dist_comm cM cP] at tM
  have nP : ‖p‖ ≤ dist p cP + a := by
    rw [← norm_cP, dist_eq_norm]
    exact norm_le_norm_sub_add p cP
  have nM : ‖p‖ ≤ dist p cM + a := by
    rw [← norm_cM, dist_eq_norm]
    exact norm_le_norm_sub_add p cM
  have hR : R = 5 := rfl
  have ha : a = 6 / 5 := rfl
  rw [mem_boundarySet_iff]
  unfold chartFormula
  rcases hk : chartKind p with _ | _ | _ | _ <;> simp only [single0_apply]
  ·
    unfold chartKind at hk
    split_ifs at hk with h4
    constructor
    · intro h
      left
      nlinarith [norm_nonneg p]
    · rintro (h | h | h)
      · rw [h, sub_self]
      · linarith
      · linarith
  ·
    unfold chartKind at hk
    split_ifs at hk with h4 hd
    rw [← dist_eq_norm]
    constructor
    · intro h
      right; left
      nlinarith [dist_nonneg (x := p) (y := cP)]
    · rintro (h | h | h)
      · linarith
      · rw [h]; norm_num
      · linarith
  ·
    unfold chartKind at hk
    split_ifs at hk with h4 hd hd'
    rw [← dist_eq_norm]
    constructor
    · intro h
      right; right
      nlinarith [dist_nonneg (x := p) (y := cM)]
    · rintro (h | h | h)
      · linarith
      · linarith
      · rw [h]; norm_num
  ·
    unfold chartKind at hk
    split_ifs at hk with h4 hd hd'
    have h16 : p 1 ^ 2 ≤ 16 := by
      have := norm_sq_coords p
      nlinarith [norm_nonneg p, sq_nonneg (p 0)]
    constructor
    · intro h
      nlinarith
    · rintro (h | h | h) <;> linarith

/-- The smoothness order `∞` is nonzero. -/
theorem infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by
  simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]

/-- The planar pants are compact. -/
theorem isCompact_pantsSet : IsCompact pantsSet := by
  refine (isCompact_closedBall (0 : E2) R).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  · intro w hw
    rw [mem_closedBall, dist_zero_right]
    exact hw.1

/-- `Pants` is a compact space. -/
theorem compactSpace_pants : CompactSpace Pants :=
  isCompact_iff_compactSpace.1 isCompact_pantsSet

/-- `Pants` is Hausdorff, as a subspace of `ℝ²`. -/
theorem t2Space_pants : T2Space Pants := inferInstance

/-- The boundary of the model `ℝ¹ × [0, ∞)` is where the second coordinate vanishes. -/
theorem frontier_range_model :
    frontier (range (𝓑 1)) = {y : E1 × E1 | y.2 0 = 0} := by
  rw [ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ,
    frontier_univ_prod_eq, frontier_range_modelWithCornersEuclideanHalfSpace]
  ext y
  simp only [mem_prod, mem_univ, true_and]
  exact eq_comm

section Charts

variable [ChartedSpace HM Pants]

/-- Every point lies in the planar source of its own chart. -/
theorem mem_chartSrc_self (hS : ChartSpec) (p : Pants) : p.1 ∈ chartSrc p.1 :=
  (hS p).1 ▸ mem_image_of_mem Subtype.val (mem_chart_source HM p)

/-- The extended chart at `p` sends `p` to `chartFormula p p`. -/
theorem extChartAt_self (hS : ChartSpec) (p : Pants) :
    extChartAt (𝓑 1) p p = chartFormula p.1 p.1 :=
  (hS p).2 p (mem_chart_source HM p)

/-- The chart formula at `p` undoes the inverse of the extended chart at `p`. -/
theorem chartFormula_extChartAt_symm (hS : ChartSpec) (p : Pants) {y : E1 × E1}
    (hy : y ∈ (extChartAt (𝓑 1) p).target) :
    chartFormula p.1 ((extChartAt (𝓑 1) p).symm y : E2) = y := by
  have hs : (extChartAt (𝓑 1) p).symm y ∈ (chartAt HM p).source := by
    rw [← extChartAt_source (𝓑 1)]
    exact (extChartAt (𝓑 1) p).map_target hy
  rw [← (hS p).2 _ hs]
  exact (extChartAt (𝓑 1) p).right_inv hy

/-- On the target of the extended chart at `p`, its inverse reads `invFormula p` in `ℝ²`. -/
theorem val_extChartAt_symm (hS : ChartSpec) (p : Pants) {y : E1 × E1}
    (hy : y ∈ (extChartAt (𝓑 1) p).target) :
    ((extChartAt (𝓑 1) p).symm y : E2) = invFormula p.1 y := by
  have hs : (extChartAt (𝓑 1) p).symm y ∈ (chartAt HM p).source := by
    rw [← extChartAt_source (𝓑 1)]
    exact (extChartAt (𝓑 1) p).map_target hy
  have hm : ((extChartAt (𝓑 1) p).symm y : E2) ∈ chartSrc p.1 :=
    (hS p).1 ▸ mem_image_of_mem Subtype.val hs
  calc ((extChartAt (𝓑 1) p).symm y : E2)
      = invFormula p.1 (chartFormula p.1 ((extChartAt (𝓑 1) p).symm y : E2)) :=
        (invFormula_chartFormula hm).symm
    _ = invFormula p.1 y := by rw [chartFormula_extChartAt_symm hS p hy]

/-- The inclusion `Pants → ℝ²` is smooth. -/
theorem contMDiffAt_val (hS : ChartSpec) (p : Pants) :
    ContMDiffAt (𝓑 1) 𝓘(ℝ, E2) ∞ (Subtype.val : Pants → E2) p := by
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  have h := (contDiffAt_invFormula (mem_chartSrc_self hS p)).contDiffWithinAt
    (s := range (𝓑 1))
  rw [← extChartAt_self hS p] at h
  refine h.congr_of_eventuallyEq ?_ (val_extChartAt_symm hS p (mem_extChartAt_target p))
  filter_upwards [extChartAt_target_mem_nhdsWithin p] with y hy
  exact val_extChartAt_symm hS p hy

/-- A map into `Pants` is smooth within `s` at `x` iff its planar formula is. -/
theorem contMDiffWithinAt_pants_iff (hS : ChartSpec) {E' H' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {X : Type}
    [TopologicalSpace X] [ChartedSpace H' X] (f : X → Pants) (s : Set X) (x : X) :
    ContMDiffWithinAt I' (𝓑 1) ∞ f s x ↔
      ContMDiffWithinAt I' 𝓘(ℝ, E2) ∞ (fun y => (f y : E2)) s x := by
  refine ⟨fun hf => (contMDiffAt_val hS (f x)).comp_contMDiffWithinAt x hf, fun hf => ?_⟩
  have hc : ContinuousWithinAt f s x :=
    IsInducing.subtypeVal.continuousWithinAt_iff.2 hf.continuousWithinAt
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hc, ?_⟩
  have h := (contDiff_chartFormula (f x).1).comp_contMDiffWithinAt hf
  refine h.congr_of_eventuallyEq ?_ ((hS (f x)).2 (f x) (mem_chart_source HM (f x)))
  have hm : f ⁻¹' (chartAt HM (f x)).source ∈ 𝓝[s] x := hc.preimage_mem_nhdsWithin
    ((chartAt HM (f x)).open_source.mem_nhds (mem_chart_source HM (f x)))
  filter_upwards [hm] with y hy
  exact (hS (f x)).2 (f y) hy

/-- The derivative of the inclusion `Pants → ℝ²` is injective at every point. -/
theorem injective_mfderiv_val (hS : ChartSpec) (p : Pants) :
    Injective (mfderiv (𝓑 1) 𝓘(ℝ, E2) (Subtype.val : Pants → E2) p) := by
  have hmd : MDifferentiableAt (𝓑 1) 𝓘(ℝ, E2) (Subtype.val : Pants → E2) p :=
    (contMDiffAt_val hS p).mdifferentiableAt infty_ne_zero
  rw [hmd.mfderiv]
  have hU : UniqueDiffWithinAt ℝ (range (𝓑 1)) (extChartAt (𝓑 1) p p) :=
    (𝓑 1).uniqueDiffOn _ (extChartAt_target_subset_range p (mem_extChartAt_target p))
  have hT := extChartAt_target_mem_nhdsWithin (I := 𝓑 1) p
  have hinv : DifferentiableAt ℝ (invFormula p.1) (extChartAt (𝓑 1) p p) := by
    rw [extChartAt_self hS p]
    exact (contDiffAt_invFormula (mem_chartSrc_self hS p)).differentiableAt infty_ne_zero
  have hw : writtenInExtChartAt (𝓑 1) 𝓘(ℝ, E2) p Subtype.val
      =ᶠ[𝓝[range (𝓑 1)] extChartAt (𝓑 1) p p] invFormula p.1 := by
    filter_upwards [hT] with y hy
    exact val_extChartAt_symm hS p hy
  have hx : writtenInExtChartAt (𝓑 1) 𝓘(ℝ, E2) p Subtype.val (extChartAt (𝓑 1) p p) =
      invFormula p.1 (extChartAt (𝓑 1) p p) :=
    val_extChartAt_symm hS p (mem_extChartAt_target p)
  rw [(hinv.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hw hx).fderivWithin hU]
  have hM := ((contDiff_chartFormula p.1).differentiable infty_ne_zero
    (invFormula p.1 (extChartAt (𝓑 1) p p))).hasFDerivAt
  have hcomp := hM.comp_hasFDerivWithinAt (s := range (𝓑 1)) _ hinv.hasFDerivAt.hasFDerivWithinAt
  have hid : (chartFormula p.1 ∘ invFormula p.1) =ᶠ[𝓝[range (𝓑 1)] extChartAt (𝓑 1) p p] id := by
    filter_upwards [hT] with y hy
    rw [comp_apply, ← val_extChartAt_symm hS p hy]
    exact chartFormula_extChartAt_symm hS p hy
  have hx' : (chartFormula p.1 ∘ invFormula p.1) (extChartAt (𝓑 1) p p) =
      id (extChartAt (𝓑 1) p p) := by
    rw [comp_apply, ← val_extChartAt_symm hS p (mem_extChartAt_target p)]
    exact chartFormula_extChartAt_symm hS p (mem_extChartAt_target p)
  have heq := hU.eq hcomp ((hasFDerivWithinAt_id _ _).congr_of_eventuallyEq hid hx')
  intro v w hvw
  have h := congrArg (fderiv ℝ (chartFormula p.1) (invFormula p.1 (extChartAt (𝓑 1) p p))) hvw
  exact (DFunLike.congr_fun heq v).symm.trans (h.trans (DFunLike.congr_fun heq w))

/-- The manifold boundary of `Pants` is the preimage of the three circles. -/
theorem boundary_pants (hS : ChartSpec) :
    (𝓑 1).boundary Pants = Subtype.val ⁻¹' boundarySet := by
  ext p
  change extChartAt (𝓑 1) p p ∈ frontier (range (𝓑 1)) ↔ p.1 ∈ boundarySet
  rw [extChartAt_self hS p, frontier_range_model]
  exact chartFormula_self_eq_zero_iff p.2

end Charts

/-- For any atlas realising the chart formulas: the boundary is the three circles, `Pants` is
compact, and the bridge to `ℝ²` holds. -/
theorem pantsBoundary : PantsBoundary := fun hS =>
  ⟨boundary_pants hS, compactSpace_pants,
    contMDiffWithinAt_pants_iff hS, injective_mfderiv_val hS⟩

end PantsTrace
