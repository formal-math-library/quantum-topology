/-
Forms with primitives on discs, smoothed to closed forms, and the periods of their series.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FormsSeries
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Loops
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Closed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Velocity

/-!
# Smoothed forms

A form with primitives on the discs, less the differential of the primitives cut off on them, is a
closed form which vanishes near the centres.  The smoothed sum of a series of forms is the sum of
the smoothed orders, locally geometrically, so its integral along a loop is the sum of theirs;
for forms without periods these are zero.

## Main definitions

* `FarTopology.ConformalBlocks.IsDiscCutOff`, `FarTopology.ConformalBlocks.HasDiscPrimitives`.
* `FarTopology.ConformalBlocks.smoothedField`: the smoothed form.

## Main results

* `FarTopology.ConformalBlocks.HasDiscPrimitives.isClosedField_smoothedField`.
* `FarTopology.ConformalBlocks.IsFormSeries.pathIntegral_smoothedField_eq_zero`.
-/

noncomputable section

open Filter Metric Set CFT
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The differential of a function smooth on an open set is continuous along a smooth path. -/
theorem continuousOn_differential_velocity {U : Set X} (hU : IsOpen U) {f : X → ℂ}
    (hf : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ f U) {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) :
    ContinuousOn (fun τ => coordinateDifferential f (γ τ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ τ (1 : ℝ))) (γ ⁻¹' U) := by
  have hJ : IsOpen (γ ⁻¹' U) := hU.preimage hγ.continuous
  have hd : ContDiffOn ℝ ∞ (f ∘ γ) (γ ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp hγ.contMDiffOn fun _ ht => ht)
  refine (hd.continuousOn_deriv_of_isOpen hJ (by simp)).congr fun τ hτ => ?_
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp τ
    ((hf.contMDiffAt (hU.mem_nhds hτ)).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))]
  rfl

/-- A closed form is continuous along the velocity of a smooth path. -/
theorem IsClosedField.continuous_velocity {θ : CovectorField X} (h : IsClosedField θ) {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) :
    Continuous fun τ => θ (γ τ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ τ (1 : ℝ)) := by
  refine continuous_iff_continuousAt.2 fun τ => ?_
  obtain ⟨U, f, hxU, hf⟩ := h (γ τ)
  have hJ : γ ⁻¹' U ∈ 𝓝 τ := hγ.continuous.continuousAt (hf.isOpen.mem_nhds hxU)
  refine (((continuousOn_differential_velocity hf.isOpen hf.smooth hγ).continuousAt hJ).congr ?_)
  filter_upwards [hJ] with σ hσ
  rw [hf.eq_differential _ hσ]

variable [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*} [Fintype κ]

omit [RiemannSurface X] [Fintype κ] in
/-- A form holomorphic on a set is holomorphic on its subsets. -/
theorem IsHolomorphicFormOn.mono {η : CovectorField X} {U V : Set X}
    (h : IsHolomorphicFormOn η U) (hVU : V ⊆ U) : IsHolomorphicFormOn η V := fun φ hφ =>
  let ⟨f, hf, hfη⟩ := h φ hφ
  ⟨f, hf.mono (image_mono (inter_subset_inter_right _ hVU)), fun y hy =>
    hfη y ⟨hy.1, hVU hy.2⟩⟩

/-- A cut-off function for discs: one on the disc of radius `b`, beyond the radii `a j`, and with
support in that of radius `2 r`. -/
structure IsDiscCutOff (r : ℝ) (a : κ → ℝ) (b : ℝ) (β : ℂ → ℂ) : Prop where
  /-- The radii are not negative. -/
  nonneg : ∀ j, 0 ≤ a j
  /-- The inner discs contain those left out. -/
  radius_lt : ∀ j, a j < b
  /-- The function is smooth. -/
  smooth : ContDiff ℝ ∞ β
  /-- It is one on the inner disc. -/
  one : ∀ w ∈ ball (0 : ℂ) b, β w = 1
  /-- The inner disc is inside the outer. -/
  le_two_mul : b ≤ 2 * r
  /-- It is supported in the outer disc. -/
  support : tsupport β ⊆ ball 0 (2 * r)

/-- The form `u` is holomorphic off the discs of radii `a j` and on each disc beyond that radius it
is `g j` times the differential of the coordinate, with primitive `G j`. -/
structure HasDiscPrimitives (P : InsertionData X κ) (r : ℝ) (a : κ → ℝ) (u : CovectorField X)
    (g G : κ → ℂ → ℂ) : Prop where
  /-- The radius is a disc radius. -/
  disc : IsDiscRadius P r
  /-- The form is holomorphic off the discs left out. -/
  holomorphic : IsHolomorphicFormOn u (⋃ j, (P.coord j).symm '' closedBall 0 (a j))ᶜ
  /-- The primitives. -/
  hasDerivAt : ∀ j w, a j < ‖w‖ → ‖w‖ < 2 * r → HasDerivAt (G j) (g j w) w
  /-- The coefficients. -/
  eq_mul : ∀ j w, a j < ‖w‖ → ‖w‖ < 2 * r → ∀ v, u ((P.coord j).symm w) v =
    g j w * coordinateDifferential (P.coord j) ((P.coord j).symm w) v

/-- The primitives cut off on the discs. -/
def discCutOff (P : InsertionData X κ) (r : ℝ) (β : ℂ → ℂ) (G : κ → ℂ → ℂ) : X → ℂ := fun y =>
  ∑ j, ((P.coord j).symm '' closedBall 0 (2 * r)).indicator
    (fun y => β (P.coord j y) * G j (P.coord j y)) y

open Classical in
/-- The form less the differential of the cut-off primitives, zero on the inner discs. -/
def smoothedField (P : InsertionData X κ) (r b : ℝ) (β : ℂ → ℂ) (u : CovectorField X)
    (G : κ → ℂ → ℂ) : CovectorField X := fun y =>
  if y ∈ ⋃ j, (P.coord j).symm '' ball 0 b then 0
  else u y - coordinateDifferential (discCutOff P r β G) y

variable {P : InsertionData X κ} {r b : ℝ} {a : κ → ℝ} {β : ℂ → ℂ} {u : CovectorField X}
  {g G : κ → ℂ → ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- In a disc the cut-off primitives are that of the disc. -/
theorem discCutOff_coord_symm (hr : IsDiscRadius P r) (j : κ) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) (2 * r)) :
    discCutOff P r β G ((P.coord j).symm w) = β w * G j w := by
  rw [discCutOff, Finset.sum_eq_single j (fun i _ hij => by
      refine indicator_of_notMem (fun hi => ?_) _
      exact disjoint_left.1 (hr.disjoint i j hij) hi ⟨w, hw, rfl⟩)
    (fun h => absurd (Finset.mem_univ j) h), indicator_of_mem (mem_image_of_mem _ hw),
    (P.coord j).right_inv (hr.subset_target j hw)]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Off the supports the cut-off primitives vanish. -/
theorem discCutOff_eq_zero (hr : IsDiscRadius P r) {y : X}
    (hy : y ∉ ⋃ j, (P.coord j).symm '' tsupport β) : discCutOff P r β G y = 0 := by
  refine Finset.sum_eq_zero fun j _ => indicator_apply_eq_zero.2 ?_
  rintro ⟨w, hw, rfl⟩
  rw [(P.coord j).right_inv (hr.subset_target j hw), image_eq_zero_of_notMem_tsupport
    fun h => hy (mem_iUnion.2 ⟨j, w, h, rfl⟩), zero_mul]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [Fintype κ] in
/-- A point of a disc is in an inner disc exactly when its coordinate is. -/
theorem coord_symm_mem_inner_iff (hr : IsDiscRadius P r) (hb : b ≤ 2 * r) (j : κ) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) (2 * r)) :
    (P.coord j).symm w ∈ ⋃ i, (P.coord i).symm '' ball 0 b ↔ w ∈ ball (0 : ℂ) b := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, w, h, rfl⟩⟩
  obtain ⟨i, v, hv, hvw⟩ := mem_iUnion.1 h
  have hv2 : v ∈ closedBall (0 : ℂ) (2 * r) := ball_subset_closedBall (ball_subset_ball hb hv)
  rcases eq_or_ne i j with rfl | hij
  · rwa [← (P.coord i).symm.injOn (hr.subset_target i hv2) (hr.subset_target i hw) hvw]
  · exact absurd ⟨⟨v, hv2, hvw⟩, ⟨w, hw, rfl⟩⟩ fun hmem => (hr.disjoint i j hij).le_bot hmem

variable (hC : HasRegularCharts X) (hβ : IsDiscCutOff r a b β)
  (h : HasDiscPrimitives P r a u g G)

include hβ h

omit [Fintype κ] in
/-- On a disc the smoothed form is the differential of a smooth function of the coordinate. -/
theorem HasDiscPrimitives.contDiffAt_uncut (j : κ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 * r)) :
    ContDiffAt ℝ ∞ (fun v => (1 - β v) * G j v) w := by
  by_cases hwb : w ∈ ball (0 : ℂ) b
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℂ)) ?_
    filter_upwards [isOpen_ball.mem_nhds hwb] with v hv
    rw [hβ.one v hv, sub_self, zero_mul]
  · have hab : a j < ‖w‖ :=
      (hβ.radius_lt j).trans_le (le_of_not_gt fun h' => hwb (mem_ball_zero_iff.2 h'))
    have hO : IsOpen ({v : ℂ | a j < ‖v‖} ∩ ball 0 (2 * r)) :=
      (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
    have hG : DifferentiableOn ℂ (G j) ({v : ℂ | a j < ‖v‖} ∩ ball 0 (2 * r)) := fun v hv =>
      (h.hasDerivAt j v hv.1 (mem_ball_zero_iff.1 hv.2)).differentiableAt.differentiableWithinAt
    exact (contDiffAt_const.sub hβ.smooth.contDiffAt).mul
      ((hG.analyticAt (hO.mem_nhds ⟨hab, hw⟩)).contDiffAt.restrict_scalars ℝ)

include hC

/-- The differential of the cut-off primitives on a disc, beyond the radius left out. -/
theorem HasDiscPrimitives.mdifferentiableAt_discCutOff (j : κ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) (2 * r)) (hab : a j < ‖w‖) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (discCutOff P r β G) ((P.coord j).symm w) ∧
      ∀ v, coordinateDifferential (discCutOff P r β G) ((P.coord j).symm w) v =
        β w * g j w * coordinateDifferential (P.coord j) ((P.coord j).symm w) v +
          G j w * fderiv ℝ β w (coordinateDifferential (P.coord j) ((P.coord j).symm w) v) := by
  let φ := P.coord j
  have hwt : w ∈ φ.target := h.disc.subset_target j (ball_subset_closedBall hw)
  have hG := h.hasDerivAt j w hab (mem_ball_zero_iff.1 hw)
  have hβd : DifferentiableAt ℝ β w := (hβ.smooth.differentiable (by simp)).differentiableAt
  have hev : discCutOff P r β G =ᶠ[𝓝 (φ.symm w)] (fun z => β z * G j z) ∘ φ := by
    filter_upwards [(φ.symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (h.disc.subset_target j))).mem_nhds
        (mem_image_of_mem _ hw)] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [discCutOff_coord_symm h.disc j (ball_subset_closedBall hx), Function.comp_apply,
      φ.right_inv (h.disc.subset_target j (ball_subset_closedBall hx))]
  have hd : DifferentiableAt ℝ (fun z => β z * G j z) (φ (φ.symm w)) := by
    rw [φ.right_inv hwt]
    exact hβd.mul (hG.differentiableAt.restrictScalars ℝ)
  have hφd := hC.mdifferentiableAt (P.2 j).1 (φ.map_target hwt)
  refine ⟨(hd.mdifferentiableAt.comp _ hφd).congr_of_eventuallyEq hev, fun v => ?_⟩
  have hD : coordinateDifferential (discCutOff P r β G) (φ.symm w) v =
      fderiv ℝ (fun z => β z * G j z) (φ (φ.symm w))
        (coordinateDifferential φ (φ.symm w) v) := by
    unfold coordinateDifferential
    rw [hev.mfderiv_eq, mfderiv_comp _ hd.mdifferentiableAt hφd, mfderiv_eq_fderiv]
    rfl
  have hF : fderiv ℝ (fun z => β z * G j z) w = _ :=
    (hβd.hasFDerivAt.mul (hG.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [hD, φ.right_inv hwt, hF]
  simp [mul_comm]
  ring

/-- **The smoothed form on a disc.** -/
theorem HasDiscPrimitives.smoothedField_coord_symm (j : κ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) (2 * r)) : ∀ v : TangentSpace (𝓡 2) ((P.coord j).symm w),
    smoothedField P r b β u G ((P.coord j).symm w) v =
      (1 - β w) * g j w * coordinateDifferential (P.coord j) ((P.coord j).symm w) v -
        G j w * fderiv ℝ β w (coordinateDifferential (P.coord j) ((P.coord j).symm w) v) := by
  intro v
  have hwc := ball_subset_closedBall hw
  let φ := P.coord j
  have hwt := h.disc.subset_target j hwc
  have hiff := coord_symm_mem_inner_iff h.disc hβ.le_two_mul j hwc
  by_cases hwb : w ∈ ball (0 : ℂ) b
  · have h0 : fderiv ℝ β w = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℂ))
        (eventually_of_mem (isOpen_ball.mem_nhds hwb) hβ.one)]
      exact fderiv_const_apply 1
    rw [smoothedField, if_pos (hiff.2 hwb), hβ.one w hwb, h0]
    simp
  · have hab : a j < ‖w‖ :=
      (hβ.radius_lt j).trans_le (le_of_not_gt fun h' => hwb (mem_ball_zero_iff.2 h'))
    rw [smoothedField, if_neg fun h' => hwb (hiff.1 h')]
    show u (φ.symm w) v - coordinateDifferential (discCutOff P r β G) (φ.symm w) v = _
    rw [h.eq_mul j w hab (mem_ball_zero_iff.1 hw) v,
      (h.mdifferentiableAt_discCutOff hC hβ j hw hab).2 v]
    ring

omit hC hβ h [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- The supports on the surface are closed, with the closed discs of radius `r`. -/
theorem isClosed_iUnion_image_tsupport (hr : IsDiscRadius P r) (hβ : IsDiscCutOff r a b β) :
    IsClosed (⋃ j, (P.coord j).symm '' (tsupport β ∪ closedBall 0 r)) := by
  have hsub : tsupport β ∪ closedBall 0 r ⊆ closedBall (0 : ℂ) (2 * r) :=
    union_subset (hβ.support.trans ball_subset_closedBall)
      (closedBall_subset_closedBall (by linarith [hr.pos]))
  exact isClosed_iUnion_of_finite fun j => (((isCompact_closedBall (0 : ℂ) (2 * r)
    ).of_isClosed_subset
    ((isClosed_tsupport β).union isClosed_closedBall) hsub).image_of_continuousOn
      ((P.coord j).continuousOn_symm.mono (hsub.trans (hr.subset_target j)))).isClosed

omit hC hβ h [Fintype κ] in
/-- The inner disc is in the support. -/
theorem IsDiscCutOff.ball_subset_tsupport (hβ : IsDiscCutOff r a b β) :
    ball (0 : ℂ) b ⊆ tsupport β :=
  fun w hw => subset_tsupport _ (by simp [Function.mem_support, hβ.one w hw])

omit hC hβ h in
/-- Off the supports the smoothed form is the form. -/
theorem smoothedField_eq_self (hr : IsDiscRadius P r) (hβ : IsDiscCutOff r a b β) {y : X}
    (hy : y ∉ ⋃ j, (P.coord j).symm '' (tsupport β ∪ closedBall 0 r)) :
    smoothedField P r b β u G y = u y := by
  have hzero : discCutOff P r β G =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
    filter_upwards [(isClosed_iUnion_image_tsupport hr hβ).isOpen_compl.mem_nhds hy] with x hx
    exact discCutOff_eq_zero hr fun h' =>
      hx (iUnion_mono (fun j => image_mono subset_union_left) h')
  rw [smoothedField, if_neg fun h' => hy (iUnion_mono (fun j => image_mono
      (subset_union_of_subset_left hβ.ball_subset_tsupport _)) h'),
    coordinateDifferential, hzero.mfderiv_eq, mfderiv_const]
  exact sub_zero _

include hC hβ h in
/-- Off the discs left out the form is the smoothed form plus the differential of the cut-off
primitives. -/
theorem HasDiscPrimitives.eq_smoothedField_add {y : X}
    (hy : y ∉ ⋃ j, (P.coord j).symm '' closedBall 0 (a j)) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (discCutOff P r β G) y ∧ ∀ v, u y v =
      smoothedField P r b β u G y v + coordinateDifferential (discCutOff P r β G) y v := by
  by_cases hyd : y ∈ ⋃ j, (P.coord j).symm '' ball 0 (2 * r)
  · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hyd
    have hab : a j < ‖w‖ := lt_of_not_ge fun hle =>
      hy (mem_iUnion.2 ⟨j, w, mem_closedBall_zero_iff.2 hle, rfl⟩)
    refine ⟨(h.mdifferentiableAt_discCutOff hC hβ j hw hab).1, fun v => ?_⟩
    rw [h.smoothedField_coord_symm hC hβ j hw v,
      (h.mdifferentiableAt_discCutOff hC hβ j hw hab).2 v,
      h.eq_mul j w hab (mem_ball_zero_iff.1 hw) v]
    ring
  · have hyW : y ∉ ⋃ i, (P.coord i).symm '' (tsupport β ∪ closedBall 0 r) := fun hy' =>
      hyd (iUnion_mono (fun i => image_mono (union_subset hβ.support
        (closedBall_subset_ball (by linarith [h.disc.pos])))) hy')
    have hzero : discCutOff P r β G =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
      filter_upwards [(isClosed_iUnion_image_tsupport h.disc hβ).isOpen_compl.mem_nhds hyW]
        with x hx
      exact discCutOff_eq_zero h.disc fun h' =>
        hx (iUnion_mono (fun i => image_mono subset_union_left) h')
    refine ⟨mdifferentiableAt_const.congr_of_eventuallyEq hzero, fun v => ?_⟩
    rw [coordinateDifferential, hzero.mfderiv_eq, mfderiv_const,
      smoothedField_eq_self h.disc hβ hyW]
    exact (add_zero _).symm

variable (hsm : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)

include hsm

/-- **A primitive of the smoothed form on a disc.** -/
theorem HasDiscPrimitives.isPrimitiveOn_smoothedField (j : κ) :
    IsPrimitiveOn (smoothedField P r b β u G) ((P.coord j).symm '' ball 0 (2 * r))
      fun y => (1 - β (P.coord j y)) * G j (P.coord j y) := by
  set φ := P.coord j
  have hsub : ball (0 : ℂ) (2 * r) ⊆ φ.target :=
    ball_subset_closedBall.trans (h.disc.subset_target j)
  refine ⟨φ.symm.isOpen_image_of_subset_source isOpen_ball hsub, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hH := h.contDiffAt_uncut hβ j hw
    rw [← φ.right_inv (hsub hw)] at hH
    exact (hH.comp_contMDiffAt ((hsm φ (P.2 j).1).contMDiffAt
      (φ.open_source.mem_nhds (φ.map_target (hsub hw))))).contMDiffWithinAt
  · rintro _ ⟨w, hw, rfl⟩
    refine ContinuousLinearMap.ext fun v => ?_
    rw [h.smoothedField_coord_symm hC hβ j hw v]
    have hd : DifferentiableAt ℝ (fun z => (1 - β z) * G j z) (φ (φ.symm w)) := by
      rw [φ.right_inv (hsub hw)]
      exact (h.contDiffAt_uncut hβ j hw).differentiableAt (by simp)
    show _ = mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ((fun z => (1 - β z) * G j z) ∘ φ) (φ.symm w) v
    rw [mfderiv_comp _ hd.mdifferentiableAt
      (hC.mdifferentiableAt (P.2 j).1 (φ.map_target (hsub hw))), mfderiv_eq_fderiv]
    show _ = fderiv ℝ (fun z => (1 - β z) * G j z) (φ (φ.symm w))
      (coordinateDifferential φ (φ.symm w) v)
    rw [φ.right_inv (hsub hw)]
    have hβd : DifferentiableAt ℝ β w := (hβ.smooth.differentiable (by simp)).differentiableAt
    by_cases hwb : w ∈ ball (0 : ℂ) b
    · have hev : β =ᶠ[𝓝 w] fun _ => (1 : ℂ) :=
        eventually_of_mem (isOpen_ball.mem_nhds hwb) hβ.one
      have hev' : (fun z => (1 - β z) * G j z) =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
        hev.mono fun z hz => by
          show (1 - β z) * G j z = 0
          rw [show β z = 1 from hz, sub_self, zero_mul]
      rw [hev'.fderiv_eq, hev.fderiv_eq, hβ.one w hwb]
      simp
    · have hab : a j < ‖w‖ :=
        (hβ.radius_lt j).trans_le (le_of_not_gt fun h' => hwb (mem_ball_zero_iff.2 h'))
      have hF : fderiv ℝ (fun z => (1 - β z) * G j z) w = _ :=
        ((hβd.hasFDerivAt.const_sub 1).mul
          ((h.hasDerivAt j w hab (mem_ball_zero_iff.1 hw)).hasFDerivAt.restrictScalars ℝ)).fderiv
      rw [hF]
      simp [mul_comm]
      ring


/-- **The smoothed form is closed.** -/
theorem HasDiscPrimitives.isClosedField_smoothedField :
    IsClosedField (smoothedField P r b β u G) := fun y => by
  by_cases hy : y ∈ ⋃ j, (P.coord j).symm '' ball 0 (2 * r)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact ⟨_, _, hj, h.isPrimitiveOn_smoothedField hC hβ hsm j⟩
  · set W := (⋃ i, (P.coord i).symm '' (tsupport β ∪ closedBall 0 r))ᶜ
    have hW : IsOpen W := (isClosed_iUnion_image_tsupport h.disc hβ).isOpen_compl
    have hyW : y ∈ W := fun hy' => hy (iUnion_mono (fun i => image_mono (union_subset hβ.support
      (closedBall_subset_ball (by linarith [h.disc.pos])))) hy')
    have hsub : W ⊆ (⋃ i, (P.coord i).symm '' closedBall 0 (a i))ᶜ :=
      compl_subset_compl.2 (iUnion_mono fun i => image_mono (subset_union_of_subset_left
        ((closedBall_subset_ball (hβ.radius_lt i)).trans hβ.ball_subset_tsupport) _))
    obtain ⟨V, F, hyV, hF⟩ := IsHolomorphicFormOn.exists_isPrimitiveOn hC
      (fun e he => hsm e (IsManifold.subset_maximalAtlas he)) hW
      (h.holomorphic.mono hsub) hyW
    refine ⟨V ∩ W, F, ⟨hyV, hyW⟩, hF.isOpen.inter hW, hF.smooth.mono inter_subset_left,
      fun z hz => ?_⟩
    rw [smoothedField_eq_self h.disc hβ hz.2]
    exact hF.eq_differential z hz.1

omit hC hβ h hsm

section Series

variable {e s : κ → ℕ} {M T : ℝ} {U : ℕ → CovectorField X} {d : ℕ → κ → LaurentSeries ℂ}
  (hF : IsFormSeries P r e s M T U d)

include hC hF

/-- Each order has primitives on the punctured discs. -/
theorem IsFormSeries.hasDiscPrimitives (k : ℕ) :
    HasDiscPrimitives P r (fun _ => 0) (U k) (fun j => discCoefficient (d k j))
      (fun j => discPrimitive (d k j)) := by
  refine ⟨hF.disc, ?_, fun j w hw hw2 => (hF.hasDerivAt_primitive hC j k
    (mem_ball_zero_iff.2 hw2) (norm_pos_iff.1 hw)).1, fun j w hw hw2 => (hF.disc_spec hC j k
    (mem_ball_zero_iff.2 hw2) (norm_pos_iff.1 hw)).2.2⟩
  refine (hF.holomorphic k).mono fun y hy => ?_
  rintro ⟨j, rfl⟩
  exact hy (mem_iUnion.2 ⟨j, 0, by simp, coord_symm_zero P j⟩)

variable {t : ℂ} (ht : T ^ 4 * ‖t‖ < 1)
  (hta : ∀ j (w : ℂ), a j < ‖w‖ → ‖w‖ < 2 * r → T * ‖t‖ * (T / ‖w‖) ^ e j < 1)

include ht hta

/-- The sum has primitives beyond the radii. -/
theorem IsFormSeries.hasDiscPrimitives_sum (ha : ∀ j, 0 ≤ a j) :
    HasDiscPrimitives P r a (formSeriesSum U t) (fun j => coefficientSum (fun k => d k j) t)
      (fun j => primitiveSum (fun k => d k j) t) := by
  refine ⟨hF.disc, hF.isHolomorphicFormOn_formSeriesSum hC ht fun y hy => ⟨?_, ?_⟩,
    fun j w hw hw2 => hF.hasDerivAt_primitiveSum hC j (mem_ball_zero_iff.2 hw2)
      (norm_pos_iff.1 ((ha j).trans_lt hw)) (hta j w hw hw2),
    fun j w hw hw2 v => hF.formSeriesSum_coord_symm hC j (mem_ball_zero_iff.2 hw2)
      (norm_pos_iff.1 ((ha j).trans_lt hw)) (hta j w hw hw2) v⟩
  · rintro ⟨j, rfl⟩
    exact hy (mem_iUnion.2 ⟨j, 0, by simp [ha j], coord_symm_zero P j⟩)
  · intro j w hw hwy
    refine hta j w (lt_of_not_ge fun hle => hy (mem_iUnion.2 ⟨j, w,
      mem_closedBall_zero_iff.2 hle, hwy⟩)) ?_
    linarith [mem_ball_zero_iff.1 hw, hF.disc.pos]

include hβ

/-- **The smoothed sum is locally the geometric sum of the smoothed orders.** -/
theorem IsFormSeries.exists_smoothedField_bound (y : X) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ φ.source ∧
      ∃ A θ : ℝ, 0 ≤ A ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ z ∈ V, ∀ v : TangentSpace (𝓡 2) z,
        HasSum (fun k => t ^ k *
            smoothedField P r b β (U k) (fun j => discPrimitive (d k j)) z v)
          (smoothedField P r b β (formSeriesSum U t) (fun j => primitiveSum (fun k => d k j) t)
            z v) ∧
        ∀ k, ‖t ^ k * smoothedField P r b β (U k) (fun j => discPrimitive (d k j)) z v‖ ≤
          A * θ ^ k * ‖coordinateDifferential φ z v‖ := by
  have hsum := hF.hasDiscPrimitives_sum hC ht hta hβ.nonneg
  have hβ0 : IsDiscCutOff r (fun _ : κ => (0 : ℝ)) b β := ⟨fun _ => le_rfl,
    fun j => (hβ.nonneg j).trans_lt (hβ.radius_lt j), hβ.smooth, hβ.one, hβ.le_two_mul,
    hβ.support⟩
  have hk := fun k => hF.hasDiscPrimitives hC k
  by_cases hy : y ∈ ⋃ j, (P.coord j).symm '' ball 0 (2 * r)
  · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hy
    set φ := P.coord j
    have hsub : ball (0 : ℂ) (2 * r) ⊆ φ.target :=
      ball_subset_closedBall.trans (hF.disc.subset_target j)
    by_cases hwb : w ∈ ball (0 : ℂ) b
    · have hb2 : ball (0 : ℂ) b ⊆ φ.target := (ball_subset_ball hβ.le_two_mul).trans hsub
      refine ⟨φ, (P.2 j).1, φ.symm '' ball 0 b,
        φ.symm.isOpen_image_of_subset_source isOpen_ball hb2, mem_image_of_mem _ hwb, ?_, 0, 0,
        le_rfl, le_rfl, one_pos, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact φ.map_target (hb2 hx)
      · rintro _ ⟨x, hx, rfl⟩ v
        have hin : φ.symm x ∈ ⋃ i, (P.coord i).symm '' ball 0 b :=
          mem_iUnion.2 ⟨j, x, hx, rfl⟩
        simp only [smoothedField, if_pos hin]
        refine ⟨?_, fun k => ?_⟩ <;> simp [hasSum_zero]
    · have hab : a j < ‖w‖ :=
        (hβ.radius_lt j).trans_le (le_of_not_gt fun h' => hwb (mem_ball_zero_iff.2 h'))
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((hβ.nonneg j).trans_lt hab)
      obtain ⟨W, hW, hwW, hWb, A, θ, hθ, hθ1, hle⟩ :=
        hF.exists_disc_bound hC j hw hw0 (hta j w hab (mem_ball_zero_iff.1 hw))
      have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hle 0 w hwW).1
      have hsmall : ∀ᶠ x in 𝓝 w, ‖1 - β x‖ < ‖1 - β w‖ + 1 ∧
          ‖fderiv ℝ β x‖ < ‖fderiv ℝ β w‖ + 1 :=
        ((continuous_const.sub hβ.smooth.continuous).norm.continuousAt.eventually_lt_const
          (lt_add_one _)).and
        ((hβ.smooth.continuous_fderiv (by simp)).norm.continuousAt.eventually_lt_const
          (lt_add_one _))
      obtain ⟨W', hW', hW'o, hwW'⟩ := _root_.eventually_nhds_iff.1 hsmall
      set B := ‖1 - β w‖ + 1 + (‖fderiv ℝ β w‖ + 1)
      have hVsub : W ∩ W' ⊆ ball (0 : ℂ) (2 * r) := fun x hx => (hWb x hx.1).1
      refine ⟨φ, (P.2 j).1, φ.symm '' (W ∩ W'),
        φ.symm.isOpen_image_of_subset_source (hW.inter hW'o) (hVsub.trans hsub),
        mem_image_of_mem _ ⟨hwW, hwW'⟩, ?_, A * B, θ, mul_nonneg hA (by positivity), hθ, hθ1, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact φ.map_target (hsub (hVsub hx))
      · rintro _ ⟨x, hx, rfl⟩ v
        set D := coordinateDifferential φ (φ.symm x) v
        have hs1 : HasSum (fun k => t ^ k * discCoefficient (d k j) x)
            (coefficientSum (fun k => d k j) t x) :=
          (((summable_geometric_of_lt_one hθ hθ1).mul_left A).of_norm_bounded
            fun k => (hle k x hx.1).1).hasSum
        have hs2 : HasSum (fun k => t ^ k * discPrimitive (d k j) x)
            (primitiveSum (fun k => d k j) t x) :=
          (((summable_geometric_of_lt_one hθ hθ1).mul_left A).of_norm_bounded
            fun k => (hle k x hx.1).2).hasSum
        have hθk : ∀ k,
            smoothedField P r b β (U k) (fun j => discPrimitive (d k j)) (φ.symm x) v =
              (1 - β x) * discCoefficient (d k j) x * D -
                discPrimitive (d k j) x * fderiv ℝ β x D := fun k =>
          (hk k).smoothedField_coord_symm hC hβ0 j (hVsub hx) v
        rw [hsum.smoothedField_coord_symm hC hβ j (hVsub hx) v]
        refine ⟨?_, fun k => ?_⟩
        · refine (((hs1.mul_left (1 - β x)).mul_right D).sub
            (hs2.mul_right (fderiv ℝ β x D))).congr_fun fun k => ?_
          exact (congrArg (t ^ k * ·) (hθk k)).trans (by ring)
        · refine (le_of_eq (congrArg (fun z => ‖t ^ k * z‖) (hθk k))).trans ?_
          rw [mul_sub]
          refine (norm_sub_le _ _).trans ?_
          rw [show t ^ k * ((1 - β x) * discCoefficient (d k j) x * D) =
              t ^ k * discCoefficient (d k j) x * ((1 - β x) * D) by ring, ← mul_assoc (t ^ k),
            norm_mul _ ((1 - β x) * D), norm_mul _ (fderiv ℝ β x D), norm_mul (1 - β x)]
          calc _ ≤ A * θ ^ k * ((‖1 - β w‖ + 1) * ‖D‖) +
              A * θ ^ k * ((‖fderiv ℝ β w‖ + 1) * ‖D‖) := by
                refine add_le_add (mul_le_mul (hle k x hx.1).1 ?_ (by positivity) (by positivity))
                  (mul_le_mul (hle k x hx.1).2 ?_ (norm_nonneg _) (by positivity))
                · exact mul_le_mul_of_nonneg_right (hW' x hx.2).1.le (norm_nonneg _)
                · exact ((fderiv ℝ β x).le_opNorm D).trans
                    (mul_le_mul_of_nonneg_right (hW' x hx.2).2.le (norm_nonneg _))
            _ = _ := by simp only [B]; ring
  · set W₁ := (⋃ i, (P.coord i).symm '' (tsupport β ∪ closedBall 0 r))ᶜ
    have hW₁ : IsOpen W₁ := (isClosed_iUnion_image_tsupport hF.disc hβ).isOpen_compl
    have hyW₁ : y ∈ W₁ := fun hy' => hy (iUnion_mono (fun i => image_mono (union_subset hβ.support
      (closedBall_subset_ball (by linarith [hF.disc.pos])))) hy')
    have hyD : ∀ z ∈ W₁, z ∈ seriesDomain P r e T t := fun z hz => by
      refine ⟨?_, fun j w hw hwz => (hz (mem_iUnion.2 ⟨j, w,
        Or.inr (ball_subset_closedBall hw), hwz⟩)).elim⟩
      rintro ⟨j, rfl⟩
      exact hz (mem_iUnion.2 ⟨j, 0, Or.inr (mem_closedBall_self hF.disc.pos.le),
        coord_symm_zero P j⟩)
    obtain ⟨φ, hφ, V, hV, hyV, hVs, f, -, hfU, A, θ, hθ, hθ1, hle⟩ :=
      hF.exists_local_coefficients hC ht (hyD y hyW₁)
    have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hle 0 y hyV)
    refine ⟨φ, hφ, V ∩ W₁, hV.inter hW₁, ⟨hyV, hyW₁⟩, inter_subset_left.trans hVs, A, θ, hA,
      hθ, hθ1, fun z hz v => ?_⟩
    simp only [smoothedField_eq_self hF.disc hβ hz.2]
    refine ⟨?_, fun k => ?_⟩
    · have hs : HasSum (fun k => t ^ k * f k (φ z))
          (∑' k, t ^ k * f k (φ z)) :=
        (((summable_geometric_of_lt_one hθ hθ1).mul_left A).of_norm_bounded
          fun k => hle k z hz.1).hasSum
      have h1 : formSeriesSum U t z = (∑' k, t ^ k * f k (φ z)) • coordinateDifferential φ z := by
        refine ((hasSum_smul_covector hs (coordinateDifferential φ z)).congr_fun
          fun k => ?_).tsum_eq
        refine ContinuousLinearMap.ext fun x => ?_
        show t ^ k * U k z x = t ^ k * f k (φ z) * _
        rw [hfU k z hz.1 x, mul_assoc]
        rfl
      rw [h1]
      refine (hs.mul_right (coordinateDifferential φ z v)).congr_fun fun k => ?_
      rw [hfU k z hz.1 v, mul_assoc]
    · rw [hfU k z hz.1, ← mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right (hle k z hz.1) (norm_nonneg _)

include hsm

omit ht hta

/-- A smoothed order has no integral along a loop off the points along which the order has none. -/
theorem IsFormSeries.pathIntegral_smoothed_order_eq_zero {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hper : Function.Periodic γ 1)
    (hγP : range γ ⊆ (range P.point)ᶜ) {k : ℕ} (h0 : pathIntegral (U k) γ = 0) :
    pathIntegral (smoothedField P r b β (U k) fun j => discPrimitive (d k j)) γ = 0 := by
  have hβ0 : IsDiscCutOff r (fun _ : κ => (0 : ℝ)) b β := ⟨fun _ => le_rfl,
    fun j => (hβ.nonneg j).trans_lt (hβ.radius_lt j), hβ.smooth, hβ.one, hβ.le_two_mul,
    hβ.support⟩
  have hk := hF.hasDiscPrimitives hC k
  set θ := smoothedField P r b β (U k) fun j => discPrimitive (d k j)
  set Φ := discCutOff P r β fun j => discPrimitive (d k j)
  have hθc := (hk.isClosedField_smoothedField hC hβ0 hsm).continuous_velocity hγ
  have hUc := (hF.holomorphic k).continuous_velocity hC
    (fun e he => hsm e (IsManifold.subset_maximalAtlas he))
    (finite_range P.point).isClosed.isOpen_compl hγ hγP
  have hpt : ∀ y ∉ range P.point, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) Φ y ∧
      ∀ v, U k y v = θ y v + coordinateDifferential Φ y v := fun y hy =>
    hk.eq_smoothedField_add hC hβ0 fun h' => by
      obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 h'
      rw [closedBall_zero, mem_singleton_iff] at hw
      exact hy ⟨j, by rw [hw, coord_symm_zero]⟩
  have hmem : ∀ τ, γ τ ∉ range P.point := fun τ => hγP (mem_range_self τ)
  have hΦc : Continuous fun τ => coordinateDifferential Φ (γ τ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ τ (1 : ℝ)) :=
    (hUc.sub hθc).congr fun τ => sub_eq_iff_eq_add'.2 ((hpt _ (hmem τ)).2 _)
  have h1 : pathIntegral (U k) γ =
      pathIntegral (θ + fun y => coordinateDifferential Φ y) γ :=
    intervalIntegral.integral_congr fun τ _ => (hpt _ (hmem τ)).2 _
  rw [pathIntegral_add hθc hΦc, pathIntegral_differential_loop hγ hper
    (fun τ => (hpt _ (hmem τ)).1) hΦc, add_zero, h0] at h1
  exact h1.symm

include ht hta

/-- **The smoothed sum has no integral along a loop** off the points along which no order has
one. -/
theorem IsFormSeries.pathIntegral_smoothedField_eq_zero {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hper : Function.Periodic γ 1)
    (hγP : range γ ⊆ (range P.point)ᶜ) (h0 : ∀ k, pathIntegral (U k) γ = 0) :
    pathIntegral (smoothedField P r b β (formSeriesSum U t)
      fun j => primitiveSum (fun k => d k j) t) γ = 0 := by
  have hβ0 : IsDiscCutOff r (fun _ : κ => (0 : ℝ)) b β := ⟨fun _ => le_rfl,
    fun j => (hβ.nonneg j).trans_lt (hβ.radius_lt j), hβ.smooth, hβ.one, hβ.le_two_mul,
    hβ.support⟩
  set v : ∀ τ, TangentSpace (𝓡 2) (γ τ) := fun τ => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ τ (1 : ℝ)
  set f : ℕ → ℝ → ℂ := fun k τ => t ^ k *
    smoothedField P r b β (U k) (fun j => discPrimitive (d k j)) (γ τ) (v τ)
  set g : ℝ → ℂ := fun τ => smoothedField P r b β (formSeriesSum U t)
    (fun j => primitiveSum (fun k => d k j) t) (γ τ) (v τ)
  -- a geometric bound on each compact interval
  obtain ⟨C, θ, hC0, hθ, hθ1, hb⟩ : ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, HasSum (fun k => f k τ) (g τ) ∧ ∀ k, ‖f k τ‖ ≤ C * θ ^ k := by
    refine isCompact_Icc.induction_on (p := fun A => ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
        ∀ τ ∈ A, HasSum (fun k => f k τ) (g τ) ∧ ∀ k, ‖f k τ‖ ≤ C * θ ^ k)
      ⟨0, 0, le_rfl, le_rfl, one_pos, fun τ hτ => hτ.elim⟩
      (fun A B hAB ⟨C, θ, h1, h2, h3, h4⟩ => ⟨C, θ, h1, h2, h3, fun τ hτ => h4 τ (hAB hτ)⟩)
      (fun A B ⟨C, θ, h1, h2, h3, h4⟩ ⟨C', θ', h1', h2', h3', h4'⟩ => ?_) fun τ _ => ?_
    · refine ⟨max C C', max θ θ', h1.trans (le_max_left _ _), h2.trans (le_max_left _ _),
        max_lt h3 h3', fun τ hτ => ?_⟩
      rcases hτ with hτ | hτ
      · exact ⟨(h4 τ hτ).1, fun k => ((h4 τ hτ).2 k).trans (mul_le_mul (le_max_left _ _)
          (pow_le_pow_left₀ h2 (le_max_left _ _) k) (by positivity)
            (h1.trans (le_max_left _ _)))⟩
      · exact ⟨(h4' τ hτ).1, fun k => ((h4' τ hτ).2 k).trans (mul_le_mul (le_max_right _ _)
          (pow_le_pow_left₀ h2' (le_max_right _ _) k) (by positivity)
            (h1'.trans (le_max_right _ _)))⟩
    · obtain ⟨φ, hφ, V, hV, hyV, hVs, A, θ, hA, hθ, hθ1, hle⟩ :=
        hF.exists_smoothedField_bound hC hβ ht hta (γ τ)
      have hc : ContinuousAt (fun σ => coordinateDifferential φ (γ σ) (v σ)) τ :=
        (continuousOn_differential_velocity φ.open_source (hsm φ hφ) hγ).continuousAt
          (hγ.continuous.continuousAt (φ.open_source.mem_nhds (hVs hyV)))
      set D := ‖coordinateDifferential φ (γ τ) (v τ)‖ + 1
      have hN : ∀ᶠ σ in 𝓝 τ, γ σ ∈ V ∧ ‖coordinateDifferential φ (γ σ) (v σ)‖ < D :=
        (hγ.continuous.continuousAt.eventually (hV.mem_nhds hyV)).and
          (hc.norm.eventually_lt_const (lt_add_one _))
      refine ⟨_, mem_nhdsWithin_of_mem_nhds hN, A * D, θ, mul_nonneg hA (by positivity), hθ, hθ1,
        fun σ hσ => ⟨(hle _ hσ.1 _).1, fun k => ((hle _ hσ.1 _).2 k).trans ?_⟩⟩
      rw [mul_right_comm A D]
      exact mul_le_mul_of_nonneg_left hσ.2.le (by positivity)
  have hI : ∀ τ ∈ uIoc (0 : ℝ) 1, τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    rw [uIoc_of_le zero_le_one] at hτ
    exact Ioc_subset_Icc_self hτ
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (F := f) (f := g) (fun k (_ : ℝ) => C * θ ^ k)
    (fun k => ((continuous_const.mul (((hF.hasDiscPrimitives hC k).isClosedField_smoothedField hC
      hβ0 hsm).continuous_velocity hγ))).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun τ hτ => (hb τ (hI τ hτ)).2 k)
    (Eventually.of_forall fun _ _ => (summable_geometric_of_lt_one hθ hθ1).mul_left C)
    intervalIntegrable_const
    (Eventually.of_forall fun τ hτ => (hb τ (hI τ hτ)).1)
  refine hint.unique ((hasSum_zero (β := ℕ)).congr_fun fun k => ?_)
  show ∫ τ in (0 : ℝ)..1, f k τ = 0
  rw [intervalIntegral.integral_const_mul]
  exact mul_eq_zero_of_right _
    (hF.pathIntegral_smoothed_order_eq_zero hC hβ hsm hγ hper hγP (h0 k))

end Series

end FarTopology.ConformalBlocks

end
