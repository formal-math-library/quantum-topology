/-
The atlas with metrics of a manifold in which a piece is replaced by a tube.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelParamAtlas
import Canon.Lemmas.Riemannian.Geometrisation.CoreSurgeryParam
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.ParamAtlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Replacing a piece by a tube

An open part `O` of a Riemannian manifold is carried by an injective map `k` into a space in which
a solid torus with collar (`Hyperbolic.TubeGluing`) fills up what is missing, the collar lying
in the image of `O` with a metric that is there a warped metric `dr² + (c f)² dx² + (c h)² dy²`,
equal to the hyperbolic one near the core circle.  The charts of `O`, the polar coordinates of the
tube and the coordinates near its core circle then carry compatible metrics.

* `Riemannian.CoreSurgery`: the data.
* `Riemannian.CoreSurgery.atlas`: the `Riemannian.ParamAtlas` of the space.
-/

open Bundle Set Metric Topology Riemannian Hyperbolic
open scoped Manifold ContDiff
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

/-- The open slab beyond the radius of gluing. -/
def Hyperbolic.TubeGluing.slab {N : Type*} [TopologicalSpace N] (G : TubeGluing N) : Set E3 :=
  {z | G.R < z 0 ∧ z 0 < G.reach}

namespace Riemannian

/-- A map that pulls a metric back to a metric has a smooth local inverse, which pulls back the
other way. -/
theorem PullsBackNear.exists_localInverse {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m m' : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    {T : E → E} {y : E} (hm : IsMetricOn m U) (hy : y ∈ U) (hT : ContDiffAt ℝ ∞ T y)
    (hp : PullsBackNear m m' T y) :
    ∃ σ : E → E, ContDiffAt ℝ ∞ σ (T y) ∧ σ (T y) = y ∧ (∀ᶠ z in 𝓝 (T y), T (σ z) = z) ∧
      PullsBackNear m' m σ (T y) := by
  have hinj : Function.Injective (fderiv ℝ T y).toLinearMap :=
    injective_fderiv_of_pullsBack hm hy hp
  let L : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hd : HasFDerivAt T (L : E →L[ℝ] E) y := by
    have e : (L : E →L[ℝ] E) = fderiv ℝ T y := by
      ext v
      rfl
    rw [e]
    exact (hT.differentiableAt (by simp)).hasFDerivAt
  have hσy := hT.localInverse_apply_image hd (by simp)
  have hright : ∀ᶠ z in 𝓝 (T y), T (hT.localInverse hd (by simp) z) = z :=
    (hT.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  have hσ := hT.to_localInverse hd (by simp)
  refine ⟨_, hσ, hσy, hright, PullsBackNear.of_rightInverse (by rw [hσy]; exact hp) ?_
    (hσ.of_le (by simp)) hright⟩
  rw [hσy]
  exact ((hT.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
    fun z hz => hz.differentiableAt one_ne_zero

/-- The data of the replacement of a piece by a tube. -/
structure CoreSurgery {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x))
    (N : Type*) [TopologicalSpace N] where
  /-- The solid torus with collar. -/
  tube : TubeGluing N
  /-- The part that is kept. -/
  part : Set M
  /-- The index of charts covering the part that is kept. -/
  idx : Type
  /-- Charts covering the part that is kept. -/
  chart : idx → OpenPartialHomeomorph M E3
  /-- The inclusion of the part that is kept. -/
  incl : M → N
  /-- The warping function of the meridian direction. -/
  f : ℝ → ℝ
  /-- The warping function of the core direction. -/
  h : ℝ → ℝ
  /-- The collar in the part that is kept. -/
  collar : E3 → M
  isOpen_part : IsOpen part
  mem_atlas : ∀ a, chart a ∈ atlas E3 M
  exists_mem_source : ∀ x ∈ part, ∃ a, x ∈ (chart a).source
  continuousOn_incl : ContinuousOn incl part
  injOn_incl : InjOn incl part
  contDiff_f : ContDiff ℝ ∞ f
  contDiff_h : ContDiff ℝ ∞ h
  eq_hyperbolic : ∀ r, r ≤ tube.core → f r = Real.sinh r ∧ h r = Real.cosh r
  f_pos : ∀ r, 0 < r → 0 < f r
  h_pos : ∀ r, 0 < h r
  contMDiffOn_collar : ContMDiffOn (𝓡 3) (𝓡 3) ∞ collar tube.slab
  mapsTo_collar : MapsTo collar tube.slab part
  incl_collar : ∀ z ∈ tube.slab, incl (collar z) = tube.outside z
  inner_collar : ∀ z ∈ tube.slab, ∀ u v : E3, g.inner (collar z)
    (mfderiv (𝓡 3) (𝓡 3) collar z u) (mfderiv (𝓡 3) (𝓡 3) collar z v) =
      warpedMetric (fun r => tube.c * f r) (fun r => tube.c * h r) z u v
  incl_notMem : ∀ x ∈ part, incl x ∉ range tube.inside
  cover : ∀ p, p ∈ incl '' part ∨ p ∈ range tube.inside

namespace CoreSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}
  {N : Type*} [TopologicalSpace N] (P : CoreSurgery g N)

/-- The metric of the tube. -/
def tubeMetric : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  warpedMetric (fun r => P.tube.c * P.f r) fun r => P.tube.c * P.h r

/-- The domain of a chart of the part that is kept. -/
def pieceDom (a : P.idx) : Set E3 :=
  (P.chart a).target ∩ (P.chart a).symm ⁻¹' P.part

/-- The parametrisation of a chart of the part that is kept. -/
def pieceParam (a : P.idx) (y : E3) : N :=
  P.incl ((P.chart a).symm y)

/-- The domain of a chart of the part that is kept is open. -/
theorem isOpen_pieceDom (a : P.idx) : IsOpen (P.pieceDom a) :=
  (P.chart a).isOpen_inter_preimage_symm P.isOpen_part

/-- The slab is open. -/
theorem isOpen_slab : IsOpen P.tube.slab :=
  (isOpen_lt continuous_const (coord 0).continuous).inter
    (isOpen_lt (coord 0).continuous continuous_const)

/-- The metric of the tube is a metric on its domain. -/
theorem isMetricOn_tubeMetric : IsMetricOn P.tubeMetric P.tube.dom :=
  ⟨P.tube.isOpen_dom, (contDiff_warpedMetric (contDiff_const.mul P.contDiff_f)
    (contDiff_const.mul P.contDiff_h)).contDiffOn,
    fun z u v => warpedMetric_comm (fun r => P.tube.c * P.f r) (fun r => P.tube.c * P.h r) z u v,
    fun z hz _ hu => warpedMetric_self_pos (f := fun r => P.tube.c * P.f r)
      (h := fun r => P.tube.c * P.h r) (y := z) (mul_pos P.tube.c_pos (P.f_pos _ hz.1)).ne'
      (mul_pos P.tube.c_pos (P.h_pos _)).ne' hu⟩

/-- Near the core the metric of the tube is the hyperbolic one. -/
theorem tubeMetric_eventuallyEq {y : E3} (hy : y 0 < P.tube.core) :
    ∀ᶠ z in 𝓝 y, P.tubeMetric z = warpedMetric (fun r => P.tube.c * tubeF P.tube.core r)
      (fun r => P.tube.c * tubeH P.tube.core r) z := by
  filter_upwards [(isOpen_lt (coord 0).continuous continuous_const).mem_nhds hy] with z hz
  replace hz : z 0 < P.tube.core := hz
  obtain ⟨e1, e2⟩ := P.eq_hyperbolic (z 0) (le_of_lt hz)
  exact PinchedFilling.warpedMetric_congr (by rw [e1, tubeF_of_le (le_of_lt hz)])
    (by rw [e2, tubeH_of_le (le_of_lt hz)])

/-- The collar, read in a chart. -/
theorem pullsBackNear_collar (a : P.idx) {z : E3} (hz : z ∈ P.tube.slab)
    (ha : P.collar z ∈ (P.chart a).source) :
    ContDiffAt ℝ ∞ (P.chart a ∘ P.collar) z ∧
      PullsBackNear P.tubeMetric (chartMetric g.inner (P.chart a)) (P.chart a ∘ P.collar) z := by
  have hc : ∀ w ∈ P.tube.slab, ContMDiffAt (𝓡 3) (𝓡 3) ∞ P.collar w := fun w hw =>
    P.contMDiffOn_collar.contMDiffAt (P.isOpen_slab.mem_nhds hw)
  have he : ∀ x ∈ (P.chart a).source, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (P.chart a) x := fun x hx =>
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (P.mem_atlas a)) hx
  refine ⟨contMDiffAt_iff_contDiffAt.1 ((he _ ha).comp z (hc z hz)), ?_⟩
  filter_upwards [P.isOpen_slab.mem_nhds hz,
    (hc z hz).continuousAt.preimage_mem_nhds ((P.chart a).open_source.mem_nhds ha)] with w hw hw'
  intro u v
  have hd : fderiv ℝ (P.chart a ∘ P.collar) w =
      (mfderiv (𝓡 3) (𝓡 3) (P.chart a) (P.collar w) : E3 →L[ℝ] E3).comp
        (mfderiv (𝓡 3) (𝓡 3) P.collar w : E3 →L[ℝ] E3) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp w ((he _ hw').mdifferentiableAt (by simp))
      ((hc w hw).mdifferentiableAt (by simp))]
  rw [hd]
  exact (P.inner_collar w hw u v).symm.trans
    (chartMetric_form_mfderiv g.inner (P.mem_atlas a) hw' _ _).symm

/-- A point of the part that is kept and a point of the tube with the same image. -/
theorem eq_collar_of_pieceParam_eq {a : P.idx} {y z : E3} (hy : y ∈ P.pieceDom a)
    (hz : z ∈ P.tube.dom) (h : P.pieceParam a y = P.tube.param z) :
    z ∈ P.tube.slab ∧ P.collar z = (P.chart a).symm y := by
  have hR : P.tube.R < z 0 := by
    by_contra hle
    rw [P.tube.param_of_le (not_lt.1 hle)] at h
    exact P.incl_notMem _ hy.2 ⟨_, h.symm⟩
  refine ⟨⟨hR, hz.2⟩, P.injOn_incl (P.mapsTo_collar ⟨hR, hz.2⟩) hy.2 ?_⟩
  rw [P.incl_collar z ⟨hR, hz.2⟩, ← P.tube.param_of_ge hR.le]
  exact h.symm

/-- A point of the tube and a point near the core circle with the same image. -/
theorem polar_eq_core_of_param_eq {z y : E3} (hz : z ∈ P.tube.dom)
    (hy : y ∈ PinchedFilling.domCore P.tube.core) (h : P.tube.param z = P.tube.coreParam y) :
    z 0 < P.tube.core ∧
      Tube.polar P.tube.R P.tube.c P.tube.shear P.tube.height z =
        Tube.core P.tube.R P.tube.c P.tube.shear P.tube.height
          (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)) := by
  have hle : z 0 ≤ P.tube.R := by
    by_contra hgt
    rw [P.tube.param_of_ge (not_le.1 hgt).le] at h
    exact P.tube.outside_notMem z (not_le.1 hgt) hz.2 ⟨_, h.symm⟩
  rw [P.tube.param_of_le hle] at h
  have h' := P.tube.injective_inside h
  refine ⟨?_, h'⟩
  have hn := congrArg (fun q : closedBall (0 : ℂ) 1 × Circle => ‖(q.1 : ℂ)‖) h'
  rw [Tube.norm_polar_fst P.tube.R_pos ⟨hz.1.le, hle⟩,
    Tube.norm_core_fst P.tube.R_pos (lt_of_lt_of_le hy P.tube.core_le).le,
    div_left_inj' P.tube.R_pos.ne'] at hn
  rw [hn]
  exact hy

/-- **Chart to chart.** -/
theorem exists_transition_piece_piece {a b : P.idx} {y y' : E3} (hy : y ∈ P.pieceDom a)
    (hy' : y' ∈ P.pieceDom b) (h : P.pieceParam a y = P.pieceParam b y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ w in 𝓝 y, P.pieceParam b (τ w) = P.pieceParam a w) ∧
      PullsBackNear (chartMetric g.inner (P.chart a)) (chartMetric g.inner (P.chart b)) τ y := by
  have hx := P.injOn_incl hy.2 hy'.2 h
  have hs : (P.chart a).symm y ∈ (P.chart b).source := hx ▸ (P.chart b).map_target hy'.1
  refine ⟨P.chart b ∘ (P.chart a).symm,
    contDiffAt_transition (P.mem_atlas a) (P.mem_atlas b) hy.1 hs,
    by rw [Function.comp_apply, hx, (P.chart b).right_inv hy'.1], ?_,
    pullsBackNear_chartMetric g (P.mem_atlas a) (P.mem_atlas b) hy.1 hs⟩
  filter_upwards [((P.chart a).symm.continuousAt (by simpa using hy.1)).preimage_mem_nhds
    ((P.chart b).open_source.mem_nhds hs)] with w hw
  exact congrArg P.incl ((P.chart b).left_inv hw)

/-- **Tube to chart.** -/
theorem exists_transition_tube_piece {a : P.idx} {z y' : E3} (hz : z ∈ P.tube.dom)
    (hy' : y' ∈ P.pieceDom a) (h : P.tube.param z = P.pieceParam a y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ z ∧ τ z = y' ∧
      (∀ᶠ w in 𝓝 z, P.pieceParam a (τ w) = P.tube.param w) ∧
      PullsBackNear P.tubeMetric (chartMetric g.inner (P.chart a)) τ z := by
  obtain ⟨hs, he⟩ := P.eq_collar_of_pieceParam_eq hy' hz h.symm
  have ha : P.collar z ∈ (P.chart a).source := he ▸ (P.chart a).map_target hy'.1
  obtain ⟨hd, hp⟩ := P.pullsBackNear_collar a hs ha
  refine ⟨P.chart a ∘ P.collar, hd,
    by rw [Function.comp_apply, he, (P.chart a).right_inv hy'.1], ?_, hp⟩
  filter_upwards [P.isOpen_slab.mem_nhds hs,
    (P.contMDiffOn_collar.contMDiffAt (P.isOpen_slab.mem_nhds hs)).continuousAt.preimage_mem_nhds
      ((P.chart a).open_source.mem_nhds ha)] with w hw hw'
  rw [pieceParam, Function.comp_apply, (P.chart a).left_inv hw', P.incl_collar w hw,
    P.tube.param_of_ge hw.1.le]

/-- **Chart to tube.** -/
theorem exists_transition_piece_tube {a : P.idx} {y z' : E3} (hy : y ∈ P.pieceDom a)
    (hz' : z' ∈ P.tube.dom) (h : P.pieceParam a y = P.tube.param z') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = z' ∧
      (∀ᶠ w in 𝓝 y, P.tube.param (τ w) = P.pieceParam a w) ∧
      PullsBackNear (chartMetric g.inner (P.chart a)) P.tubeMetric τ y := by
  obtain ⟨hs, he⟩ := P.eq_collar_of_pieceParam_eq hy hz' h
  have ha : P.collar z' ∈ (P.chart a).source := he ▸ (P.chart a).map_target hy.1
  obtain ⟨hd, hp⟩ := P.pullsBackNear_collar a hs ha
  have hTz : (P.chart a ∘ P.collar) z' = y := by
    rw [Function.comp_apply, he, (P.chart a).right_inv hy.1]
  obtain ⟨σ, hσ, hσy, hinv, hσm⟩ := hp.exists_localInverse P.isMetricOn_tubeMetric hz' hd
  rw [hTz] at hσ hσy hinv hσm
  refine ⟨σ, hσ, hσy, ?_, hσm⟩
  have hin : ∀ᶠ w in 𝓝 y, σ w ∈ P.tube.slab :=
    hσ.continuousAt.eventually_mem (P.isOpen_slab.mem_nhds (hσy.symm ▸ hs))
  have hcol : ∀ᶠ w in 𝓝 y, P.collar (σ w) ∈ (P.chart a).source := by
    have hc := (P.contMDiffOn_collar.contMDiffAt (P.isOpen_slab.mem_nhds hs)).continuousAt
    rw [← hσy] at hc ha
    exact (hc.comp hσ.continuousAt).eventually_mem ((P.chart a).open_source.mem_nhds ha)
  filter_upwards [hin, hcol, hinv] with w hw hwc hwi
  rw [P.tube.param_of_ge hw.1.le, ← P.incl_collar _ hw, pieceParam]
  congr 1
  conv_rhs => rw [← hwi]
  exact ((P.chart a).left_inv hwc).symm

/-- **Tube to tube.** -/
theorem exists_transition_tube_tube {z z' : E3} (hz : z ∈ P.tube.dom) (hz' : z' ∈ P.tube.dom)
    (h : P.tube.param z = P.tube.param z') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ z ∧ τ z = z' ∧
      (∀ᶠ w in 𝓝 z, P.tube.param (τ w) = P.tube.param w) ∧
      PullsBackNear P.tubeMetric P.tubeMetric τ z := by
  obtain ⟨h0, m, n, h1, h2⟩ := P.tube.eq_of_param_eq hz hz' h
  refine ⟨fun w => w + !₂[0, m * (2 * Real.pi / P.tube.c) + n * P.tube.shear, n * P.tube.height],
    (contDiff_id.add contDiff_const).contDiffAt, ?_, ?_,
    PinchedFilling.pullsBackNear_add_const _ _ (by simp) z⟩
  · ext i
    fin_cases i <;> simp [h0, h1, h2, add_assoc]
  · filter_upwards [(isOpen_lt (coord 0).continuous continuous_const).mem_nhds hz.2] with w hw
    exact P.tube.param_add m n hw

/-- **Tube to core.** -/
theorem exists_transition_tube_core {z y' : E3} (hz : z ∈ P.tube.dom)
    (hy' : y' ∈ PinchedFilling.domCore P.tube.core) (h : P.tube.param z = P.tube.coreParam y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ z ∧ τ z = y' ∧
      (∀ᶠ w in 𝓝 z, P.tube.coreParam (τ w) = P.tube.param w) ∧
      PullsBackNear P.tubeMetric (warpedMetric Real.exp Real.exp) τ z := by
  obtain ⟨hlt, heq⟩ := P.polar_eq_core_of_param_eq hz hy' h
  obtain ⟨τ, hτ, hτy, hτp, -, hτm⟩ := PinchedFilling.exists_transition_polar_core
    (ρ := P.tube.core) P.tube.R_pos P.tube.c_pos P.tube.height_ne hz.1
    (hlt.trans_le P.tube.core_le) (lt_of_lt_of_le hy' P.tube.core_le) heq
  refine ⟨τ, hτ.contDiffAt, hτy, ?_, (hτm z hlt).congr_left (P.tubeMetric_eventuallyEq hlt)⟩
  have hopen : IsOpen {w : E3 | 0 < w 0 ∧ w 0 < P.tube.core} :=
    (isOpen_lt continuous_const (coord 0).continuous).inter
      (isOpen_lt (coord 0).continuous continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hz.1, hlt⟩] with w hw
  rw [P.tube.param_of_le (hw.2.le.trans P.tube.core_le), TubeGluing.coreParam, hτp w hw.1]

/-- **Core to tube.** -/
theorem exists_transition_core_tube {y z' : E3} (hy : y ∈ PinchedFilling.domCore P.tube.core)
    (hz' : z' ∈ P.tube.dom) (h : P.tube.coreParam y = P.tube.param z') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = z' ∧
      (∀ᶠ w in 𝓝 y, P.tube.param (τ w) = P.tube.coreParam w) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp) P.tubeMetric τ y := by
  obtain ⟨hlt, heq⟩ := P.polar_eq_core_of_param_eq hz' hy h.symm
  obtain ⟨σ, hσ, hσy, hσp, hσm⟩ := PinchedFilling.exists_transition_core_polar
    (ρ := P.tube.core) P.tube.R_pos P.tube.c_pos P.tube.height_ne hz'.1
    (hlt.trans_le P.tube.core_le) hlt (lt_of_lt_of_le hy P.tube.core_le) heq.symm
  refine ⟨σ, hσ, hσy, ?_, hσm.congr_right hσ.continuousAt
    (by rw [hσy]; exact P.tubeMetric_eventuallyEq hlt)⟩
  have hopen : IsOpen {w : E3 | 0 < w 0 ∧ w 0 < P.tube.core} :=
    (isOpen_lt continuous_const (coord 0).continuous).inter
      (isOpen_lt (coord 0).continuous continuous_const)
  filter_upwards [hσp, hσ.continuousAt.eventually_mem
    (hopen.mem_nhds (by rw [hσy]; exact ⟨hz'.1, hlt⟩))] with w hw hw1
  rw [P.tube.param_of_le (hw1.2.le.trans P.tube.core_le), hw, TubeGluing.coreParam]

/-- **Core to core.** -/
theorem exists_transition_core_core {y y' : E3} (hy : y ∈ PinchedFilling.domCore P.tube.core)
    (hy' : y' ∈ PinchedFilling.domCore P.tube.core)
    (h : P.tube.coreParam y = P.tube.coreParam y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ w in 𝓝 y, P.tube.coreParam (τ w) = P.tube.coreParam w) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp) (warpedMetric Real.exp Real.exp) τ y := by
  obtain ⟨τ, hτ, hτy, hτp, -, hτm⟩ := PinchedFilling.exists_transition_core_core P.tube.R_pos
    P.tube.c_pos P.tube.height_ne (lt_of_lt_of_le hy P.tube.core_le)
    (lt_of_lt_of_le hy' P.tube.core_le) (P.tube.injective_inside h)
  exact ⟨τ, hτ.contDiffAt, hτy, Filter.Eventually.of_forall fun z => by
    rw [TubeGluing.coreParam, TubeGluing.coreParam, hτp z], hτm y⟩

/-- A chart of the part that is kept does not meet the neighbourhood of the core circle. -/
theorem pieceParam_ne_coreParam {a : P.idx} {y y' : E3} (hy : y ∈ P.pieceDom a) :
    P.pieceParam a y ≠ P.tube.coreParam y' :=
  fun h => P.incl_notMem _ hy.2 ⟨_, h.symm⟩

/-- The pieces cover the space. -/
theorem exists_eq (p : N) :
    (∃ a, ∃ y ∈ P.pieceDom a, P.pieceParam a y = p) ∨
      (∃ z : E3, 0 < z 0 ∧ z 0 ≤ P.tube.R ∧ P.tube.param z = p) ∨
      ∃ y, (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1 = 0 ∧
        P.tube.coreParam y = p := by
  rcases P.cover p with ⟨x, hx, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨a, ha⟩ := P.exists_mem_source x hx
    refine Or.inl ⟨a, P.chart a x, ⟨(P.chart a).map_source ha, ?_⟩, ?_⟩
    · show (P.chart a).symm (P.chart a x) ∈ P.part
      rw [(P.chart a).left_inv ha]
      exact hx
    · rw [pieceParam, (P.chart a).left_inv ha]
  · by_cases hq : (q.1 : ℂ) = 0
    · obtain ⟨w, hw, hwq⟩ := Tube.exists_core_eq (τ := P.tube.shear) P.tube.R_pos P.tube.c_pos
        P.tube.height_ne q
      rw [hq, norm_zero, mul_zero, norm_eq_zero] at hw
      refine Or.inr (Or.inr ⟨UpperHalfSpace.horo (Tube.fermiHomeomorph w), ?_, ?_⟩)
      · rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hw]
      · rw [TubeGluing.coreParam, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hwq]
    · exact Or.inr (Or.inl (P.tube.exists_param_eq_inside hq))

variable [ChartedSpace E3 N]

/-- A chart of the part that is kept is a local homeomorphism into the space. -/
theorem isLocalHomeomorphOn_pieceParam (a : P.idx) :
    IsLocalHomeomorphOn (P.pieceParam a) (P.pieceDom a) :=
  isLocalHomeomorphOn_of_injOn_nhds (P.isOpen_pieceDom a)
    (P.continuousOn_incl.comp ((P.chart a).continuousOn_symm.mono inter_subset_left)
      fun _ hy => hy.2)
    fun _ hy => ⟨P.pieceDom a, P.isOpen_pieceDom a, hy, fun _ hz _ hz' h =>
      (P.chart a).symm.injOn hz.1 hz'.1 (P.injOn_incl hz.2 hz'.2 h)⟩

/-- The atlas of the space. -/
def atlas : ParamAtlas 3 N where
  ι := P.idx ⊕ (Unit ⊕ Unit)
  dom := Sum.elim P.pieceDom
    (Sum.elim (fun _ => P.tube.dom) fun _ => PinchedFilling.domCore P.tube.core)
  param := Sum.elim P.pieceParam (Sum.elim (fun _ => P.tube.param) fun _ => P.tube.coreParam)
  metric := Sum.elim (fun a => chartMetric g.inner (P.chart a))
    (Sum.elim (fun _ => P.tubeMetric) fun _ => warpedMetric Real.exp Real.exp)
  isOpen_dom := by
    rintro (a | u | u)
    · exact P.isOpen_pieceDom a
    · exact P.tube.isOpen_dom
    · exact PinchedFilling.isOpen_domCore _
  isLocalHomeomorphOn := by
    rintro (a | u | u)
    · exact P.isLocalHomeomorphOn_pieceParam a
    · exact P.tube.isLocalHomeomorphOn_param
    · exact P.tube.isLocalHomeomorphOn_coreParam
  cover p := by
    rcases P.exists_eq p with ⟨a, y, hy, h⟩ | ⟨z, h0, h1, h⟩ | ⟨y, hy, h⟩
    · exact ⟨.inl a, y, hy, h⟩
    · exact ⟨.inr (.inl ()), z, ⟨h0, h1.trans_lt P.tube.lt_reach⟩, h⟩
    · refine ⟨.inr (.inr ()), y, ?_, h⟩
      show ‖_‖ < P.tube.core
      rw [hy, norm_zero]
      exact P.tube.core_pos
  contDiffOn_metric := by
    rintro (a | u | u)
    · exact (contDiffOn_chartMetric g (P.mem_atlas a)).mono inter_subset_left
    · exact P.isMetricOn_tubeMetric.contDiffOn
    · exact contDiff_warpedMetric_exp.contDiffOn
  symm := by
    rintro (a | u | u) y - v w
    · exact (isMetricOn_chartMetric g (P.mem_atlas a)).symm y v w
    · exact P.isMetricOn_tubeMetric.symm y v w
    · exact warpedMetric_comm Real.exp Real.exp y v w
  pos := by
    rintro (a | u | u) y hy v hv
    · exact (isMetricOn_chartMetric g (P.mem_atlas a)).pos y hy.1 v hv
    · exact P.isMetricOn_tubeMetric.pos y hy v hv
    · exact warpedMetric_self_pos (f := Real.exp) (h := Real.exp) (y := y) (Real.exp_ne_zero _)
        (Real.exp_ne_zero _) hv
  transition := by
    rintro (a | u | u) (b | v | v) y hy y' hy' h
    · exact P.exists_transition_piece_piece hy hy' h
    · exact P.exists_transition_piece_tube hy hy' h
    · exact (P.pieceParam_ne_coreParam hy h).elim
    · exact P.exists_transition_tube_piece hy hy' h
    · exact P.exists_transition_tube_tube hy hy' h
    · exact P.exists_transition_tube_core hy hy' h
    · exact (P.pieceParam_ne_coreParam hy' h.symm).elim
    · exact P.exists_transition_core_tube hy hy' h
    · exact P.exists_transition_core_core hy hy' h

end CoreSurgery

end Riemannian
