/-
The three-sphere as three-space with a point at infinity, for tests of propagators.
-/
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The three-sphere with two charts

The one-point compactification of `ℝ³` with the coordinates `x` off `∞` and `w = x / ‖x‖²` off
`0`: a compact smooth three-manifold, homeomorphic to the sphere of `ℝ⁴`, oriented by the standard
orientation of the coordinates `x`.  The inverse `end₃` of the coordinates `w` parametrises a
neighbourhood of `∞`, reversing the orientation.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold.PropagatorWitnesses

/-- Three-space. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The inversion in the unit sphere. -/
abbrev inv₃ : E → E := EuclideanGeometry.inversion 0 1

theorem norm_inv₃ (x : E) : ‖inv₃ x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp [EuclideanGeometry.inversion, norm_smul]
    field_simp

theorem inv₃_inv₃ (x : E) : inv₃ (inv₃ x) = x :=
  EuclideanGeometry.inversion_inversion 0 one_ne_zero x

theorem inv₃_eq_zero {x : E} : inv₃ x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_inv₃, inv_eq_zero, norm_eq_zero]

theorem contDiffAt_inv₃ {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ inv₃ x :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx

theorem tendsto_inv₃_zero : Tendsto inv₃ (cocompact E) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_inv₃, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := E))

theorem tendsto_inv₃_infty : Tendsto inv₃ (𝓝[≠] 0) (cocompact E) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simpa only [norm_inv₃, Function.comp_def] using
    tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := E))

/-- The parametrisation of the complement of the origin by the inverted coordinates. -/
def end₃ (w : E) : OnePoint E := if w = 0 then OnePoint.infty else ↑(inv₃ w)

theorem end₃_zero : end₃ 0 = OnePoint.infty := if_pos rfl

theorem end₃_apply {w : E} (h : w ≠ 0) : end₃ w = ↑(inv₃ w) := if_neg h

theorem end₃_eq_infty {w : E} : end₃ w = OnePoint.infty ↔ w = 0 := by
  refine ⟨fun h => by_contra fun hw => ?_, fun h => h ▸ end₃_zero⟩
  rw [end₃_apply hw] at h
  exact OnePoint.coe_ne_infty _ h

theorem end₃_ne_zero (w : E) : end₃ w ≠ ((0 : E) : OnePoint E) := by
  by_cases hw : w = 0
  · rw [hw, end₃_zero]
    exact OnePoint.infty_ne_coe 0
  · rw [end₃_apply hw, Ne, OnePoint.coe_eq_coe]
    exact fun h => hw (inv₃_eq_zero.1 h)

theorem end₃_injective : Function.Injective end₃ := by
  intro a b h
  by_cases ha : a = 0
  · rw [ha, end₃_zero] at h
    rw [ha, end₃_eq_infty.1 h.symm]
  · have hb : b ≠ 0 := fun hb => ha (end₃_eq_infty.1 (by rw [h, hb, end₃_zero]))
    rw [end₃_apply ha, end₃_apply hb, OnePoint.coe_eq_coe] at h
    simpa [inv₃_inv₃] using congrArg inv₃ h

theorem continuous_end₃ : Continuous end₃ := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, end₃_zero]
    refine (OnePoint.tendsto_coe_infty.comp (f := inv₃) ?_).congr' ?_
    · rw [coclosedCompact_eq_cocompact]
      exact tendsto_inv₃_infty
    · filter_upwards [self_mem_nhdsWithin] with x hx using (end₃_apply hx).symm
  · refine ((OnePoint.continuous_coe.continuousAt).comp
      (contDiffAt_inv₃ hw).continuousAt).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with x hx using (end₃_apply hx).symm

/-- The coordinates `x`, off the point at infinity. -/
def chartX : OpenPartialHomeomorph (OnePoint E) E :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : E → OnePoint E)).symm

theorem chartX_coe (x : E) : chartX x = x :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv

theorem chartX_symm (x : E) : chartX.symm x = ↑x := rfl

theorem chartX_source : chartX.source = range ((↑) : E → OnePoint E) := by
  simp [chartX]

/-- The coordinates `w = x / ‖x‖²`, off the origin. -/
def chartW : OpenPartialHomeomorph (OnePoint E) E where
  toFun p := p.elim 0 inv₃
  invFun := end₃
  source := {↑(0 : E)}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := end₃_ne_zero w
  left_inv' p hp := by
    induction p using OnePoint.rec with
    | infty => exact end₃_zero
    | coe x =>
      have hx : x ≠ 0 := fun h => hp (by rw [h]; rfl)
      change end₃ (inv₃ x) = ↑x
      rw [end₃_apply (mt inv₃_eq_zero.1 hx), inv₃_inv₃]
  right_inv' w _ := by
    by_cases hw : w = 0
    · subst hw
      rw [end₃_zero]
      rfl
    · rw [end₃_apply hw]
      exact inv₃_inv₃ w
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun p hp := by
    refine ContinuousAt.continuousWithinAt ?_
    induction p using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty']
      rw [coclosedCompact_eq_cocompact]
      exact tendsto_inv₃_zero
    | coe x =>
      rw [OnePoint.continuousAt_coe]
      exact (contDiffAt_inv₃ fun h => hp (by rw [h]; rfl)).continuousAt
  continuousOn_invFun := continuous_end₃.continuousOn

theorem chartW_coe (x : E) : chartW x = inv₃ x := rfl

/-- The two charts. -/
@[reducible]
def chartedSpace : ChartedSpace E (OnePoint E) where
  atlas := {chartX, chartW}
  chartAt p := p.elim chartW fun _ => chartX
  mem_chart_source p := by
    induction p using OnePoint.rec with
    | infty => exact OnePoint.infty_ne_coe (0 : E)
    | coe x => exact chartX_source ▸ mem_range_self x
  chart_mem_atlas p := by
    induction p using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x => exact Or.inl rfl

attribute [local instance] chartedSpace

theorem chartAt_coe (x : E) : chartAt E (x : OnePoint E) = chartX := rfl

theorem chartAt_infty : chartAt E (OnePoint.infty : OnePoint E) = chartW := rfl

theorem contDiffOn_transition (e e' : OpenPartialHomeomorph (OnePoint E) E)
    (he : e ∈ atlas E (OnePoint E)) (he' : e' ∈ atlas E (OnePoint E)) :
    ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id.congr fun x _ => chartX_coe x
  · intro x hx
    have h : (x : OnePoint E) ≠ ((0 : E) : OnePoint E) := hx.2
    exact (contDiffAt_inv₃ fun hx0 => h (by rw [hx0])).contDiffWithinAt
  · intro w hw
    have h : end₃ w ∈ range ((↑) : E → OnePoint E) := chartX_source ▸ hw.2
    have hw0 : w ≠ 0 := fun h0 => by
      obtain ⟨x, hx⟩ := h
      rw [h0, end₃_zero] at hx
      exact OnePoint.coe_ne_infty x hx
    refine ((contDiffAt_inv₃ hw0).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with v hv
    change chartX (end₃ v) = inv₃ v
    rw [end₃_apply hv, chartX_coe]
  · exact contDiffOn_id.congr fun w _ => chartW.right_inv (mem_univ w)

theorem isManifold : IsManifold (𝓡 3) ∞ (OnePoint E) :=
  isManifold_of_contDiffOn (𝓡 3) ∞ (OnePoint E) fun e e' he he' => by
    simpa using contDiffOn_transition e e' he he'

attribute [local instance] isManifold

/-- The model is the three-sphere. -/
def homeomorphSphere : OnePoint E ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

/-- The differential of the inversion at a point other than the origin. -/
def dinv₃ {w : E} (hw : w ≠ 0) : E ≃ₗ[ℝ] E :=
  (ℝ ∙ w)ᗮ.reflection.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ E ((‖w‖⁻¹) ^ 2)
    (pow_ne_zero 2 (inv_ne_zero (norm_ne_zero_iff.2 hw))))

theorem dinv₃_apply {w : E} (hw : w ≠ 0) (v : E) : dinv₃ hw v = fderiv ℝ inv₃ w v := by
  rw [show fderiv ℝ inv₃ w = _ from (EuclideanGeometry.hasFDerivAt_inversion hw).fderiv]
  simp [dinv₃]

theorem map_dinv₃ {w : E} (hw : w ≠ 0) (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    _root_.Orientation.map (Fin (finrank ℝ E)) (dinv₃ hw) o = -o := by
  refine (_root_.Orientation.map_eq_neg_iff_det_neg _ (dinv₃ hw) (by simp)).2 ?_
  have hr : (dinv₃ hw : E →ₗ[ℝ] E) = ((‖w‖⁻¹) ^ 2) • (ℝ ∙ w)ᗮ.reflection.toLinearMap := by
    ext v : 1
    rfl
  rw [hr, LinearMap.det_smul, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hw, finrank_euclideanSpace_fin]
  have : 0 < ((‖w‖⁻¹) ^ 2) ^ 3 := pow_pos (pow_pos (inv_pos.2 (norm_pos_iff.2 hw)) 2) 3
  nlinarith

/-- The derivative of a change between two preferred coordinate systems. -/
theorem tangentCoordChange_eq {p q r : OnePoint E} {c : E → E}
    (h : (fun z => chartAt E q ((chartAt E p).symm z)) =ᶠ[𝓝 (chartAt E p r)] c) :
    tangentCoordChange (𝓡 3) p q r = fderiv ℝ c (chartAt E p r) := by
  rw [tangentCoordChange_def, show range (𝓡 3) = univ by simp, fderivWithin_univ]
  exact h.fderiv_eq

theorem end₃_eventuallyEq {w : E} (hw : w ≠ 0) :
    (fun z => chartX (end₃ z)) =ᶠ[𝓝 w] inv₃ := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hw] with z hz
  rw [end₃_apply hz, chartX_coe]

theorem tangentCoordChange_coe (a b x : E) :
    tangentCoordChange (𝓡 3) (a : OnePoint E) (b : OnePoint E) (x : OnePoint E) =
      ContinuousLinearMap.id ℝ E := by
  rw [tangentCoordChange_eq (c := id), fderiv_id]
  exact Eventually.of_forall fun z => chartX_coe z

theorem tangentCoordChange_to_infty {a x : E} :
    tangentCoordChange (𝓡 3) (a : OnePoint E) OnePoint.infty (x : OnePoint E) = fderiv ℝ inv₃ x := by
  rw [tangentCoordChange_eq (c := inv₃), chartAt_coe, chartX_coe]
  exact Eventually.of_forall fun z => rfl

theorem tangentCoordChange_of_infty {b x : E} (hx : x ≠ 0) :
    tangentCoordChange (𝓡 3) OnePoint.infty (b : OnePoint E) (x : OnePoint E) =
      fderiv ℝ inv₃ (inv₃ x) := by
  rw [tangentCoordChange_eq (c := inv₃)]
  · rfl
  · exact end₃_eventuallyEq (mt inv₃_eq_zero.1 hx)

/-- The standard orientation of the vector space `ℝ³`. -/
abbrev stdOrientation : _root_.Orientation ℝ E (Fin (finrank ℝ E)) :=
  (Orientation.euclidean 3).toFun 0

theorem map_refl_apply (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    _root_.Orientation.map (Fin (finrank ℝ E)) (LinearEquiv.refl ℝ E) o = o := by
  simp

/-- The standard orientation of the coordinates `x`, so the opposite one at infinity in the
coordinates `w`. -/
def orientation : Orientation (𝓡 3) (OnePoint E) where
  toFun p := p.elim (-stdOrientation) fun _ => stdOrientation
  locally_const p₀ := by
    induction p₀ using OnePoint.rec with
    | infty =>
      filter_upwards [isOpen_compl_singleton.mem_nhds (OnePoint.infty_ne_coe (0 : E))] with p hp
      induction p using OnePoint.rec with
      | infty =>
        refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, map_refl_apply _⟩
        exact (tangentCoordChange_self (I := 𝓡 3) (by simp)).symm
      | coe x =>
        have hx : x ≠ 0 := fun h => hp (by rw [h]; rfl)
        refine ⟨dinv₃ hx, fun v => ?_, map_dinv₃ hx _⟩
        rw [tangentCoordChange_to_infty]
        exact dinv₃_apply hx v
    | coe x₀ =>
      filter_upwards [OnePoint.isOpen_range_coe.mem_nhds (mem_range_self x₀)] with p hp
      obtain ⟨x, rfl⟩ := hp
      refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, map_refl_apply _⟩
      rw [tangentCoordChange_coe]
      rfl

theorem contMDiff_end₃ : ContMDiff (𝓡 3) (𝓡 3) ∞ end₃ := by
  intro w
  have h := contMDiffOn_chart_symm (I := 𝓡 3) (n := ∞) (x := (OnePoint.infty : OnePoint E))
  exact h.contMDiffAt (by simp [chartAt_infty, chartW])

theorem isLocalDiffeomorphOn_end₃ (s : Set E) :
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ end₃ s := fun w => by
  refine ⟨{ toPartialEquiv := chartW.toPartialEquiv.symm, open_source := isOpen_univ,
            open_target := chartW.open_source,
            contMDiffOn_toFun := contMDiffOn_chart_symm (x := (OnePoint.infty : OnePoint E)),
            contMDiffOn_invFun := contMDiffOn_chart (x := (OnePoint.infty : OnePoint E)) },
    mem_univ _, fun _ _ => rfl⟩

theorem hasMFDerivAt_coe (x : E) :
    HasMFDerivAt (𝓡 3) (𝓡 3) ((↑) : E → OnePoint E) x (ContinuousLinearMap.id ℝ E) := by
  refine ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ]
  refine (hasFDerivAt_id x).hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · exact Eventually.of_forall fun z => chartX_coe z
  · exact chartX_coe x

theorem hasMFDerivAt_end₃ {w : E} (hw : w ≠ 0) :
    HasMFDerivAt (𝓡 3) (𝓡 3) end₃ w (fderiv ℝ inv₃ w) := by
  have h := (hasMFDerivAt_coe (inv₃ w)).comp w
    ((contDiffAt_inv₃ hw).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  refine HasMFDerivAt.congr_of_eventuallyEq (f := fun z => ((inv₃ z : E) : OnePoint E)) h ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hw] with z hz using end₃_apply hz

theorem hasMFDerivAt_end₃_zero :
    HasMFDerivAt (𝓡 3) (𝓡 3) end₃ 0 (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_end₃.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ]
  rw [end₃_zero]
  refine (hasFDerivAt_id (0 : E)).hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · exact Eventually.of_forall fun z => chartW.right_inv (mem_univ z)
  · exact chartW.right_inv (mem_univ _)

theorem reindex_map (A : E ≃ₗ[ℝ] E) (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A o) =
      _root_.Orientation.map (Fin (finrank ℝ E)) A o := by
  simp

theorem preservesAt_end₃ (w : E) :
    (Orientation.euclidean 3).PreservesAt (-orientation) end₃ w := by
  by_cases hw : w = 0
  · subst hw
    refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
    · rw [hasMFDerivAt_end₃_zero.mfderiv]
      rfl
    · refine (reindex_map (LinearEquiv.refl ℝ E) stdOrientation).trans ?_
      change _ = -(orientation.toFun (end₃ 0))
      rw [end₃_zero]
      exact (map_refl_apply _).trans (neg_neg stdOrientation).symm
  · refine ⟨dinv₃ hw, fun v => ?_, ?_⟩
    · rw [(hasMFDerivAt_end₃ hw).mfderiv]
      exact dinv₃_apply hw v
    · refine (reindex_map (dinv₃ hw) stdOrientation).trans ?_
      change _ = -(orientation.toFun (end₃ w))
      rw [end₃_apply hw]
      exact map_dinv₃ hw _

end Manifold.PropagatorWitnesses
