/-
The atlas with metrics of a manifold filled by tubes of scalar curvature at least -6.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CuspTubeParam

/-!
# The atlas of a manifold filled by tubes

For filling data `D` and a tube in place of each cusp, the parametrisations of the thick part, of
the tubes and of the neighbourhoods of the core circles carry the hyperbolic metric, the warped
metrics of the tubes and again the hyperbolic metric.

* `Hyperbolic.CompleteStructure.FillingData.tubeAtlas`: they form a `Riemannian.ParamAtlas` of
  the model of the filled manifold.
-/

open Metric Set Topology Riemannian Hyperbolic
open scoped ContDiff

noncomputable section

namespace Hyperbolic.CompleteStructure.FillingData

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
variable {ι : Type} (D : S.FillingData ι) (T : ∀ i, CuspTube (D.chart i))

/-- **Thick part to tube.** -/
theorem exists_transition_paramThick_tubeParam {i : ι} {y z' : E3} (hy : y ∈ D.domThick)
    (hz' : z' ∈ D.tubeDom T i) (h : D.paramThick y = D.tubeParam T i z') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = z' ∧
      (∀ᶠ z in 𝓝 y, D.tubeParam T i (τ z) = D.paramThick z) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp) (T i).metric τ y := by
  obtain ⟨hlt, hproj⟩ := D.proj_eq_of_paramThick_eq_tubeParam T hy hz' h
  obtain ⟨τ, hτ, hτy, hτp, hτm⟩ := (T i).exists_transition_of_horo hlt hproj
  refine ⟨τ, hτ.contDiffAt, hτy, ?_, hτm⟩
  have hopen : IsOpen {z : E3 | (T i).seam < z 0 ∧ z 0 < (T i).seam + Real.log 2} :=
    (isOpen_lt continuous_const (coord 0).continuous).inter
      (isOpen_lt (coord 0).continuous continuous_const)
  filter_upwards [hτ.continuous.continuousAt.eventually_mem
    (hopen.mem_nhds (by rw [hτy]; exact ⟨hlt, hz'.2⟩))] with z hz
  have hmem := D.proj_tube_cuspPoint_mem_core T hz.1.le hz.2.le
  rw [D.tubeParam_eq_inl T hz.1.le hz.2, D.paramThick_of_mem ((hτp z) ▸ hmem)]
  congr 1
  exact Subtype.ext (hτp z)

/-- **Tube to thick part.** -/
theorem exists_transition_tubeParam_paramThick {i : ι} {z y' : E3} (hz : z ∈ D.tubeDom T i)
    (hy' : y' ∈ D.domThick) (h : D.tubeParam T i z = D.paramThick y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ z ∧ τ z = y' ∧
      (∀ᶠ w in 𝓝 z, D.paramThick (τ w) = D.tubeParam T i w) ∧
      PullsBackNear (T i).metric (warpedMetric Real.exp Real.exp) τ z := by
  obtain ⟨hlt, hproj⟩ := D.proj_eq_of_paramThick_eq_tubeParam T hy' hz h.symm
  obtain ⟨τ, hτ, hτy, hτp, hτm⟩ := (T i).exists_transition_horo hlt hproj.symm
  refine ⟨τ, hτ.contDiffAt, hτy, ?_, hτm⟩
  have hopen : IsOpen {z : E3 | (T i).seam < z 0 ∧ z 0 < (T i).seam + Real.log 2} :=
    (isOpen_lt continuous_const (coord 0).continuous).inter
      (isOpen_lt (coord 0).continuous continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hlt, hz.2⟩] with w hw
  have hmem := D.proj_tube_cuspPoint_mem_core T hw.1.le hw.2.le
  rw [D.tubeParam_eq_inl T hw.1.le hw.2, D.paramThick_of_mem ((hτp w).symm ▸ hmem)]
  congr 1
  exact Subtype.ext (hτp w)

/-- **Tube to tube.** -/
theorem exists_transition_tubeParam_tubeParam [TopologicalSpace ι] [DiscreteTopology ι]
    {i j : ι} {z z' : E3} (hz : z ∈ D.tubeDom T i) (hz' : z' ∈ D.tubeDom T j)
    (h : D.tubeParam T i z = D.tubeParam T j z') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ z ∧ τ z = z' ∧
      (∀ᶠ w in 𝓝 z, D.tubeParam T j (τ w) = D.tubeParam T i w) ∧
      PullsBackNear (T i).metric (T j).metric τ z := by
  obtain ⟨rfl, h0, m, n, hm, hn⟩ := D.eq_of_tubeParam_eq T hz hz' h
  refine ⟨fun w => w + !₂[0, m * ‖(D.chart i).w‖ + n * (D.chart i).shear,
    n * ((T i).stretch * (D.chart i).width)], (contDiff_id.add contDiff_const).contDiffAt, ?_,
    Filter.Eventually.of_forall (D.tubeParam_add T i m n),
    PinchedFilling.pullsBackNear_add_const _ _ (by simp) z⟩
  ext k
  fin_cases k
  · simp [h0]
  · simp [hm]
    ring
  · simp [hn]

/-- **Tube to core.** -/
theorem exists_transition_tubeParam_tubeCoreParam {i j : ι} {z y' : E3} (hz : z ∈ D.tubeDom T i)
    (hy' : y' ∈ PinchedFilling.domCore (T j).core)
    (h : D.tubeParam T i z = D.tubeCoreParam T j y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ z ∧ τ z = y' ∧
      (∀ᶠ w in 𝓝 z, D.tubeCoreParam T j (τ w) = D.tubeParam T i w) ∧
      PullsBackNear (T i).metric (warpedMetric Real.exp Real.exp) τ z := by
  obtain ⟨rfl, hlt, heq⟩ := D.polar_eq_core_of_tubeParam_eq T hz hy' h
  have hR := (T i).seam_pos
  obtain ⟨τ, hτ, hτy, hτp, -, hτm⟩ := PinchedFilling.exists_transition_polar_core
    (ρ := (T i).core) hR (D.chart i).scale_pos (T i).stretch_mul_width_ne_zero hz.1
    (hlt.trans_le (T i).core_le_seam) (lt_of_lt_of_le hy' (T i).core_le_seam) heq
  refine ⟨τ, hτ.contDiffAt, hτy, ?_,
    (hτm z hlt).congr_left ((T i).metric_eventuallyEq_of_lt hlt)⟩
  have hopen : IsOpen {w : E3 | 0 < w 0 ∧ w 0 < (T i).core} :=
    (isOpen_lt continuous_const (coord 0).continuous).inter
      (isOpen_lt (coord 0).continuous continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hz.1, hlt⟩] with w hw
  rw [D.tubeParam_of_le T hw.1 (hw.2.le.trans (T i).core_le_seam), tubeCoreParam, hτp w hw.1]

/-- **Core to tube.** -/
theorem exists_transition_tubeCoreParam_tubeParam {i j : ι} {y z' : E3}
    (hy : y ∈ PinchedFilling.domCore (T i).core) (hz' : z' ∈ D.tubeDom T j)
    (h : D.tubeCoreParam T i y = D.tubeParam T j z') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = z' ∧
      (∀ᶠ w in 𝓝 y, D.tubeParam T j (τ w) = D.tubeCoreParam T i w) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp) (T j).metric τ y := by
  obtain ⟨rfl, hlt, heq⟩ := D.polar_eq_core_of_tubeParam_eq T hz' hy h.symm
  have hR := (T j).seam_pos
  obtain ⟨σ, hσ, hσy, hσp, hσm⟩ := PinchedFilling.exists_transition_core_polar
    (ρ := (T j).core) hR (D.chart j).scale_pos (T j).stretch_mul_width_ne_zero hz'.1
    (hlt.trans_le (T j).core_le_seam) hlt (lt_of_lt_of_le hy (T j).core_le_seam) heq.symm
  refine ⟨σ, hσ, hσy, ?_, hσm.congr_right hσ.continuousAt
    (by rw [hσy]; exact (T j).metric_eventuallyEq_of_lt hlt)⟩
  have hopen : IsOpen {w : E3 | 0 < w 0 ∧ w 0 < (T j).core} :=
    (isOpen_lt continuous_const (coord 0).continuous).inter
      (isOpen_lt (coord 0).continuous continuous_const)
  filter_upwards [hσp, hσ.continuousAt.eventually_mem
    (hopen.mem_nhds (by rw [hσy]; exact ⟨hz'.1, hlt⟩))] with w hw hw1
  rw [D.tubeParam_of_le T hw1.1 (hw1.2.le.trans (T j).core_le_seam), hw, tubeCoreParam]

/-- **Core to core.** -/
theorem exists_transition_tubeCoreParam_tubeCoreParam {i j : ι} {y y' : E3}
    (hy : y ∈ PinchedFilling.domCore (T i).core) (hy' : y' ∈ PinchedFilling.domCore (T j).core)
    (h : D.tubeCoreParam T i y = D.tubeCoreParam T j y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ z in 𝓝 y, D.tubeCoreParam T j (τ z) = D.tubeCoreParam T i z) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp) (warpedMetric Real.exp Real.exp) τ y := by
  have h' := GluedSpace.inr_injective D.seamCore_injective seamTorus_injective h
  rw [Prod.mk.injEq] at h'
  obtain ⟨rfl, h'⟩ := h'
  obtain ⟨τ, hτ, hτy, hτp, -, hτm⟩ := PinchedFilling.exists_transition_core_core (T i).seam_pos
    (D.chart i).scale_pos (T i).stretch_mul_width_ne_zero
    (lt_of_lt_of_le hy (T i).core_le_seam) (lt_of_lt_of_le hy' (T i).core_le_seam) h'
  exact ⟨τ, hτ.contDiffAt, hτy, Filter.Eventually.of_forall fun z => by
    rw [tubeCoreParam, tubeCoreParam, hτp z], hτm y⟩

/-- The thick part does not meet the neighbourhoods of the core circles. -/
theorem paramThick_ne_tubeCoreParam {i : ι} {y y' : E3} (hy : y ∈ D.domThick) :
    D.paramThick y ≠ D.tubeCoreParam T i y' :=
  D.paramThick_ne_inr hy i _

variable [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι]

/-- The atlas of the model of a manifold filled by tubes. -/
def tubeAtlas : ParamAtlas 3 D.Model where
  ι := Unit ⊕ (ι ⊕ ι)
  dom := Sum.elim (fun _ => D.domThick)
    (Sum.elim (D.tubeDom T) fun i => PinchedFilling.domCore (T i).core)
  param := Sum.elim (fun _ => D.paramThick) (Sum.elim (D.tubeParam T) (D.tubeCoreParam T))
  metric := Sum.elim (fun _ => warpedMetric Real.exp Real.exp)
    (Sum.elim (fun i => (T i).metric) fun _ => warpedMetric Real.exp Real.exp)
  isOpen_dom := by
    rintro (u | i | i)
    · exact D.isOpen_domThick
    · exact D.isOpen_tubeDom T i
    · exact PinchedFilling.isOpen_domCore _
  isLocalHomeomorphOn := by
    rintro (u | i | i)
    · exact D.isLocalHomeomorphOn_paramThick
    · exact D.isLocalHomeomorphOn_tubeParam T i
    · exact D.isLocalHomeomorphOn_tubeCoreParam T i
  cover x := by
    rcases D.exists_eq_paramThick_or_tubeParam_or_tubeCoreParam T x with
      ⟨y, hy, h⟩ | ⟨i, z, h0, h1, h⟩ | ⟨i, y, hy, h⟩
    · exact ⟨.inl (), y, hy, h⟩
    · exact ⟨.inr (.inl i), z, ⟨h0, by linarith [Real.log_pos one_lt_two]⟩, h⟩
    · refine ⟨.inr (.inr i), y, ?_, h⟩
      show ‖_‖ < (T i).core
      rw [hy, norm_zero]
      exact (T i).core_pos
  contDiffOn_metric := by
    rintro (u | i | i)
    · exact contDiff_warpedMetric_exp.contDiffOn
    · exact (T i).contDiff_metric.contDiffOn
    · exact contDiff_warpedMetric_exp.contDiffOn
  symm := by
    rintro (u | i | i) y - v w
    · exact warpedMetric_comm Real.exp Real.exp y v w
    · exact warpedMetric_comm (fun r => (D.chart i).scale * (T i).F r)
        (fun r => (D.chart i).scale * (T i).H r) y v w
    · exact warpedMetric_comm Real.exp Real.exp y v w
  pos := by
    rintro (u | i | i) y hy v hv
    · exact warpedMetric_self_pos (f := Real.exp) (h := Real.exp) (y := y) (Real.exp_ne_zero _)
        (Real.exp_ne_zero _) hv
    · exact warpedMetric_self_pos (f := fun r => (D.chart i).scale * (T i).F r)
        (h := fun r => (D.chart i).scale * (T i).H r) (y := y)
        (mul_pos (D.chart i).scale_pos ((T i).F_pos _ hy.1)).ne'
        (mul_pos (D.chart i).scale_pos ((T i).H_pos _)).ne' hv
    · exact warpedMetric_self_pos (f := Real.exp) (h := Real.exp) (y := y) (Real.exp_ne_zero _)
        (Real.exp_ne_zero _) hv
  transition := by
    rintro (u | i | i) (v | j | j) y hy y' hy' h
    · exact D.exists_transition_paramThick_paramThick hy hy' h
    · exact D.exists_transition_paramThick_tubeParam T hy hy' h
    · exact (D.paramThick_ne_tubeCoreParam T hy h).elim
    · exact D.exists_transition_tubeParam_paramThick T hy hy' h
    · exact D.exists_transition_tubeParam_tubeParam T hy hy' h
    · exact D.exists_transition_tubeParam_tubeCoreParam T hy hy' h
    · exact (D.paramThick_ne_tubeCoreParam T hy' h.symm).elim
    · exact D.exists_transition_tubeCoreParam_tubeParam T hy hy' h
    · exact D.exists_transition_tubeCoreParam_tubeCoreParam T hy hy' h

end Hyperbolic.CompleteStructure.FillingData
