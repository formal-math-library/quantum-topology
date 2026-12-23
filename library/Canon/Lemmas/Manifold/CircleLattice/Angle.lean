/-
Maps to the circle given by local angles, and the local angles of maps to the circle.
-/
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Local angles

A map `F` to the unit circle is locally `exp (2 π i g)` for real functions `g`, whose
differentials make up its angular form, so this form is smooth and closed.  In the other
direction, real functions on an open cover which differ by integers on overlaps give such a map.
The angular forms are an additive group.

## Main results

* `CircleLattice.exists_angle`: local angles.
* `CircleLattice.smooth_closed_angularForm`: angular forms are smooth and closed.
* `CircleLattice.exists_circleMap`: maps to the circle from local angles.
* `CircleLattice.exists_circleMap_add`: adding an exact form to an angular form.
-/

open Set Filter Topology Complex
open scoped Manifold ContDiff

namespace CircleLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The function `t ↦ exp (2 π i t)`. -/
noncomputable def turn (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

/-- Turns add. -/
theorem turn_add (s t : ℝ) : turn (s + t) = turn s * turn t := by
  simp only [turn, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A turn has modulus one. -/
theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := by
  rw [turn, show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Two turns agree exactly when the numbers differ by an integer. -/
theorem turn_eq_turn_iff {s t : ℝ} : turn s = turn t ↔ ∃ n : ℤ, s - t = n := by
  rw [turn, turn, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := congrArg Complex.im h
    simp at h2
    nlinarith [Real.pi_pos, h2]
  · have : s = t + n := by linarith
    subst this
    push_cast
    ring

/-- Turns are smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp

/-- A number of modulus one is a turn. -/
theorem exists_eq_turn {z : ℂ} (hz : ‖z‖ = 1) : ∃ t, z = turn t := by
  refine ⟨z.arg / (2 * Real.pi), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  rw [turn]
  conv_lhs => rw [← h]
  congr 2
  push_cast
  field_simp

/-- A smooth map to the circle is a turn of a smooth function near every point, and its angular
form is the differential of that function. -/
theorem exists_angle {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (h1 : ∀ x, ‖F x‖ = 1) (x₀ : M) :
    ∃ (g : M → ℝ) (V : Set M), IsOpen V ∧ x₀ ∈ V ∧ (∀ y ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ g y) ∧
      (∀ y, F y = turn (g y)) ∧
      ∀ y ∈ V, ∀ v, Manifold.angularForm I F y ![v] = mvfderiv I g y v := by
  obtain ⟨t, ht⟩ := exists_eq_turn (h1 x₀)
  set G : M → ℂ := fun y => F y * turn (-t) with hGdef
  have hG : ContMDiff I 𝓘(ℝ, ℂ) ∞ G :=
    ((ContinuousLinearMap.mul ℝ ℂ).flip (turn (-t))).contDiff.comp_contMDiff hF
  have hG1 : ∀ y, ‖G y‖ = 1 := fun y => by simp [hGdef, h1, norm_turn]
  set g : M → ℝ := fun y => t + (2 * Real.pi)⁻¹ * (Complex.log (G y)).im with hgdef
  have hexp : ∀ y, F y = turn (g y) := by
    intro y
    have h2 : turn ((2 * Real.pi)⁻¹ * (Complex.log (G y)).im) = G y := by
      have h := Complex.norm_mul_exp_arg_mul_I (G y)
      rw [hG1, Complex.ofReal_one, one_mul] at h
      refine Eq.trans ?_ h
      rw [turn, Complex.log_im]
      congr 2
      push_cast
      field_simp
    rw [hgdef, turn_add, h2, hGdef, mul_left_comm, ← turn_add, add_neg_cancel,
      show turn 0 = 1 by simp [turn], mul_one]
  have hgV : ∀ y ∈ G ⁻¹' Complex.slitPlane, ContMDiffAt I 𝓘(ℝ) ∞ g y := fun y hy => by
    have h3 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun z => Complex.log (G z)) y :=
      ((Complex.contDiffAt_log hy).restrict_scalars ℝ).comp_contMDiffAt (f := G) (x := y) (hG y)
    exact (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)).comp_contMDiffAt h3
  refine ⟨g, G ⁻¹' Complex.slitPlane, Complex.isOpen_slitPlane.preimage hG.continuous, ?_, hgV,
    hexp, fun y hy v => ?_⟩
  · show F x₀ * turn (-t) ∈ Complex.slitPlane
    rw [ht, ← turn_add, add_neg_cancel, show turn 0 = 1 by simp [turn]]
    exact Complex.one_mem_slitPlane
  · rw [funext hexp]
    exact Manifold.angularForm_exp_apply I ((hgV y hy).mdifferentiableAt (by simp)) _

/-- The angular form of a constant map vanishes. -/
theorem angularForm_const (z : ℂ) : Manifold.angularForm I (fun _ : M => z) = 0 := by
  funext x
  ext v
  unfold Manifold.angularForm
  rw [mfderiv_const]
  show (2 * Real.pi)⁻¹ * (starRingEnd ℂ z * (0 : ℂ)).im = 0
  simp

/-- The angular form of the conjugate map to the circle is the opposite form. -/
theorem angularForm_conj {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (h1 : ∀ x, ‖F x‖ = 1) :
    Manifold.angularForm I (fun x => starRingEnd ℂ (F x)) = -Manifold.angularForm I F := by
  funext x
  have h := Manifold.angularForm_mul I (F₁ := fun x => starRingEnd ℂ (F x)) (F₂ := F) (x := x)
    ((Complex.conjCLE.contDiff.comp_contMDiff hF).mdifferentiableAt (n := ∞) (by simp))
    (hF.mdifferentiableAt (by simp)) (by simp [h1]) (h1 x)
  have h2 : (fun y => starRingEnd ℂ (F y) * F y) = fun _ => (1 : ℂ) := funext fun y => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  rw [h2, angularForm_const] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Adding an exact form to an angular form gives an angular form. -/
theorem exists_circleMap_add {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (h1 : ∀ x, ‖F x‖ = 1)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∃ G : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ G ∧ (∀ x, ‖G x‖ = 1) ∧
      ∀ x v, Manifold.angularForm I G x ![v] =
        Manifold.angularForm I F x ![v] + mvfderiv I f x v := by
  have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => turn (f x) := contDiff_turn.comp_contMDiff hf
  refine ⟨fun x => F x * turn (f x), (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff
    (hF.prodMk_space hs), fun x => by simp [h1, norm_turn], fun x v => ?_⟩
  rw [Manifold.angularForm_mul I (hF.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    (h1 x) (norm_turn _)]
  exact congrArg (Manifold.angularForm I F x ![v] + ·)
    (Manifold.angularForm_exp_apply I (hf.mdifferentiableAt (by simp)) _)

/-- Real functions on an open cover which differ by integers on overlaps give a map to the
circle with their differentials as angular form. -/
theorem exists_circleMap {ι : Type*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) (g : ι → M → ℝ)
    (hg : ∀ i, ∀ x ∈ U i, ContMDiffAt I 𝓘(ℝ) ∞ (g i) x)
    (hd : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ n : ℤ, g i x - g j x = n) :
    ∃ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ (∀ x, ‖F x‖ = 1) ∧
      ∀ i, ∀ x ∈ U i, ∀ v, Manifold.angularForm I F x ![v] = mvfderiv I (g i) x v := by
  choose idx hidx using hcov
  let F : M → ℂ := fun x => turn (g (idx x) x)
  have hev : ∀ i, ∀ x ∈ U i, F =ᶠ[𝓝 x] fun y => turn (g i y) := fun i x hx =>
    eventually_of_mem ((hU i).mem_nhds hx) fun y hy =>
      turn_eq_turn_iff.2 (hd (idx y) i y ⟨hidx y, hy⟩)
  refine ⟨F, fun x => ?_, fun x => norm_turn _, fun i x hx v => ?_⟩
  · exact (contDiff_turn.comp_contMDiffAt (hg _ x (hidx x))).congr_of_eventuallyEq
      (hev _ x (hidx x))
  · have h : Manifold.angularForm I F x =
        Manifold.angularForm I (fun y => turn (g i y)) x := by
      unfold Manifold.angularForm
      rw [(hev i x hx).eq_of_nhds, (hev i x hx).mfderiv_eq]
    rw [h]
    exact Manifold.angularForm_exp_apply I ((hg i x hx).mdifferentiableAt (by simp)) _

variable [IsManifold I ∞ M]

/-- A function smooth at a point gives a form of degree zero smooth there. -/
theorem contDiffWithinAt_formInChart_const {g : M → ℝ} {x : M} (hg : ContMDiffAt I 𝓘(ℝ) ∞ g x) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x fun y =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (g y))
      (range I) (extChartAt I x x) := by
  rw [Manifold.formInChart_constOfIsEmpty]
  have h := (contMDiffAt_iff.1 hg).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
  exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).contDiff
    (n := ∞)).comp_contDiffWithinAt h

/-- A one-form which is locally the differential of a smooth function is smooth and closed. -/
theorem smooth_closed_of_locally {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : ∀ x, ∃ (g : M → ℝ) (V : Set M), IsOpen V ∧ x ∈ V ∧
      (∀ y ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ g y) ∧ ∀ y ∈ V, ∀ v, η y ![v] = mvfderiv I g y v) :
    Manifold.IsSmoothForm I η ∧ Manifold.extDeriv I η = 0 := by
  have key : ∀ x, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x η) (range I) (extChartAt I x x) ∧
      Manifold.extDeriv I η x = 0 := by
    intro x
    obtain ⟨g, V, hV, hxV, hg, hη⟩ := h x
    set σ : (y : M) → TangentSpace I y [⋀^Fin 0]→L[ℝ] ℝ :=
      fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (g y)
    have hσ : ∀ y ∈ V, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I y σ) (range I)
        (extChartAt I y y) := fun y hy => contDiffWithinAt_formInChart_const (hg y hy)
    have heq : ∀ y ∈ V, η y = Manifold.extDeriv I σ y := fun y hy =>
      ContinuousAlternatingMap.ext_fin_one fun v => by
        rw [hη y hy v]
        exact (Manifold.extDeriv_constOfIsEmpty_apply g y ((hg y hy).mdifferentiableAt (by simp))
          v).symm
    constructor
    · have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq (η := η)
        (η' := Manifold.extDeriv I σ) x (mem_extChartAt_target (I := I) x)
        (eventually_of_mem (by rw [extChartAt_to_inv]; exact hV.mem_nhds hxV) heq)
      exact (Manifold.contDiffWithinAt_formInChart_extDeriv hV hσ hxV).congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin (mem_range_self _))
    · rw [Manifold.extDeriv_congr_of_eqOn hV heq hxV,
        Manifold.extDeriv_extDeriv_apply hV hσ hxV]
  exact ⟨Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => (key x).1,
    funext fun x => (key x).2⟩

/-- The angular form of a smooth map to the circle is smooth and closed. -/
theorem smooth_closed_angularForm {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F)
    (h1 : ∀ x, ‖F x‖ = 1) :
    Manifold.IsSmoothForm I (Manifold.angularForm I F) ∧
      Manifold.extDeriv I (Manifold.angularForm I F) = 0 :=
  smooth_closed_of_locally fun x =>
    let ⟨g, V, hV, hxV, hg, _, hd⟩ := exists_angle hF h1 x
    ⟨g, V, hV, hxV, hg, hd⟩

end CircleLattice
