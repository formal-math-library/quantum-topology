import Canon.Lemmas.StatementNotions.ChernForm.TwistedDifferential.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The form `dφ ∘ J`

Let `φ` be a function on a manifold and `J` a field of endomorphisms of the tangent spaces.  This
file computes the form `d (dφ ∘ J)` in charts by the second derivatives of `φ`.

## Main definitions

* `StatementNotions.twistedDifferential J φ`: the one-form `dφ ∘ J`.
* `StatementNotions.endomorphismInChart J x₀`: the field `J` in the chart at `x₀`.

## Main results

* `StatementNotions.extDeriv_twistedDifferential_apply`: the form `d (dφ ∘ J)` in a chart.
-/

open Set Filter
open scoped Manifold ContDiff Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace StatementNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)

/-- A function differentiable at a point is differentiable there when read in a chart. -/
theorem differentiableAt_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : M → F}
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) :
    DifferentiableAt ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z := by
  rw [← mdifferentiableAt_iff_differentiableAt]
  refine MDifferentiableAt.comp z hφ ?_
  have h := mdifferentiableWithinAt_extChartAt_symm hz
  rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h

/-- The differential of a function in terms of the function read in a chart. -/
theorem mvfderiv_eq_fderiv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : M → F}
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) :
    mvfderiv 𝓘(ℝ, E) φ ((extChartAt 𝓘(ℝ, E) x₀).symm z) =
      (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z).comp
        (tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm z) x₀
          ((extChartAt 𝓘(ℝ, E) x₀).symm z)) := by
  set y := (extChartAt 𝓘(ℝ, E) x₀).symm z with hy
  have hys : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have hzy : extChartAt 𝓘(ℝ, E) x₀ y = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  have h1 := (differentiableAt_comp_symm x₀ hz hφ).hasFDerivAt
  have h2 := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := y) (y := x₀) (z := y)
    ⟨mem_extChartAt_source y, hys⟩
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2
  have hp : (extChartAt 𝓘(ℝ, E) x₀ ∘ (extChartAt 𝓘(ℝ, E) y).symm) (extChartAt 𝓘(ℝ, E) y y) = z := by
    rw [Function.comp_apply, extChartAt_to_inv, hzy]
  rw [← hp] at h1
  have h3 := h1.comp (extChartAt 𝓘(ℝ, E) y y) h2
  have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ y =
      fderivWithin ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) y).symm) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) y y) :=
    hφ.mfderiv
  refine h4.trans ?_
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  refine HasFDerivAt.fderiv ?_
  rw [hp] at h3
  refine h3.congr_of_eventuallyEq ?_
  have h5 : ContinuousAt (extChartAt 𝓘(ℝ, E) y).symm (extChartAt 𝓘(ℝ, E) y y) :=
    continuousAt_extChartAt_symm y
  have h6 : ∀ᶠ w in 𝓝 (extChartAt 𝓘(ℝ, E) y y),
      (extChartAt 𝓘(ℝ, E) y).symm w ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by
    refine h5.eventually_mem ?_
    rw [extChartAt_to_inv]
    exact extChartAt_source_mem_nhds' hys
  filter_upwards [h6] with w hw
  simp only [Function.comp_apply]
  rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hw]

/-- The one-form `dφ ∘ J`. -/
def twistedDifferential (φ : M → ℝ) (x : M) : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ (0 : Fin 1)
    ((mvfderiv 𝓘(ℝ, E) φ x).comp (J x))

/-- A field of endomorphisms of the tangent spaces read in the chart at `x₀`. -/
def endomorphismInChart (x₀ : M) (z : E) : E →L[ℝ] E :=
  (tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm z) x₀
      ((extChartAt 𝓘(ℝ, E) x₀).symm z)).comp
    (ContinuousLinearMap.comp (J ((extChartAt 𝓘(ℝ, E) x₀).symm z))
      (tangentCoordChange 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm z)
        ((extChartAt 𝓘(ℝ, E) x₀).symm z)))

/-- The form `dφ ∘ J` read in a chart. -/
theorem formInChart_twistedDifferential {φ : M → ℝ} (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) :
    Manifold.formInChartB 𝓘(ℝ, E) x₀ (twistedDifferential J φ) z =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        ((fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z).comp (endomorphismInChart J x₀ z)) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.formInChart_apply]
  exact congrArg (fun L : E →L[ℝ] ℝ => L (J ((extChartAt 𝓘(ℝ, E) x₀).symm z)
      (tangentCoordChange 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm z)
        ((extChartAt 𝓘(ℝ, E) x₀).symm z) (v 0)))) (mvfderiv_eq_fderiv_comp x₀ hz hφ)

/-- The exterior derivative of a one-form read in the chart at the point. -/
theorem extDeriv_apply_of_eventuallyEq {η : (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ}
    {x : M} {L : E → E →L[ℝ] ℝ} (hL : DifferentiableAt ℝ L (extChartAt 𝓘(ℝ, E) x x))
    (h : Manifold.formInChartB 𝓘(ℝ, E) x η =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (L z)) (u v : E) :
    Manifold.extDeriv 𝓘(ℝ, E) η x ![u, v] =
      fderiv ℝ L (extChartAt 𝓘(ℝ, E) x x) u v - fderiv ℝ L (extChartAt 𝓘(ℝ, E) x x) v u := by
  set z₀ := extChartAt 𝓘(ℝ, E) x x
  let ζ : E → E [⋀^Fin 1]→L[ℝ] ℝ := fun z =>
    ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (L z)
  have hζ : DifferentiableAt ℝ ζ z₀ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp z₀ hL
  have h1 : Manifold.extDeriv 𝓘(ℝ, E) η x = _root_.extDeriv ζ z₀ := by
    show extDerivWithin (Manifold.formInChartB 𝓘(ℝ, E) x η) (range 𝓘(ℝ, E)) z₀ = _
    rw [modelWithCornersSelf_coe, range_id, extDerivWithin_univ]
    exact h.extDeriv_eq
  have h2 := Manifold.extDeriv_oneForm_apply hζ u v
  rw [Manifold.extDeriv_self] at h2
  have h3 : ∀ w w' : E, fderiv ℝ (fun z => ζ z ![w]) z₀ w' = fderiv ℝ L z₀ w' w := fun w w' => by
    have : (fun z => ζ z ![w]) = fun z => L z w := rfl
    rw [this, fderiv_clm_apply hL (differentiableAt_const w)]
    simp
  rw [h3, h3] at h2
  exact (congrArg (fun α : E [⋀^Fin 2]→L[ℝ] ℝ => α ![u, v]) h1).trans h2

variable {J} in
/-- The field of endomorphisms read in the chart at a point is itself at this point. -/
theorem endomorphismInChart_self (x : M) :
    endomorphismInChart J x (extChartAt 𝓘(ℝ, E) x x) = J x := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  have e : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) = x := extChartAt_to_inv x
  have key : ∀ y : M, y = x → ∀ v : E, tangentCoordChange 𝓘(ℝ, E) y x y
      (J y (tangentCoordChange 𝓘(ℝ, E) x y y v)) = J x v := by
    rintro y rfl v
    rw [tangentCoordChange_self h]
    exact tangentCoordChange_self h
  exact key _ e v

section Differentiable

variable {J} {φ : M → ℝ} {x : M} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ x)

include hφ

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A twice differentiable function is so when read in the chart at the point. -/
theorem contDiffAt_comp_extChartAt_symm :
    ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
  have h := (contMDiffAt_iff.1 hφ).2
  rwa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A twice differentiable function has a differentiable differential in the chart. -/
theorem differentiableAt_fderiv_comp_symm :
    DifferentiableAt ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm)) (extChartAt 𝓘(ℝ, E) x x) :=
  ((contDiffAt_comp_extChartAt_symm hφ).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp)

/-- A twice differentiable function is differentiable near the point. -/
theorem eventually_mdifferentiableAt :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ y :=
  ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ).mono fun _ hy =>
    hy.mdifferentiableAt (by simp)

/-- The form `dφ ∘ J` read in the chart at the point. -/
theorem formInChart_twistedDifferential_eventuallyEq :
    Manifold.formInChartB 𝓘(ℝ, E) x (twistedDifferential J φ) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        ((fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm) z).comp (endomorphismInChart J x z)) := by
  have h1 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x).eventually
    (p := fun y => MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ y)
    (by rw [extChartAt_to_inv]; exact eventually_mdifferentiableAt hφ)
  filter_upwards [extChartAt_target_mem_nhds x, h1] with z hz hzφ
  exact formInChart_twistedDifferential J x hz hzφ

variable (hJ : DifferentiableAt ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℝ, E) x x))

include hJ

/-- The form `dφ ∘ J` is differentiable. -/
theorem differentiableAt_formInChart_twistedDifferential :
    DifferentiableAt ℝ (Manifold.formInChartB 𝓘(ℝ, E) x (twistedDifferential J φ))
      (extChartAt 𝓘(ℝ, E) x x) :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp _
      ((differentiableAt_fderiv_comp_symm hφ).clm_comp hJ)).congr_of_eventuallyEq
        (formInChart_twistedDifferential_eventuallyEq hφ)

/-- The exterior derivative of `dφ ∘ J` in terms of the second derivatives of `φ` in a chart. -/
theorem extDeriv_twistedDifferential_apply (u v : E) :
    Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J φ) x ![u, v] =
      fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm)) (extChartAt 𝓘(ℝ, E) x x) u (J x v) +
        fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x)
          (fderiv ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℝ, E) x x) u v) -
      (fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm)) (extChartAt 𝓘(ℝ, E) x x) v (J x u) +
        fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x)
          (fderiv ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℝ, E) x x) v u)) := by
  have hd := differentiableAt_fderiv_comp_symm hφ
  have key := extDeriv_apply_of_eventuallyEq (η := twistedDifferential J φ) (hd.clm_comp hJ)
    (formInChart_twistedDifferential_eventuallyEq hφ) u v
  rw [fderiv_clm_comp hd hJ] at key
  have e : endomorphismInChart J x (extChartAt 𝓘(ℝ, E) x x) = J x := endomorphismInChart_self x
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    e] at key
  refine key.trans ?_
  exact congrArg₂ (· - ·) (add_comm _ _) (add_comm _ _)

end Differentiable

/-- The form `d (dφ ∘ J)` at a point depends only on the function near the point. -/
theorem extDeriv_twistedDifferential_congr {φ ψ : M → ℝ} {x : M} (h : φ =ᶠ[𝓝 x] ψ) :
    Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J φ) x =
      Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J ψ) x := by
  refine Manifold.extDeriv_congr_of_eventuallyEq ?_
  filter_upwards [h.eventuallyEq_nhds] with y hy
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact congrArg (fun L : E →L[ℝ] ℝ => L (J y (v 0))) hy.mfderiv_eq

/-- The form `d (dφ ∘ J)` is additive in `φ`. -/
theorem extDeriv_twistedDifferential_add {φ ψ : M → ℝ} {x : M}
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ x) (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 ψ x)
    (hJ : DifferentiableAt ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℝ, E) x x)) :
    Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J (φ + ψ)) x =
      Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J φ) x +
        Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J ψ) x := by
  have h : ∀ᶠ y in 𝓝 x, twistedDifferential J (φ + ψ) y =
      (twistedDifferential J φ + twistedDifferential J ψ) y := by
    filter_upwards [eventually_mdifferentiableAt hφ, eventually_mdifferentiableAt hψ] with y h1 h2
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact congrArg (fun L => L (J y (v 0))) (mvfderiv_add h1 h2)
  have hw : ∀ {χ : M → ℝ}, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 χ x → DifferentiableWithinAt ℝ
      (Manifold.formInChartB 𝓘(ℝ, E) x (twistedDifferential J χ)) (range 𝓘(ℝ, E))
        (extChartAt 𝓘(ℝ, E) x x) := fun hχ =>
    (differentiableAt_formInChart_twistedDifferential hχ hJ).differentiableWithinAt
  rw [Manifold.extDeriv_congr_of_eventuallyEq h, Manifold.extDeriv_add_apply (hw hφ) (hw hψ)]

/-- The form `d (dφ ∘ J)` of a multiple of `φ`. -/
theorem extDeriv_twistedDifferential_const_mul (c : ℝ) {φ : M → ℝ} {x : M}
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ x) :
    Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J fun y => c * φ y) x =
      c • Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J φ) x := by
  have h : ∀ᶠ y in 𝓝 x, twistedDifferential J (fun y => c * φ y) y =
      (c • twistedDifferential J φ) y := by
    filter_upwards [eventually_mdifferentiableAt hφ] with y hy
    have h1 : HasFDerivAt (fun w : ℝ => c * w) (c • ContinuousLinearMap.id ℝ ℝ) (φ y) :=
      (hasFDerivAt_id (φ y)).const_mul c
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact congrArg (fun L : E →L[ℝ] ℝ => L (J y (v 0)))
      (h1.hasMFDerivAt.comp y hy.hasMFDerivAt).mfderiv
  rw [Manifold.extDeriv_congr_of_eventuallyEq h, Manifold.extDeriv_smul]
  rfl

/-- If `dφ ∘ J` is zero, then so is `d (dφ ∘ J)`. -/
theorem extDeriv_twistedDifferential_of_forall {φ : M → ℝ}
    (h : ∀ y v, mvfderiv 𝓘(ℝ, E) φ y (J y v) = 0) (x : M) :
    Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J φ) x = 0 := by
  have h0 : twistedDifferential J φ = (0 : ℝ) • twistedDifferential J φ := funext fun y =>
    ContinuousAlternatingMap.ext fun v => (h y (v 0)).trans (zero_mul _).symm
  rw [h0, Manifold.extDeriv_smul, zero_smul]
  rfl

end StatementNotions
