/-
Covariant tensor fields and tensor valued one-forms read in holomorphic charts.
-/
import Canon.Lemmas.RozanskyWitten.Charts
import Canon.Lemmas.RozanskyWitten.AlternatingForms

/-!
# Tensor fields in charts

* `Manifold.tensorPullback r A`: the pullback of covariant tensors along a linear map.
* `Manifold.tensorFieldInChart a ψ`, `Manifold.slotFormInChart a φ`: a tensor field and a tensor
  valued one-form read in the chart at `a`.
* A family of readings that obeys the transformation law is the family of readings of its values
  at the centres of the charts.
-/

open scoped Manifold ContDiff Topology
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {r : ℕ}

/-- The pullback of covariant tensors of rank `r` along a linear map. -/
def tensorPullback (r : ℕ) (A : E →L[ℂ] E) : CovariantTensor E r →L[ℂ] CovariantTensor E r :=
  ContinuousMultilinearMap.compContinuousLinearMapL fun _ : Fin r => A

@[simp]
theorem tensorPullback_apply (A : E →L[ℂ] E) (t : CovariantTensor E r) (v : Fin r → E) :
    tensorPullback r A t v = t fun i => A (v i) := rfl

variable [IsManifold 𝓘(ℂ, E) ω X]

/-- A tensor field, given in the chart at each point, read in the chart at `a`. -/
def tensorFieldInChart (a : X) (ψ : X → CovariantTensor E r) (z : E) : CovariantTensor E r :=
  tensorPullback r (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z)
    (ψ ((extChartAt 𝓘(ℂ, E) a).symm z))

/-- A tensor valued one-form, given in the chart at each point, read in the chart at `a`. -/
def slotFormInChart (a : X) (φ : X → E →L[ℝ] CovariantTensor E r) (z : E) :
    E →L[ℝ] CovariantTensor E r :=
  ((tensorPullback r (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z)).restrictScalars ℝ).comp
    ((φ ((extChartAt 𝓘(ℂ, E) a).symm z)).comp
      ((chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z : E →L[ℂ] E).restrictScalars ℝ))

theorem tensorFieldInChart_apply (a : X) (ψ : X → CovariantTensor E r) (z : E) (v : Fin r → E) :
    tensorFieldInChart a ψ z v =
      ψ ((extChartAt 𝓘(ℂ, E) a).symm z)
        fun i => chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z (v i) := rfl

theorem slotFormInChart_apply (a : X) (φ : X → E →L[ℝ] CovariantTensor E r) (z u : E)
    (v : Fin r → E) :
    slotFormInChart a φ z u v =
      φ ((extChartAt 𝓘(ℂ, E) a).symm z) (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z u)
        fun i => chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z (v i) := rfl

theorem chartDeriv_center (x : X) (v : E) :
    chartChangeDeriv x x (extChartAt 𝓘(ℂ, E) x x) v = v :=
  chartDeriv_self (mem_extChartAt_target x) v

theorem slotFormInChart_center (φ : X → E →L[ℝ] CovariantTensor E r) (x : X) :
    slotFormInChart x φ (extChartAt 𝓘(ℂ, E) x x) = φ x := by
  ext u v
  rw [slotFormInChart_apply, extChartAt_to_inv x]
  simp only [chartDeriv_center]

/-- A family of functions on the charts that obeys the transformation law of tensor fields is the
family of readings of its values at the centres. -/
theorem tensorFieldInChart_of_family {F : X → E → CovariantTensor E r}
    (hF : ∀ a b : X, ∀ z ∈ chartOverlap (E := E) a b, ∀ v : Fin r → E,
      F a z v = F b (chartChange a b z) fun i => chartChangeDeriv a b z (v i))
    {a : X} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    tensorFieldInChart a (fun x => F x (extChartAt 𝓘(ℂ, E) x x)) z = F a z := by
  ext v
  rw [tensorFieldInChart_apply, hF a _ z (mem_chartOverlap_self hz)]
  rfl

/-- A family of functions on the charts that obeys the transformation law of tensor valued
one-forms is the family of readings of its values at the centres. -/
theorem slotFormInChart_of_family {F : X → E → E →L[ℝ] CovariantTensor E r}
    (hF : ∀ a b : X, ∀ z ∈ chartOverlap (E := E) a b, ∀ (u : E) (v : Fin r → E),
      F a z u v = F b (chartChange a b z) (chartChangeDeriv a b z u) fun i => chartChangeDeriv a b z (v i))
    {a : X} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    slotFormInChart a (fun x => F x (extChartAt 𝓘(ℂ, E) x x)) z = F a z := by
  ext u v
  rw [slotFormInChart_apply, hF a _ z (mem_chartOverlap_self hz)]
  rfl

/-- A tensor field as a form of degree `0`. -/
def zeroTensorForm (ψ : X → CovariantTensor E r) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] CovariantTensor E r := fun x =>
  show E [⋀^Fin 0]→L[ℝ] CovariantTensor E r from
    ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (ψ x)

/-- A family of linear maps as a form of degree `1`. -/
def oneTensorForm (φ : X → E →L[ℝ] CovariantTensor E r) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] CovariantTensor E r := fun x =>
  show E [⋀^Fin 1]→L[ℝ] CovariantTensor E r from
    ContinuousAlternatingMap.ofSubsingleton ℝ E (CovariantTensor E r) (0 : Fin 1) (φ x)

theorem tensorFormInChart_zeroTensorForm (ψ : X → CovariantTensor E r) (a : X) (z : E) :
    tensorFormInChart a (zeroTensorForm ψ) z =
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (tensorFieldInChart a ψ z) := by
  ext v w
  rfl

theorem tensorFormInChart_oneTensorForm (φ : X → E →L[ℝ] CovariantTensor E r) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    tensorFormInChart a (oneTensorForm φ) z =
      ContinuousAlternatingMap.ofSubsingleton ℝ E (CovariantTensor E r) (0 : Fin 1)
        (slotFormInChart a φ z) := by
  have h := tangentCoordChange_real (E := E) ((extChartAt 𝓘(ℂ, E) a).map_target hz)
    (mem_extChartAt_source ((extChartAt 𝓘(ℂ, E) a).symm z))
  ext v w
  show φ ((extChartAt 𝓘(ℂ, E) a).symm z)
      (tangentCoordChange 𝓘(ℝ, E) a ((extChartAt 𝓘(ℂ, E) a).symm z)
        ((extChartAt 𝓘(ℂ, E) a).symm z) (v 0)) _ = _
  rw [h]
  rfl

theorem isSmoothTensorForm_zeroTensorForm {ψ : X → CovariantTensor E r}
    (h : ∀ a : X, ContDiffOn ℝ ∞ (tensorFieldInChart a ψ) (extChartAt 𝓘(ℂ, E) a).target) :
    IsSmoothTensorForm (zeroTensorForm ψ) :=
  ⟨fun _ _ j => j.elim0, fun a =>
    (((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E (CovariantTensor E r) (Fin
        0)).toLinearIsometry.toContinuousLinearMap).contDiff.comp_contDiffOn (h a)).congr
      fun _ _ => tensorFormInChart_zeroTensorForm ψ _ _⟩

theorem isSmoothTensorForm_oneTensorForm {φ : X → E →L[ℝ] CovariantTensor E r}
    (hI : ∀ x u, φ x (Complex.I • u) = -(Complex.I • φ x u))
    (h : ∀ a : X, ContDiffOn ℝ ∞ (slotFormInChart a φ) (extChartAt 𝓘(ℂ, E) a).target) :
    IsSmoothTensorForm (oneTensorForm φ) :=
  ⟨fun x v j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    show φ x (Function.update v 0 (Complex.I • v 0) 0) = -(Complex.I • φ x (v 0))
    rw [Function.update_self, hI],
  fun a =>
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := CovariantTensor E r)
        (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap).contDiff.comp_contDiffOn (h a)).congr
      fun _ hz => tensorFormInChart_oneTensorForm φ hz⟩

/-- `∂̄` of a tensor field at a point. -/
theorem tensorDolbeault_zeroTensorForm (ψ : X → CovariantTensor E r)
    (hψ : IsSmoothTensorForm (zeroTensorForm ψ)) :
    tensorDolbeault (zeroTensorForm ψ) hψ =
      oneTensorForm fun x => dbarAt (tensorFieldInChart x ψ) (extChartAt 𝓘(ℂ, E) x x) := by
  funext x
  have e : tensorFormInChart x (zeroTensorForm ψ) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)] fun z =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (tensorFieldInChart x ψ z) :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
      fun z _ => tensorFormInChart_zeroTensorForm ψ _ z
  show antilinearPart _ = _
  rw [e.extDeriv_eq, extDeriv_constOfIsEmpty, antilinearPart_ofSubsingleton]
  rfl

/-- A tensor valued one-form whose readings have symmetric conjugate derivative is killed by
`∂̄`. -/
theorem tensorDolbeault_oneTensorForm_eq_zero {φ : X → E →L[ℝ] CovariantTensor E r}
    (hlin : ∀ (a : X), ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target, ∀ u,
      slotFormInChart a φ z (Complex.I • u) = -(Complex.I • slotFormInChart a φ z u))
    (h : ∀ a : X, ContDiffOn ℝ ∞ (slotFormInChart a φ) (extChartAt 𝓘(ℂ, E) a).target)
    (hsymm : ∀ (x : X) (u w : E),
      dbarAt (slotFormInChart x φ) (extChartAt 𝓘(ℂ, E) x x) u w =
        dbarAt (slotFormInChart x φ) (extChartAt 𝓘(ℂ, E) x x) w u)
    (hφ : IsSmoothTensorForm (oneTensorForm φ)) :
    tensorDolbeault (oneTensorForm φ) hφ = 0 := by
  funext x
  have hnhds := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds (mem_extChartAt_target x)
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := CovariantTensor E r) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap
  have e : tensorFormInChart x (oneTensorForm φ) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)] fun z =>
      L (slotFormInChart x φ z) :=
    Filter.eventually_of_mem hnhds fun z hz => tensorFormInChart_oneTensorForm φ hz
  have hd : DifferentiableAt ℝ (slotFormInChart x φ) (extChartAt 𝓘(ℂ, E) x x) :=
    ((h x).contDiffAt hnhds).differentiableAt (by simp)
  show antilinearPart _ = 0
  rw [e.extDeriv_eq, antilinearPart_extDeriv]
  · refine ContinuousAlternatingMap.ext fun v => ?_
    have hL : ∀ w, fderiv ℝ (fun z => L (slotFormInChart x φ z)) (extChartAt 𝓘(ℂ, E) x x) w =
        L (fderiv ℝ (slotFormInChart x φ) (extChartAt 𝓘(ℂ, E) x x) w) := fun w =>
      DFunLike.congr_fun (L.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv w
    have hs := hsymm x (v 0) (v 1)
    simp only [dbarAt_apply, smul_apply, add_apply] at hs
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
    simp only [dbarAt_apply, hL, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_smul]
    have h0 : Fin.removeNth (0 : Fin 2) v 0 = v 1 := rfl
    have h1 : Fin.removeNth (1 : Fin 2) v 0 = v 0 := rfl
    simp only [L, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,
      ContinuousAlternatingMap.ofSubsingletonLIE_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, h0, h1]
    rw [hs]
    simp
  · exact Filter.eventually_of_mem hnhds fun z hz v j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simpa [L] using hlin x z hz (v 0)
  · exact L.differentiableAt.comp _ hd

end Manifold

end
