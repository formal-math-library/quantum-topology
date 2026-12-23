/-
Scalar forms as forms with values in the covariant tensors of rank zero.
-/
import Canon.Manifold.AtiyahClass
import Canon.Lemmas.Manifold.Dolbeault.Square

/-!
# Tensor valued forms of rank zero

* `Manifold.rankZeroForm η`: a scalar form as a form with values in the tensors of rank zero.
* `Manifold.scalarForm Φ`: the inverse.
* `Manifold.exists_tensorDolbeault_rankZeroForm`: the two operators `∂̄` agree.
-/

open scoped Manifold ContDiff
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- A scalar form as a form with values in the tensors of rank zero. -/
def rankZeroForm {q : ℕ} (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E 0 := fun x =>
  show E [⋀^Fin q]→L[ℝ] CovariantTensor E 0 from
    ((continuousMultilinearCurryFin0 ℂ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.restrictScalars ℝ).compContinuousAlternatingMap (show E [⋀^Fin q]→L[ℝ] ℂ from η x)

/-- In rank zero the forms and their `∂̄` are the scalar ones. -/
theorem exists_tensorDolbeault_rankZeroForm {q : ℕ}
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : η ∈ antilinearForms E X q) :
    ∃ hΦ : IsSmoothTensorForm (rankZeroForm η),
      tensorDolbeault (rankZeroForm η) hΦ = rankZeroForm (dolbeault η) := by
  set L : ℂ →L[ℂ] CovariantTensor E 0 :=
    (continuousMultilinearCurryFin0 ℂ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have e : ∀ a : X, tensorFormInChart a (rankZeroForm η) = fun z =>
      (L.restrictScalars ℝ).compContinuousAlternatingMap (formInChartB 𝓘(ℝ, E) a η z) :=
    fun a => funext fun z => ContinuousAlternatingMap.ext fun v =>
      ContinuousMultilinearMap.ext fun w => rfl
  have hΦ : IsSmoothTensorForm (rankZeroForm η) := ⟨fun x v j => by
      show L (η x (Function.update v j (I • v j))) = -(I • L (η x v))
      exact ((congrArg L (h.2 x v j)).trans (map_neg L _)).trans (congrArg _ (map_smul L I _)),
    fun a => by
      rw [e]
      exact (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ (CovariantTensor E 0)
        (Fin q)) (L.restrictScalars ℝ)).contDiff.comp_contDiffOn (h.1 a))⟩
  refine ⟨hΦ, funext fun x => ?_⟩
  refine ContinuousAlternatingMap.ext (M := E) fun v => ?_
  show antilinearPart (E := E) (_root_.extDeriv (tensorFormInChart x (rankZeroForm η))
    (extChartAt 𝓘(ℂ, E) x x)) v = L ((show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from dolbeault η x) v)
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds
    (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)
  have hd : DifferentiableAt ℝ (formInChartB 𝓘(ℝ, E) x η) (extChartAt 𝓘(ℝ, E) x x) :=
    ((h.1 x).contDiffAt hn).differentiableAt (by simp)
  rw [e, dolbeault_eq_antilinearPart h.1 h.2 x]
  show antilinearPart (_root_.extDeriv _ (extChartAt 𝓘(ℝ, E) x x)) v =
    L (antilinearPart (extDerivWithin (formInChartB 𝓘(ℝ, E) x η) (Set.range 𝓘(ℝ, E))
      (extChartAt 𝓘(ℝ, E) x x)) v)
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ, antilinearPart_apply,
    antilinearPart_apply, map_smul, map_sum]
  simp only [map_smul, _root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    map_sum, map_zsmul]
  rw [show (fun z => (L.restrictScalars ℝ).compContinuousAlternatingMap
      (formInChartB 𝓘(ℝ, E) x η z)) =
      ⇑((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ (CovariantTensor E 0)
        (Fin q)) (L.restrictScalars ℝ)) ∘ formInChartB 𝓘(ℝ, E) x η from rfl,
    (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ (CovariantTensor E 0)
      (Fin q)) (L.restrictScalars ℝ)).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv]
  rfl

/-- A form with values in the tensors of rank zero as a scalar form. -/
def scalarForm {q : ℕ} (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E 0) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ := fun x =>
  show E [⋀^Fin q]→L[ℝ] ℂ from
    ((continuousMultilinearCurryFin0 ℂ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap
      |>.restrictScalars ℝ).compContinuousAlternatingMap
        (show E [⋀^Fin q]→L[ℝ] CovariantTensor E 0 from Φ x)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem scalarForm_rankZeroForm {q : ℕ}
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    scalarForm (rankZeroForm η) = η :=
  funext fun _ => ContinuousAlternatingMap.ext (M := E) fun _ =>
    (continuousMultilinearCurryFin0 ℂ E ℂ).apply_symm_apply _

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem rankZeroForm_scalarForm {q : ℕ}
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E 0) :
    rankZeroForm (scalarForm Φ) = Φ :=
  funext fun _ => ContinuousAlternatingMap.ext (M := E) fun _ =>
    (continuousMultilinearCurryFin0 ℂ E ℂ).symm_apply_apply _

/-- A smooth tensor valued form of rank zero is a smooth scalar form of type `(0, q)`. -/
theorem scalarForm_mem {q : ℕ}
    {Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E 0}
    (h : IsSmoothTensorForm Φ) : scalarForm Φ ∈ antilinearForms E X q := by
  set C : CovariantTensor E 0 →L[ℂ] ℂ :=
    (continuousMultilinearCurryFin0 ℂ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun a => ?_, fun x v j => ?_⟩
  · refine ((((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E (CovariantTensor E 0) ℂ
      (Fin q)) (C.restrictScalars ℝ)).contDiff.comp_contDiffOn (h.2 a))).congr fun z _ => ?_
    refine ContinuousAlternatingMap.ext fun v => ?_
    show (show E [⋀^Fin q]→L[ℝ] CovariantTensor E 0 from formInChartB 𝓘(ℝ, E) a Φ z) v 0 =
      (show E [⋀^Fin q]→L[ℝ] CovariantTensor E 0 from formInChartB 𝓘(ℝ, E) a Φ z) v fun i =>
        tangentCoordChange 𝓘(ℂ, E) a ((extChartAt 𝓘(ℂ, E) a).symm z)
          ((extChartAt 𝓘(ℂ, E) a).symm z) ((0 : Fin 0 → E) i)
    exact congrArg _ (funext fun i => i.elim0)
  · show C (Φ x (Function.update v j (I • v j))) = -(I • C (Φ x v))
    exact ((congrArg C (h.1 x v j)).trans (map_neg C _)).trans (congrArg _ (map_smul C I _))

end Manifold

end
