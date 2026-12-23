/-
The operator `∂̄` on forms with values in covariant tensors, read in charts.
-/
import Canon.Lemmas.RozanskyWitten.TensorFields
import Canon.Lemmas.RozanskyWitten.TensorSpaces
import Canon.Lemmas.Manifold.Dolbeault.Square

/-!
# `∂̄` of tensor valued forms in charts

The changes of coordinates transform the values by holomorphic families of linear maps, so `∂̄` of
the components is natural.

* `Manifold.tensorFormInChart_tensorDolbeault`: `∂̄` can be computed in every chart.
* `Manifold.isSmoothTensorForm_tensorDolbeault`: the value is a smooth form of the next degree.
* `Manifold.tensorDolbeault_tensorDolbeault`: `∂̄ ∘ ∂̄ = 0`.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q r : ℕ}

/-- A holomorphic family of linear maps of the values commutes with the `(0, q + 1)` part of the
derivative of a family of forms of type `(0, q)`. -/
theorem antilinearPart_extDeriv_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {S : E → V →L[ℂ] W} {P : E → E [⋀^Fin q]→L[ℝ] V} {z : E} (hS : DifferentiableAt ℂ S z)
    (hP : ∀ᶠ y in 𝓝 z, IsAntilinearForm (P y)) (hd : DifferentiableAt ℝ P z) :
    antilinearPart (_root_.extDeriv
        (fun y => ((S y).restrictScalars ℝ).compContinuousAlternatingMap (P y)) z) =
      ((S z).restrictScalars ℝ).compContinuousAlternatingMap
        (antilinearPart (_root_.extDeriv P z)) := by
  have hF : ∀ᶠ y in 𝓝 z, IsAntilinearForm
      (((S y).restrictScalars ℝ).compContinuousAlternatingMap (P y)) :=
    hP.mono fun y hy v j => by
      show S y (P y (Function.update v j (I • v j))) = -(I • S y (P y v))
      rw [hy v j, map_neg, map_smul]
  have hS' : DifferentiableAt ℝ (fun y => (S y).restrictScalars ℝ) z :=
    (ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ).differentiableAt.comp z
      (hS.restrictScalars ℝ)
  have hdF : DifferentiableAt ℝ
      (fun y => ((S y).restrictScalars ℝ).compContinuousAlternatingMap (P y)) z :=
    (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W (Fin q)).differentiableAt.comp z
      hS').clm_apply hd)
  rw [antilinearPart_extDeriv hF hdF, antilinearPart_extDeriv hP hd]
  refine ContinuousAlternatingMap.ext fun v => ?_
  show _ = S z (ContinuousAlternatingMap.alternatizeUncurryFin (dbarAt P z) v)
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  set w := i.removeNth v
  let ev : (E [⋀^Fin q]→L[ℝ] V) →L[ℂ] V :=
    LinearMap.mkContinuous { toFun := fun L => L w, map_add' := fun _ _ => rfl,
                             map_smul' := fun _ _ => rfl } (∏ j, ‖w j‖)
      fun L => (L.le_opNorm w).trans_eq (mul_comm _ _)
  let evW : (E [⋀^Fin q]→L[ℝ] W) →L[ℂ] W :=
    LinearMap.mkContinuous { toFun := fun L => L w, map_add' := fun _ _ => rfl,
                             map_smul' := fun _ _ => rfl } (∏ j, ‖w j‖)
      fun L => (L.le_opNorm w).trans_eq (mul_comm _ _)
  have h1 : dbarAt (fun y => ((S y).restrictScalars ℝ).compContinuousAlternatingMap (P y)) z
      (v i) w = dbarAt (fun y => S y (ev (P y))) z (v i) := (dbarAt_clm evW hdF (v i)).symm
  have h2 : dbarAt (fun y => ev (P y)) z (v i) = dbarAt P z (v i) w := dbarAt_clm ev hd (v i)
  rw [h1, ← h2]
  have hev : DifferentiableAt ℝ (fun y => ev (P y)) z :=
    (ev.restrictScalars ℝ).differentiableAt.comp z hd
  exact dbarAt_param (Ψ := fun p : E × V => S p.1 p.2) (S z)
    ((hS.comp (z, ev (P z)) differentiableAt_fst).clm_apply differentiableAt_snd)
    (fun c => by simp) hev (v i)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  {Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r}

/-- The values of a tensor valued form in a chart. -/
theorem tensorFormInChart_apply (Φ : (x : X) → TangentSpace 𝓘(ℝ,
    E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r)
    {a : X} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (v : Fin q → E) (w : Fin r → E) :
    tensorFormInChart a Φ z v w =
      (show E [⋀^Fin q]→L[ℝ] CovariantTensor E r from Φ ((extChartAt 𝓘(ℂ, E) a).symm z))
        (fun l => chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z (v l))
        fun l => chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z (w l) := by
  show (show E [⋀^Fin q]→L[ℝ] CovariantTensor E r from Φ ((extChartAt 𝓘(ℂ, E) a).symm z))
      (fun l => tangentCoordChange 𝓘(ℝ, E) a ((extChartAt 𝓘(ℂ, E) a).symm z)
        ((extChartAt 𝓘(ℂ, E) a).symm z) (v l)) _ = _
  rw [tangentCoordChange_real (E := E) ((extChartAt 𝓘(ℂ, E) a).map_target hz)
    (mem_extChartAt_source _)]
  rfl

/-- The transformation law of tensor valued forms. -/
theorem tensorFormInChart_eq_chartChange
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r)
    {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) :
    tensorFormInChart a Φ z =
      ((tensorPullback r (chartChangeDeriv a b z)).restrictScalars ℝ).compContinuousAlternatingMap
        ((tensorFormInChart b Φ (chartChange a b z)).compContinuousLinearMap
          ((chartChangeDeriv a b z).restrictScalars ℝ)) := by
  refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
  show tensorFormInChart a Φ z v w = tensorFormInChart b Φ (chartChange a b z)
    (fun l => chartChangeDeriv a b z (v l)) fun l => chartChangeDeriv a b z (w l)
  rw [tensorFormInChart_apply Φ hz.1, tensorFormInChart_apply Φ (chartChange_mem_overlap hz).1,
    symm_chartChange hz]
  simp only [chartDeriv_comp hz (mem_chartOverlap_self hz.1)]

/-- The family of pullbacks along the derivative of a change of coordinates is holomorphic. -/
theorem differentiableAt_tensorPullback_chartChangeDeriv {a b : X} {z : E}
    (hz : z ∈ chartOverlap (E := E) a b) :
    DifferentiableAt ℂ (fun y => tensorPullback r (chartChangeDeriv a b y)) z :=
  ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ (fun _ : Fin r => E)
    (fun _ => E) ℂ).contDiff (n := 1)).differentiable one_ne_zero _ |>.comp z
      (differentiableAt_pi.2 fun _ => (contDiffAt_chartDeriv hz).differentiableAt (by simp))

/-- A tensor valued form of type `(0, q)` is of this type in every chart. -/
theorem isAntilinearForm_tensorFormInChart (hΦ : IsSmoothTensorForm Φ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) : IsAntilinearForm (tensorFormInChart a Φ z) :=
  fun v j => by
    refine ContinuousMultilinearMap.ext fun w => ?_
    show tensorFormInChart a Φ z _ w = -(I * tensorFormInChart a Φ z v w)
    rw [tensorFormInChart_apply Φ hz, tensorFormInChart_apply Φ hz]
    set J := chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z
    have e : (fun l => J (Function.update v j (I • v j) l)) =
        Function.update (fun l => J (v l)) j (I • J (v j)) := funext fun l => by
      rcases eq_or_ne l j with rfl | h <;> simp [*]
    rw [e, hΦ.1 _ (fun l => J (v l)) j]
    rfl

/-- `∂̄` of a tensor valued form can be computed in every chart. -/
theorem tensorFormInChart_tensorDolbeault (hΦ : IsSmoothTensorForm Φ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    tensorFormInChart a (tensorDolbeault Φ hΦ) z =
      antilinearPart (_root_.extDeriv (tensorFormInChart a Φ) z) := by
  set x := (extChartAt 𝓘(ℂ, E) a).symm z
  have hzx : z ∈ chartOverlap a x := mem_chartOverlap_self hz
  have hc : chartChange a x z = extChartAt 𝓘(ℂ, E) x x := rfl
  have hopen := (isOpen_chartOverlap (E := E) a x).mem_nhds hzx
  have hg := contDiffAt_chartChange hzx
  have hG : DifferentiableAt ℝ (tensorFormInChart x Φ) (chartChange a x z) := by
    rw [hc]
    exact ((hΦ.2 x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℂ, E)) x))).differentiableAt (by simp)
  set P := fun y => (tensorFormInChart x Φ (chartChange a x y)).compContinuousLinearMap
    (fderiv ℝ (chartChange a x) y) with hPdef
  have hJ : ∀ y ∈ chartOverlap (E := E) a x, fderiv ℝ (chartChange a x) y =
      (chartChangeDeriv a x y).restrictScalars ℝ := fun y hy =>
    ((hasFDerivAt_chartChange hy).restrictScalars ℝ).fderiv
  have hev : tensorFormInChart a Φ =ᶠ[𝓝 z] fun y =>
      ((tensorPullback r (chartChangeDeriv a x y)).restrictScalars ℝ).compContinuousAlternatingMap
        (P y) :=
    Filter.eventually_of_mem hopen fun y hy => by
      rw [tensorFormInChart_eq_chartChange Φ hy]
      simp only [hPdef, hJ y hy]
  have hP : ∀ᶠ y in 𝓝 z, IsAntilinearForm (P y) :=
    Filter.eventually_of_mem hopen fun y hy => by
      show IsAntilinearForm ((tensorFormInChart x Φ _).compContinuousLinearMap _)
      rw [hJ y hy]
      exact (isAntilinearForm_tensorFormInChart hΦ
        (chartChange_mem_overlap hy).1).compContinuousLinearMap _
  have hPd : DifferentiableAt ℝ P z := by
    have hf : DifferentiableAt ℝ (fderiv ℝ (chartChange a x)) z :=
      ((hg.restrict_scalars ℝ).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    exact (hG.comp z ((hg.differentiableAt (by simp)).restrictScalars
        ℝ)).continuousAlternatingMapCompContinuousLinearMap hf
  rw [hev.extDeriv_eq, antilinearPart_extDeriv_clm
    (differentiableAt_tensorPullback_chartChangeDeriv hzx) hP hPd, hPdef,
    extDeriv_pullback hG ((hg.restrict_scalars ℝ).of_le (le_top : (minSmoothness ℝ 2) ≤ ω))
      le_rfl, hJ z hzx, antilinearPart_compContinuousLinearMap]
  refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
  rw [tensorFormInChart_apply _ hz]
  rfl

/-- `∂̄` of a smooth tensor valued form is a smooth tensor valued form. -/
theorem isSmoothTensorForm_tensorDolbeault (hΦ : IsSmoothTensorForm Φ) :
    IsSmoothTensorForm (tensorDolbeault Φ hΦ) := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_antilinearPart (E := E) (k := q + 1)
    (V := CovariantTensor E r)
  refine ⟨fun x => isAntilinearForm_antilinearPart _, fun a => ?_⟩
  have hU := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a
  have h := (hΦ.2 a).fderiv_of_isOpen (m := ∞) hU (by simp)
  refine (L.contDiff.comp_contDiffOn
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E
      (CovariantTensor E r)).contDiff.comp_contDiffOn h)).congr fun z hz => ?_
  rw [tensorFormInChart_tensorDolbeault hΦ hz, Function.comp_apply, hL]
  rfl

/-- `∂̄ ∂̄ = 0` on tensor valued forms. -/
theorem tensorDolbeault_tensorDolbeault (hΦ : IsSmoothTensorForm Φ) :
    tensorDolbeault (tensorDolbeault Φ hΦ) (isSmoothTensorForm_tensorDolbeault hΦ) = 0 := by
  funext x
  have hz := mem_extChartAt_target (I := 𝓘(ℂ, E)) x
  have hnhds := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds hz
  show antilinearPart (_root_.extDeriv (tensorFormInChart x (tensorDolbeault Φ hΦ)) _) = 0
  rw [Filter.EventuallyEq.extDeriv_eq (Filter.eventually_of_mem hnhds fun y hy =>
    tensorFormInChart_tensorDolbeault hΦ hy)]
  exact antilinearPart_extDeriv_antilinearPart_extDeriv ((hΦ.2 x).contDiffAt hnhds)

end Manifold

end
