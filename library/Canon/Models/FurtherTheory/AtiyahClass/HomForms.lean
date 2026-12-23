/-
Forms of type (0, q) with values in tensors that have one contravariant slot.
-/
import Canon.Manifold.AtiyahClass
import Canon.Lemmas.Manifold.Dolbeault.TensorNaturality

/-!
# Forms with values in `Hom (T^{⊗r}, T)`

On a complex manifold a tensor with `r` covariant slots and one contravariant slot is read in a
chart as a multilinear map from `r` vectors to a vector.  For `r = 0` these are the tangent vectors
and the forms are the Dolbeault complex of the tangent bundle.

* `FurtherTheory.AtiyahClass.IsSmoothHomForm` and `homDolbeault`: the forms and their `∂̄`.
* `∂̄` can be computed in every chart, preserves the forms and squares to zero.
* Contracting the vector slot with a covector field gives the covariant tensor valued forms, and
  commutes with `∂̄` when the covector field is holomorphic.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.AtiyahClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q r : ℕ}

/-- Tensors with `r` covariant slots and one contravariant slot, read in a chart. -/
abbrev HomTensor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℕ) : Type _ :=
  ContinuousMultilinearMap ℂ (fun _ : Fin r => E) E

/-- The arguments are carried by `J` and the value by `K`. -/
def homPullback (r : ℕ) (J K : E →L[ℂ] E) : HomTensor E r →L[ℂ] HomTensor E r :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin r => E) E E K).comp
    (ContinuousMultilinearMap.compContinuousLinearMapL fun _ : Fin r => J)

/-- The values of a carried tensor. -/
theorem homPullback_apply (J K : E →L[ℂ] E) (t : HomTensor E r) (v : Fin r → E) :
    homPullback r J K t v = K (t fun i => J (v i)) := rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- A form with values in `Hom (T^{⊗r}, T)` read in the chart at `a`: the arguments of the form
and of the tensor go by the derivative of the change of coordinates, the value by its inverse. -/
def homFormInChart (a : X) (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] HomTensor E r) :
    E → E [⋀^Fin q]→L[ℝ] HomTensor E r := fun z =>
  let x := (extChartAt 𝓘(ℂ, E) a).symm z
  ((homPullback r (tangentCoordChange 𝓘(ℂ, E) a x x) (tangentCoordChange 𝓘(ℂ, E) x a x)).restrictScalars
      ℝ).compContinuousAlternatingMap (formInChartB 𝓘(ℝ, E) a Φ z)

/-- A smooth form of type `(0, q)` with values in `Hom (T^{⊗r}, T)`; for `r = 0` an element of
degree `q` of the Dolbeault complex of the holomorphic tangent bundle. -/
def IsSmoothHomForm (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] HomTensor E r) : Prop :=
  (∀ x, IsAntilinearForm (show E [⋀^Fin q]→L[ℝ] HomTensor E r from Φ x)) ∧
    ∀ a : X, ContDiffOn ℝ ∞ (homFormInChart a Φ) (extChartAt 𝓘(ℝ, E) a).target

/-- The operator `∂̄` on these forms: at `x` the `(0, q + 1)` part of the exterior derivative of
the components in the chart at `x`. -/
def homDolbeault (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] HomTensor E r) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (q + 1)]→L[ℝ] HomTensor E r := fun x =>
  show E [⋀^Fin (q + 1)]→L[ℝ] HomTensor E r from
    antilinearPart (_root_.extDeriv (homFormInChart x Φ) (extChartAt 𝓘(ℂ, E) x x))

variable {Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] HomTensor E r}

/-- The derivative back from the chart at a point is the change of coordinates there. -/
theorem chartChangeDeriv_back {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) :
    chartChangeDeriv b a (chartChange a b z) =
      tangentCoordChange 𝓘(ℂ, E) b a ((extChartAt 𝓘(ℂ, E) a).symm z) := by
  rw [chartChangeDeriv, symm_chartChange hz]

/-- The values of a form in a chart. -/
theorem homFormInChart_apply (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] HomTensor E r)
    {a : X} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (v : Fin q → E) (w : Fin r → E) :
    homFormInChart a Φ z v w =
      tangentCoordChange 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) a).symm z) a ((extChartAt 𝓘(ℂ, E) a).symm z)
        ((show E [⋀^Fin q]→L[ℝ] HomTensor E r from Φ ((extChartAt 𝓘(ℂ, E) a).symm z))
          (fun l => chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z (v l))
          fun l => chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z (w l)) := by
  show tangentCoordChange 𝓘(ℂ, E) _ a _
      ((show E [⋀^Fin q]→L[ℝ] HomTensor E r from Φ ((extChartAt 𝓘(ℂ, E) a).symm z))
      (fun l => tangentCoordChange 𝓘(ℝ, E) a ((extChartAt 𝓘(ℂ, E) a).symm z)
        ((extChartAt 𝓘(ℂ, E) a).symm z) (v l)) _) = _
  rw [tangentCoordChange_real (E := E) ((extChartAt 𝓘(ℂ, E) a).map_target hz)
    (mem_extChartAt_source _)]
  rfl

/-- In the chart at a point a form is as given there. -/
theorem homFormInChart_center (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] HomTensor E r)
    (x : X) : homFormInChart x Φ (extChartAt 𝓘(ℂ, E) x x) = Φ x := by
  refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
  rw [homFormInChart_apply Φ (mem_extChartAt_target x), extChartAt_to_inv x]
  simp only [chartDeriv_center, tangentCoordChange_self (mem_extChartAt_source x)]

/-- The transformation law. -/
theorem homFormInChart_eq_chartChange
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] HomTensor E r)
    {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) :
    homFormInChart a Φ z =
      ((homPullback r (chartChangeDeriv a b z) (chartChangeDeriv b a (chartChange a b z))).restrictScalars
        ℝ).compContinuousAlternatingMap ((homFormInChart b Φ (chartChange a b z)).compContinuousLinearMap
          ((chartChangeDeriv a b z).restrictScalars ℝ)) := by
  refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
  show homFormInChart a Φ z v w = chartChangeDeriv b a (chartChange a b z)
    (homFormInChart b Φ (chartChange a b z)
      (fun l => chartChangeDeriv a b z (v l)) fun l => chartChangeDeriv a b z (w l))
  rw [homFormInChart_apply Φ hz.1, homFormInChart_apply Φ (chartChange_mem_overlap hz).1,
    symm_chartChange hz, chartChangeDeriv_back hz]
  simp only [chartDeriv_comp hz (mem_chartOverlap_self hz.1)]
  exact (tangentCoordChange_comp
    ⟨⟨mem_extChartAt_source _, hz.2⟩, (extChartAt 𝓘(ℂ, E) a).map_target hz.1⟩).symm

/-- The transformation of the values is holomorphic. -/
theorem differentiableAt_homPullback_chartChange {a b : X} {z : E}
    (hz : z ∈ chartOverlap (E := E) a b) :
    DifferentiableAt ℂ (fun y => homPullback r (chartChangeDeriv a b y)
      (chartChangeDeriv b a (chartChange a b y))) z := by
  have hK : DifferentiableAt ℂ (fun y => chartChangeDeriv b a (chartChange a b y)) z :=
    ((contDiffAt_chartDeriv (chartChange_mem_overlap hz)).differentiableAt (by simp)).comp z
      ((contDiffAt_chartChange hz).differentiableAt (by simp))
  have hP : DifferentiableAt ℂ (fun y => (ContinuousMultilinearMap.compContinuousLinearMapL
      fun _ : Fin r => chartChangeDeriv a b y : HomTensor E r →L[ℂ] HomTensor E r)) z :=
    ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ (fun _ : Fin r => E)
      (fun _ => E) E).contDiff (n := 1)).differentiable one_ne_zero _ |>.comp z
        (differentiableAt_pi.2 fun _ => (contDiffAt_chartDeriv hz).differentiableAt (by simp))
  exact ((ContinuousLinearMap.compContinuousMultilinearMapL ℂ
    (fun _ : Fin r => E) E E).differentiableAt.comp z hK).clm_comp hP

/-- A form of type `(0, q)` is of this type in every chart. -/
theorem isAntilinearForm_homFormInChart (hΦ : IsSmoothHomForm Φ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) : IsAntilinearForm (homFormInChart a Φ z) :=
  fun v j => by
    refine ContinuousMultilinearMap.ext fun w => ?_
    show homFormInChart a Φ z _ w = -(I • homFormInChart a Φ z v w)
    rw [homFormInChart_apply Φ hz, homFormInChart_apply Φ hz]
    set J := chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z
    have e : (fun l => J (Function.update v j (I • v j) l)) =
        Function.update (fun l => J (v l)) j (I • J (v j)) := funext fun l => by
      rcases eq_or_ne l j with rfl | h <;> simp [*]
    rw [e, hΦ.1 _ (fun l => J (v l)) j, neg_apply, smul_apply, map_neg, map_smul]

/-- `∂̄` can be computed in every chart. -/
theorem homFormInChart_homDolbeault (hΦ : IsSmoothHomForm Φ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    homFormInChart a (homDolbeault Φ) z =
      antilinearPart (_root_.extDeriv (homFormInChart a Φ) z) := by
  set x := (extChartAt 𝓘(ℂ, E) a).symm z
  have hzx : z ∈ chartOverlap a x := mem_chartOverlap_self hz
  have hc : chartChange a x z = extChartAt 𝓘(ℂ, E) x x := rfl
  have hopen := (isOpen_chartOverlap (E := E) a x).mem_nhds hzx
  have hg := contDiffAt_chartChange hzx
  have hG : DifferentiableAt ℝ (homFormInChart x Φ) (chartChange a x z) := by
    rw [hc]
    exact ((hΦ.2 x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℂ, E)) x))).differentiableAt (by simp)
  set P := fun y => (homFormInChart x Φ (chartChange a x y)).compContinuousLinearMap
    (fderiv ℝ (chartChange a x) y) with hPdef
  have hJ : ∀ y ∈ chartOverlap (E := E) a x, fderiv ℝ (chartChange a x) y =
      (chartChangeDeriv a x y).restrictScalars ℝ := fun y hy =>
    ((hasFDerivAt_chartChange hy).restrictScalars ℝ).fderiv
  have hev : homFormInChart a Φ =ᶠ[𝓝 z] fun y =>
      ((homPullback r (chartChangeDeriv a x y)
        (chartChangeDeriv x a (chartChange a x y))).restrictScalars ℝ).compContinuousAlternatingMap
        (P y) :=
    Filter.eventually_of_mem hopen fun y hy => by
      rw [homFormInChart_eq_chartChange Φ hy]
      simp only [hPdef, hJ y hy]
  have hP : ∀ᶠ y in 𝓝 z, IsAntilinearForm (P y) :=
    Filter.eventually_of_mem hopen fun y hy => by
      show IsAntilinearForm ((homFormInChart x Φ _).compContinuousLinearMap _)
      rw [hJ y hy]
      exact (isAntilinearForm_homFormInChart hΦ
        (chartChange_mem_overlap hy).1).compContinuousLinearMap _
  have hPd : DifferentiableAt ℝ P z := by
    have hf : DifferentiableAt ℝ (fderiv ℝ (chartChange a x)) z :=
      ((hg.restrict_scalars ℝ).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    exact (hG.comp z ((hg.differentiableAt (by simp)).restrictScalars
        ℝ)).continuousAlternatingMapCompContinuousLinearMap hf
  rw [hev.extDeriv_eq, antilinearPart_extDeriv_clm
    (differentiableAt_homPullback_chartChange hzx) hP hPd, hPdef,
    extDeriv_pullback hG ((hg.restrict_scalars ℝ).of_le (le_top : (minSmoothness ℝ 2) ≤ ω))
      le_rfl, hJ z hzx, antilinearPart_compContinuousLinearMap]
  refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
  rw [homFormInChart_apply _ hz, chartChangeDeriv_back hzx]
  rfl

/-- `∂̄` of a smooth form is a smooth form. -/
theorem isSmoothHomForm_homDolbeault (hΦ : IsSmoothHomForm Φ) :
    IsSmoothHomForm (homDolbeault Φ) := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_antilinearPart (E := E) (k := q + 1)
    (V := HomTensor E r)
  refine ⟨fun x => isAntilinearForm_antilinearPart _, fun a => ?_⟩
  have hU := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a
  have h := (hΦ.2 a).fderiv_of_isOpen (m := ∞) hU (by simp)
  refine (L.contDiff.comp_contDiffOn
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E
      (HomTensor E r)).contDiff.comp_contDiffOn h)).congr fun z hz => ?_
  rw [homFormInChart_homDolbeault hΦ hz, Function.comp_apply, hL]
  rfl

/-- `∂̄ ∂̄ = 0`. -/
theorem homDolbeault_homDolbeault (hΦ : IsSmoothHomForm Φ) :
    homDolbeault (homDolbeault Φ) = 0 := by
  funext x
  have hz := mem_extChartAt_target (I := 𝓘(ℂ, E)) x
  have hnhds := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds hz
  show antilinearPart (_root_.extDeriv (homFormInChart x (homDolbeault Φ)) _) = 0
  rw [Filter.EventuallyEq.extDeriv_eq (Filter.eventually_of_mem hnhds fun y hy =>
    homFormInChart_homDolbeault hΦ hy)]
  exact antilinearPart_extDeriv_antilinearPart_extDeriv ((hΦ.2 x).contDiffAt hnhds)

/-- A covector field read in the chart at `a`. -/
def covectorInChart (a : X) (ξ : X → E →L[ℂ] ℂ) (z : E) : E →L[ℂ] ℂ :=
  (ξ ((extChartAt 𝓘(ℂ, E) a).symm z)).comp (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z)

/-- The vector slot fed into a covector field. -/
def contractForm (ξ : X → E →L[ℂ] ℂ)
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] HomTensor E r) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r := fun x =>
  show E [⋀^Fin q]→L[ℝ] CovariantTensor E r from
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin r => E) E ℂ
      (ξ x)).restrictScalars ℝ).compContinuousAlternatingMap
        (show E [⋀^Fin q]→L[ℝ] HomTensor E r from Φ x)

/-- In every chart the contraction is that of the readings. -/
theorem tensorFormInChart_contractForm (ξ : X → E →L[ℂ] ℂ)
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] HomTensor E r) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    tensorFormInChart a (contractForm ξ Φ) z =
      ((ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin r => E) E ℂ
        (covectorInChart a ξ z)).restrictScalars ℝ).compContinuousAlternatingMap
          (homFormInChart a Φ z) := by
  refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
  show _ = covectorInChart a ξ z (homFormInChart a Φ z v w)
  rw [tensorFormInChart_apply _ hz, homFormInChart_apply _ hz, covectorInChart,
    ContinuousLinearMap.comp_apply, ← chartChangeDeriv_back (mem_chartOverlap_self hz),
    chartDeriv_inv' (mem_chartOverlap_self hz)]
  rfl

/-- Contracting a smooth form with a smooth covector field gives a smooth covariant tensor valued
form. -/
theorem isSmoothTensorForm_contractForm {ξ : X → E →L[ℂ] ℂ}
    (hξ : ∀ a : X, ContDiffOn ℝ ∞ (covectorInChart a ξ) (extChartAt 𝓘(ℂ, E) a).target)
    (hΦ : IsSmoothHomForm Φ) : IsSmoothTensorForm (contractForm ξ Φ) := by
  refine ⟨fun x v j => ?_, fun a => ?_⟩
  · refine ContinuousMultilinearMap.ext fun w => ?_
    show ξ x ((show E [⋀^Fin q]→L[ℝ] HomTensor E r from Φ x) _ w) =
      -(I • ξ x ((show E [⋀^Fin q]→L[ℝ] HomTensor E r from Φ x) v w))
    rw [hΦ.1 x v j, neg_apply, smul_apply, map_neg, map_smul]
  · refine ContDiffOn.congr ?_ fun z hz => tensorFormInChart_contractForm ξ Φ hz
    exact ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E (HomTensor E r)
      (CovariantTensor E r) (Fin q)).contDiff.comp_contDiffOn
        ((ContinuousLinearMap.restrictScalarsL ℂ (HomTensor E r) (CovariantTensor E r) ℝ
          ℝ).contDiff.comp_contDiffOn
          (((ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin r => E) E
            ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn (hξ a)))).clm_apply (hΦ.2 a)

/-- Contracting with a holomorphic covector field commutes with `∂̄`. -/
theorem tensorDolbeault_contractForm {ξ : X → E →L[ℂ] ℂ}
    (hξ : ∀ a : X, DifferentiableOn ℂ (covectorInChart a ξ) (extChartAt 𝓘(ℂ, E) a).target)
    (hΦ : IsSmoothHomForm Φ) (h : IsSmoothTensorForm (contractForm ξ Φ)) :
    tensorDolbeault (contractForm ξ Φ) h = contractForm ξ (homDolbeault Φ) := by
  funext x
  have hz := mem_extChartAt_target (I := 𝓘(ℂ, E)) x
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds hz
  have hS : DifferentiableAt ℂ (fun y => ContinuousLinearMap.compContinuousMultilinearMapL ℂ
      (fun _ : Fin r => E) E ℂ (covectorInChart x ξ y)) (extChartAt 𝓘(ℂ, E) x x) :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℂ
      (fun _ : Fin r => E) E ℂ).differentiableAt.comp _ ((hξ x).differentiableAt hn)
  show antilinearPart _ = _
  rw [Filter.EventuallyEq.extDeriv_eq (Filter.eventually_of_mem hn fun y hy =>
      tensorFormInChart_contractForm ξ Φ hy),
    antilinearPart_extDeriv_clm hS (Filter.eventually_of_mem hn fun y hy =>
      isAntilinearForm_homFormInChart hΦ hy)
      (((hΦ.2 x).contDiffAt hn).differentiableAt (by simp))]
  refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
  show covectorInChart x ξ _ _ = ξ x _
  rw [covectorInChart, ContinuousLinearMap.comp_apply, extChartAt_to_inv x, chartDeriv_center]
  rfl

end FurtherTheory.AtiyahClass

end
