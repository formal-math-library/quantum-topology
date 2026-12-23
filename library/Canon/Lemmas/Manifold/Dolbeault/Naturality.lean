/-
The operator `∂̄` and the wedge product read in charts.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.Dolbeault.FlatLeibniz
import Canon.Lemmas.Manifold.Dolbeault.RealChange
import Canon.Lemmas.RozanskyWitten.AlternatingForms

/-!
# `∂̄` and the wedge product in charts

The changes of coordinates of a complex manifold have complex linear derivatives, so the component
of type `(0, k)` does not depend on the chart.

* `Manifold.dolbeault_eq_antilinearPart`: on forms of type `(0, q)` the operator `∂̄` is the part
  of type `(0, q + 1)` of the exterior derivative.
* `Manifold.formInChartB_dolbeault`: `∂̄` can be computed in every chart.
* `Manifold.IsSmoothForm.dolbeault`, `Manifold.IsSmoothForm.wedgeForms`: smoothness.
* `Manifold.dolbeault_wedgeForms_apply`: the Leibniz rule.
-/

open scoped Manifold ContDiff
open Complex (I)
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k p q : ℕ}

/-- The component of type `(0, k)` is at most as large as the form. -/
theorem norm_antilinearPart_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (η : E [⋀^Fin k]→L[ℝ] V) : ‖antilinearPart η‖ ≤ ‖η‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [antilinearPart_apply, norm_smul, norm_inv, norm_pow, Complex.norm_ofNat]
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖η‖ * ∏ i, ‖v i‖)
    fun s _ => ?_).trans_eq (by simp [nsmul_eq_mul]))
  rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
  refine (η.le_opNorm _).trans_eq (congrArg (‖η‖ * ·) (Finset.prod_congr rfl fun i _ => ?_))
  split <;> simp [norm_smul]

/-- The projection to the component of type `(0, k)` is continuous linear. -/
theorem exists_continuousLinear_antilinearPart {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] : ∃ L : (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] E [⋀^Fin k]→L[ℝ] V,
      ∀ η, L η = antilinearPart η := by
  refine ⟨LinearMap.mkContinuous
    { toFun := antilinearPart
      map_add' := antilinearPart_add
      map_smul' := fun c η => ?_ } 1 fun η => by simpa using norm_antilinearPart_le η, fun η => rfl⟩
  rw [← Complex.coe_smul, antilinearPart_smul, Complex.coe_smul, RingHom.id_apply]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- The component of type `(0, k)` does not depend on the chart. -/
theorem formInChartB_antilinearPart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) (x₀ : X) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    formInChartB 𝓘(ℝ, E) x₀ (fun x => show E [⋀^Fin k]→L[ℝ] V from
        antilinearPart (show E [⋀^Fin k]→L[ℝ] V from η x)) z =
      antilinearPart (formInChartB 𝓘(ℝ, E) x₀ η z) := by
  change ContinuousAlternatingMap.compContinuousLinearMap (M := E)
      (antilinearPart (show E [⋀^Fin k]→L[ℝ] V from η ((extChartAt 𝓘(ℝ, E) x₀).symm z)))
      (tangentCoordChange 𝓘(ℝ, E) x₀ _ _) =
    antilinearPart (E := E) (ContinuousAlternatingMap.compContinuousLinearMap (M := E) (η _)
      (tangentCoordChange 𝓘(ℝ, E) x₀ _ _))
  rw [tangentCoordChange_real ((extChartAt 𝓘(ℝ, E) x₀).map_target hz) (mem_extChartAt_source _)]
  exact (antilinearPart_compContinuousLinearMap (E := E) (F := E) _ _).symm

/-- A form of type `(0, k)` is of this type in every chart. -/
theorem isAntilinearForm_formInChartB {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (h : ∀ x, IsAntilinearForm (E := E) (η x)) (x₀ : X) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    IsAntilinearForm (formInChartB 𝓘(ℝ, E) x₀ η z) := by
  change IsAntilinearForm (E := E) (ContinuousAlternatingMap.compContinuousLinearMap (M := E) (η _)
    (tangentCoordChange 𝓘(ℝ, E) x₀ _ _))
  rw [tangentCoordChange_real ((extChartAt 𝓘(ℝ, E) x₀).map_target hz) (mem_extChartAt_source _)]
  exact (h _).compContinuousLinearMap _

/-- On a smooth form of type `(0, q)`, the value of `∂̄` is the component of type `(0, q + 1)` of
the exterior derivative. -/
theorem dolbeault_eq_antilinearPart {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : IsSmoothForm 𝓘(ℝ, E) η) (ha : ∀ x, IsAntilinearForm (E := E) (η x)) (x : X) :
    (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from dolbeault η x) =
      antilinearPart (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, E) η x) := by
  set z := extChartAt 𝓘(ℝ, E) x x with hzdef
  set F := formInChartB 𝓘(ℝ, E) x η with hFdef
  have hD : (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, E) η x) =
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ F z) := by
    change extDerivWithin F (range 𝓘(ℝ, E)) z = _
    rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
    rfl
  have hd : DifferentiableAt ℝ F z := by
    have := h.differentiableWithinAt x
    rwa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
  have hL : ∀ u, IsAntilinearForm (fderiv ℝ F z u) :=
    isAntilinearForm_fderiv (Filter.eventually_of_mem
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target (I := 𝓘(ℝ, E)) x))
      fun y hy => isAntilinearForm_formInChartB ha x hy) hd
  have hI : ∀ (u : E) (w : Fin q → E),
      fderiv ℝ F z u (fun l => I • w l) = (-I) ^ q * fderiv ℝ F z u w := fun u w => by
    simpa using (hL u).map_ite w Finset.univ
  have h1 : extDeriv 𝓘(ℝ, E) (rotateForm (-I) η) x = I ^ q • extDeriv 𝓘(ℝ, E) η x := by
    rw [rotateForm_neg_I ha, extDeriv_complex_smul _ h]
  rw [hD, antilinearPart_alternatizeUncurryFin _ hL]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have e : ∀ w, (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, E) η x) w =
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ F z) w := fun w => by rw [hD]
  change (2 : ℂ)⁻¹ * ((show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, E) η x) v +
      I * (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, E) (rotateForm (-I) η) x)
        (fun l => I • v l)) = _
  rw [h1]
  change (2 : ℂ)⁻¹ * ((show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, E) η x) v +
      I * (I ^ q * (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, E) η x)
        (fun l => I • v l))) = _
  rw [e, e]
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hq : I ^ q * (-I) ^ q = 1 := by rw [← mul_pow]; simp
  have hrem : (i.removeNth fun l => I • v l) = fun l => I • i.removeNth v l := rfl
  simp only [hrem, hI, conjLinearPart_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, zsmul_eq_mul, smul_eq_mul]
  linear_combination ((2 : ℂ)⁻¹ * I * (((-1 : ℤ) ^ (i : ℕ) : ℤ) : ℂ) *
    fderiv ℝ F z (I • v i) (i.removeNth v)) * hq

/-- `∂̄` of a smooth form of type `(0, q)`, read in any chart. -/
theorem formInChartB_dolbeault {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : IsSmoothForm 𝓘(ℝ, E) η) (ha : ∀ x, IsAntilinearForm (E := E) (η x)) (x₀ : X) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    formInChartB 𝓘(ℝ, E) x₀ (dolbeault η) z =
      antilinearPart (_root_.extDeriv (formInChartB 𝓘(ℝ, E) x₀ η) z) := by
  have e : dolbeault η = fun x => show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from
      antilinearPart (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, E) η x) :=
    funext (dolbeault_eq_antilinearPart h ha)
  rw [e]
  refine (formInChartB_antilinearPart (extDeriv 𝓘(ℝ, E) η) x₀ hz).trans ?_
  rw [formInChart_extDeriv h x₀ hz, ModelWithCorners.range_eq_univ, extDerivWithin_univ]

/-- The values of `∂̄` on forms of type `(0, q)` are of type `(0, q + 1)`. -/
theorem isAntilinearForm_dolbeault {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : IsSmoothForm 𝓘(ℝ, E) η) (ha : ∀ x, IsAntilinearForm (E := E) (η x))
    (x : X) : IsAntilinearForm (E := E) (dolbeault η x) := by
  show IsAntilinearForm (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from dolbeault η x)
  rw [dolbeault_eq_antilinearPart h ha x]
  exact isAntilinearForm_antilinearPart (E := E) _

/-- `∂̄` of a smooth form of type `(0, q)` is smooth. -/
theorem IsSmoothForm.dolbeault {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : IsSmoothForm 𝓘(ℝ, E) η) (ha : ∀ x, IsAntilinearForm (E := E) (η x)) :
    IsSmoothForm 𝓘(ℝ, E) (Manifold.dolbeault η) := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_antilinearPart (E := E) (k := q + 1) (V := ℂ)
  intro x₀
  refine (L.contDiff.comp_contDiffOn (h.extDeriv x₀)).congr fun z hz => ?_
  rw [formInChartB_dolbeault h ha x₀ hz, Function.comp_apply, hL, formInChart_extDeriv h x₀ hz,
    ModelWithCorners.range_eq_univ, extDerivWithin_univ]

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product read in a chart. -/
theorem formInChartB_wedgeForms [IsManifold 𝓘(ℝ, E) ∞ X]
    (α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) (x₀ : X) (z : E) :
    formInChartB 𝓘(ℝ, E) x₀ (wedgeForms α β) z =
      wedgeAt (formInChartB 𝓘(ℝ, E) x₀ α z) (formInChartB 𝓘(ℝ, E) x₀ β z) :=
  (wedgeAt_compContinuousLinearMap (E := E) (F := E) _ _ _).symm

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product of smooth forms is smooth. -/
theorem IsSmoothForm.wedgeForms [IsManifold 𝓘(ℝ, E) ∞ X]
    {α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hα : IsSmoothForm 𝓘(ℝ, E) α)
    (hβ : IsSmoothForm 𝓘(ℝ, E) β) : IsSmoothForm 𝓘(ℝ, E) (Manifold.wedgeForms α β) := by
  obtain ⟨B, hB⟩ := exists_continuousBilinear_wedgeAt (E := E) (p := p) (q := q)
  intro x₀
  refine ((B.contDiff.comp_contDiffOn (hα x₀)).clm_apply (hβ x₀)).congr fun z _ => ?_
  rw [formInChartB_wedgeForms, Function.comp_apply, hB]

/-- **The Leibniz rule** for `∂̄` of a product of forms of types `(0, p)` and `(0, q)`. -/
theorem dolbeault_wedgeForms_apply {α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hα : IsSmoothForm 𝓘(ℝ, E) α)
    (hβ : IsSmoothForm 𝓘(ℝ, E) β) (ha : ∀ x, IsAntilinearForm (E := E) (α x))
    (hb : ∀ x, IsAntilinearForm (E := E) (β x)) (x : X) (v : Fin (p + q + 1) → E) :
    dolbeault (wedgeForms α β) x v =
      wedgeForms (dolbeault α) β x (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℂ) ^ p * wedgeForms α (dolbeault β) x v := by
  have hd : ∀ {k : ℕ} {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℂ},
      IsSmoothForm 𝓘(ℝ, E) η →
        DifferentiableAt ℝ (formInChartB 𝓘(ℝ, E) x η) (extChartAt 𝓘(ℝ, E) x x) := fun h => by
    have := h.differentiableWithinAt x
    rwa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have h := antilinearPart_extDeriv_wedgeAt_apply (hd hα) (hd hβ)
    (isAntilinearForm_formInChartB ha x hz) (isAntilinearForm_formInChartB hb x hz) v
  have hf : formInChartB 𝓘(ℝ, E) x (wedgeForms α β) = fun y =>
      wedgeAt (formInChartB 𝓘(ℝ, E) x α y) (formInChartB 𝓘(ℝ, E) x β y) :=
    funext (formInChartB_wedgeForms α β x)
  have hdol : ∀ {k : ℕ} {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℂ},
      IsSmoothForm 𝓘(ℝ, E) η → (∀ y, IsAntilinearForm (E := E) (η y)) →
      (show E [⋀^Fin (k + 1)]→L[ℝ] ℂ from dolbeault η x) =
        antilinearPart (_root_.extDeriv (formInChartB 𝓘(ℝ, E) x η) (extChartAt 𝓘(ℝ, E) x x)) :=
    fun {k η} hs hη => by
      rw [dolbeault_eq_antilinearPart hs hη x]
      show antilinearPart (extDerivWithin (formInChartB 𝓘(ℝ, E) x η) (range 𝓘(ℝ, E)) _) = _
      rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  have hv : ∀ {k : ℕ} (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℂ),
      formInChartB 𝓘(ℝ, E) x η (extChartAt 𝓘(ℝ, E) x x) = (show E [⋀^Fin k]→L[ℝ] ℂ from η x) :=
    fun η => by
      ext u
      exact formInChart_self x η u
  rw [hv α, hv β, ← hf, ← hdol (hα.wedgeForms hβ) fun y => (ha y).wedgeAt (hb y), ← hdol hα ha,
    ← hdol hβ hb] at h
  exact h

end Manifold

end
