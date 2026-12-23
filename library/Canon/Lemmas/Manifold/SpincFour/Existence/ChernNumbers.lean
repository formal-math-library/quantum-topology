/-
Integrals of products of the closed two-forms of cocycles.
-/
import Canon.Lemmas.Manifold.CechDeRham.Nerve
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.WedgeAlgebra.AlternatizeWedge
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# Chern numbers of the forms of cochains

The square of `w + 2 e` integrates to `∫ w ∧ w + 4 ∫ w ∧ e + 4 ∫ e ∧ e`, and the form of a
cochain that becomes a coboundary after a non-zero multiple integrates to zero against every
closed two-form, by Stokes' theorem.

## Main results

* `CechDeRham.integral_wedgeForms_add_two_smul`
* `CechDeRham.integral_wedgeForms_cochainForm_eq_zero`
-/

open Set Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace CechDeRham

open Manifold Manifold.WedgeAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] in
/-- Real two-forms commute. -/
theorem wedgeForms_two_comm (α β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeForms α β = wedgeForms β α := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (wedgeAt_comm (E := E) (α x) (β x) v).trans ?_
  norm_num
  rfl

section Bilinear

variable {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] {w : F → G → K} {f : E → F} {g : E → G}
  {s : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A continuous bilinear map of smooth maps is smooth. -/
private theorem contDiffOn_bilinear (hw : ∃ B : F →L[ℝ] G →L[ℝ] K, ∀ a b, B a b = w a b)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => w (f x) (g x)) s := by
  obtain ⟨B, hB⟩ := hw
  exact ((B.contDiff.comp_contDiffOn hf).clm_apply hg).congr fun x _ => (hB _ _).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a continuous bilinear map of differentiable maps. -/
private theorem exists_hasFDerivWithinAt_bilinear
    (hw : ∃ B : F →L[ℝ] G →L[ℝ] K, ∀ a b, B a b = w a b) {x : E} {f' : E →L[ℝ] F} {g' : E →L[ℝ] G}
    (hf : HasFDerivWithinAt f f' s x) (hg : HasFDerivWithinAt g g' s x) :
    ∃ L₁ L₂ : E →L[ℝ] K, HasFDerivWithinAt (fun y => w (f y) (g y)) (L₁ + L₂) s x ∧
      (∀ v, L₁ v = w (f x) (g' v)) ∧ ∀ v, L₂ v = w (f' v) (g x) := by
  obtain ⟨B, hB⟩ := hw
  exact ⟨_, _, (B.hasFDerivWithinAt_of_bilinear hf hg).congr (fun y _ => (hB _ _).symm)
    (hB _ _).symm, fun v => by simp [hB], fun v => by simp [hB]⟩

end Bilinear

/-- The wedge product in a chart. -/
private theorem formInChartB_wedgeForms {p q : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (x₀ : M) (z : E) :
    formInChartB I x₀ (wedgeForms α β) z =
      wedgeAt (formInChartB I x₀ α z) (formInChartB I x₀ β z) :=
  (wedgeAt_compContinuousLinearMap (E := E) (F := E) _ _ _).symm

/-- The wedge product of smooth forms is smooth. -/
private theorem isSmoothForm_wedgeForms {p q : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm I α)
    (hβ : IsSmoothForm I β) : IsSmoothForm I (wedgeForms α β) := fun x₀ =>
  (contDiffOn_bilinear exists_continuousBilinear_wedgeAt (hα x₀) (hβ x₀)).congr fun z _ =>
    formInChartB_wedgeForms α β x₀ z

/-- The Leibniz rule `d (α ∧ β) = dα ∧ β + (-1) ^ p • α ∧ dβ`. -/
private theorem extDeriv_wedgeForms_apply {p q : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm I α)
    (hβ : IsSmoothForm I β) (x : M) (v : Fin (p + q + 1) → TangentSpace I x) :
    extDeriv I (wedgeForms α β) x v =
      wedgeForms (extDeriv I α) β x (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℝ) ^ p • wedgeForms α (extDeriv I β) x v := by
  set z := extChartAt I x x
  set a := formInChartB I x α
  set b := formInChartB I x β
  have hfun : formInChartB I x (wedgeForms α β) = fun y => wedgeAt (a y) (b y) :=
    funext fun y => formInChartB_wedgeForms α β x y
  have hda : DifferentiableWithinAt ℝ a (range I) z := hα.differentiableWithinAt x
  have hdb : DifferentiableWithinAt ℝ b (range I) z := hβ.differentiableWithinAt x
  obtain ⟨L₁, L₂, hL, h₁, h₂⟩ := exists_hasFDerivWithinAt_bilinear exists_continuousBilinear_wedgeAt
    hda.hasFDerivWithinAt hdb.hasFDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ (range I) z := I.uniqueDiffOn _ (mem_range_self _)
  have ea : a z = α x := formInChart_extChartAt_self α x
  have eb : b z = β x := formInChart_extChartAt_self β x
  have key : ∀ w : Fin (p + q + 1) → E,
      extDerivWithin (fun y => wedgeAt (a y) (b y)) (range I) z w =
        wedgeAt (extDerivWithin a (range I) z) (b z)
            (w ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
          (-1 : ℝ) ^ p • wedgeAt (a z) (extDerivWithin b (range I) z) w := by
    intro w
    rw [extDerivWithin, hL.fderivWithin hu, ContinuousAlternatingMap.alternatizeUncurryFin_add,
      ContinuousAlternatingMap.add_apply, add_comm]
    exact congrArg₂ (· + ·) (alternatizeUncurryFin_wedgeAt_left h₂ w)
      (alternatizeUncurryFin_wedgeAt_right h₁ w)
  rw [← hfun, ea, eb] at key
  exact key v

variable [T2Space M] [CompactSpace M] (o : Orientation I M)

/-- The integral of a multiple of a four-form, on a four-manifold. -/
private theorem integral_four_form_smul (h : 2 + 2 = finrank ℝ E) (r : ℝ)
    (α : (x : M) → TangentSpace I x [⋀^Fin (2 + 2)]→L[ℝ] ℝ) :
    integral I o (fun x => r • α x) = r * integral I o α := by
  unfold integral
  rw [dif_pos h, dif_pos h]
  exact chartSum_smul I o r α h _ _ _ _

/-- The square of `w + 2 e`, integrated. -/
theorem integral_wedgeForms_add_two_smul
    {w e : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : IsSmoothForm I w) (he : IsSmoothForm I e) :
    integral I o (wedgeForms (w + (2 : ℝ) • e) (w + (2 : ℝ) • e)) =
      integral I o (wedgeForms w w) + 4 * integral I o (wedgeForms w e) +
        4 * integral I o (wedgeForms e e) := by
  have hkey : ∀ a b : E [⋀^Fin 2]→L[ℝ] ℝ, wedgeAt b a = wedgeAt a b →
      wedgeAt (a + (2 : ℝ) • b) (a + (2 : ℝ) • b) =
        (wedgeAt a a + (4 : ℝ) • wedgeAt a b) + (4 : ℝ) • wedgeAt b b := fun a b hab => by
    simp only [WedgeAlgebra.wedgeAt_add_left, WedgeAlgebra.wedgeAt_add_right,
      WedgeAlgebra.wedgeAt_smul_left, WedgeAlgebra.wedgeAt_smul_right, hab]
    module
  have hsplit : wedgeForms (w + (2 : ℝ) • e) (w + (2 : ℝ) • e) =
      fun x => (wedgeForms w w x + (4 : ℝ) • wedgeForms w e x) + (4 : ℝ) • wedgeForms e e x :=
    funext fun x => hkey (w x) (e x) (congrFun (wedgeForms_two_comm e w) x)
  have hww := isSmoothForm_wedgeForms hw hw
  have hwe := isSmoothForm_wedgeForms hw he
  have hee := isSmoothForm_wedgeForms he he
  rw [hsplit]
  by_cases hk : 2 + 2 = finrank ℝ E
  · refine (integral_add_of_continuousInCharts I o (hww.add (hwe.const_smul 4)).continuousInCharts
      (hee.const_smul 4).continuousInCharts hk).trans ?_
    refine (congrArg (· + _) (integral_add_of_continuousInCharts I o hww.continuousInCharts
      (hwe.const_smul 4).continuousInCharts hk)).trans ?_
    exact congrArg₂ (_ + · + ·) (integral_four_form_smul o hk 4 _)
      (integral_four_form_smul o hk 4 _)
  · simp [integral, dif_neg hk]

/-- The form of a cochain of which a non-zero multiple is a coboundary at every point integrates
to zero against closed two-forms. -/
theorem integral_wedgeForms_cochainForm_eq_zero [I.Boundaryless] (hE : finrank ℝ E = 4)
    {A : Type*} [Fintype A] {ρ : A → M → ℝ} (hρ : IsPartition I ρ) {x : (Fin 3 → A) → ℝ}
    {m : ℝ} (hm : m ≠ 0) {y : (Fin 2 → A) → ℝ}
    (hxy : ∀ p, ∀ a : Fin 3 → A, (∀ i, p ∈ tsupport (ρ (a i))) → m * x a = coboundary y a)
    {β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsSmoothForm I β)
    (hd : extDeriv I β = 0) :
    integral I o (wedgeForms (cochainForm I ρ 2 x) β) = 0 := by
  have hform : m • cochainForm I ρ 2 x = extDeriv I (cochainForm I ρ 1 y) := by
    rw [hρ.extDeriv_cochainForm, ← cochainForm_smul]
    exact funext fun p => cochainForm_congr fun a ha => hxy p a ha
  have hy := hρ.isSmoothForm_cochainForm (n := 1) y
  have hzero : integral I o (extDeriv I (wedgeForms (cochainForm I ρ 1 y) β)) = 0 :=
    integral_extDeriv_eq_zero o hE.symm (isSmoothForm_wedgeForms hy hβ)
  have hleib : extDeriv I (wedgeForms (cochainForm I ρ 1 y) β) =
      fun p => m • wedgeForms (cochainForm I ρ 2 x) β p := by
    funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hr : wedgeForms (cochainForm I ρ 1 y) (extDeriv I β) p = 0 := by
      rw [hd]
      change wedgeAt (E := E) _ (0 : E [⋀^Fin 3]→L[ℝ] ℝ) = 0
      rw [← zero_smul ℝ (0 : E [⋀^Fin 3]→L[ℝ] ℝ), WedgeAlgebra.wedgeAt_smul_right, zero_smul]
    refine (extDeriv_wedgeForms_apply hy hβ p v).trans ?_
    rw [hr, ← hform]
    refine (congrArg₂ (· + ·) (congrFun (congrArg DFunLike.coe
      (WedgeAlgebra.wedgeAt_smul_left (E := E) m (cochainForm I ρ 2 x p) (β p))) _)
      (smul_zero _)).trans ?_
    rw [add_zero]
    rfl
  rw [hleib, integral_four_form_smul o hE.symm] at hzero
  exact (mul_eq_zero.1 hzero).resolve_left hm

end CechDeRham
