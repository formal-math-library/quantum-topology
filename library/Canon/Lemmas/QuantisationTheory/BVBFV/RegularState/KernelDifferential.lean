/-
The exterior derivative of forms on configurations of points of a closed manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamKernelNull
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.LogForms

/-!
# Differentials of forms on configurations

A form on configurations of points of a manifold without boundary is read in the product of the
charts at given points.  Its exterior derivative is taken at each configuration in the charts at its
own points; where the form is smooth it is the exterior derivative in any other charts.

## Main definitions

* `QuantisationTheory.BVBFV.kernelReading`: a form read in a product of charts.
* `QuantisationTheory.BVBFV.kernelDifferential`: its exterior derivative.

## Main results

* `QuantisationTheory.BVBFV.extDeriv_kernelReading`: independence of the charts.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The coordinates of distinct points in the charts at the points `c`. -/
def distinctCoordinates (c : Fin m → N) : Set (PowerVector n m) :=
  {u | (∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target) ∧
    Injective fun v => (extChartAt (𝓡 n) (c v)).symm (u v)}

omit [IsManifold (𝓡 n) ∞ N] in
/-- The coordinates of distinct points in the charts at themselves. -/
theorem mem_distinctCoordinates {y : Fin m → N} (hy : Injective y) :
    (fun v => extChartAt (𝓡 n) (y v) (y v)) ∈ distinctCoordinates (n := n) y :=
  ⟨fun v => mem_extChartAt_target (y v), by simpa only [extChartAt_to_inv] using hy⟩

/-- A form on configurations read in the charts at the points `c`. -/
def kernelReading (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (c : Fin m → N)
    (u : PowerVector n m) : PowerVector n m [⋀^Fin d]→L[ℝ] ℝ :=
  (γ fun v => (extChartAt (𝓡 n) (c v)).symm (u v)).compContinuousLinearMap (powerTangent c u)

/-- The exterior derivative of a form on configurations, in the charts at the points. -/
def kernelDifferential (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (y : Fin m → N) :
    PowerVector n m [⋀^Fin (d + 1)]→L[ℝ] ℝ :=
  extDeriv (kernelReading γ y) fun v => extChartAt (𝓡 n) (y v) (y v)

/-- A form read in the charts at a configuration is itself there. -/
theorem kernelReading_self (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (y : Fin m → N) :
    kernelReading γ y (fun v => extChartAt (𝓡 n) (y v) (y v)) = γ y := by
  have hy : (fun v => (extChartAt (𝓡 n) (y v)).symm (extChartAt (𝓡 n) (y v) (y v))) = y :=
    funext fun v => extChartAt_to_inv (I := 𝓡 n) (y v)
  have hT : powerTangent y (fun v => extChartAt (𝓡 n) (y v) (y v)) =
      ContinuousLinearMap.id ℝ (PowerVector n m) := by
    refine ContinuousLinearMap.ext fun w => funext fun v => ?_
    simp only [powerTangent, extChartAt_to_inv]
    exact tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source _)
  rw [kernelReading, hT, hy]
  rfl

/-- Smoothness at distinct points, in charts. -/
theorem isSmooth_formTerm_iff {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} :
    (formTerm γ).IsSmooth ↔ ∀ c, ContDiffOn ℝ ∞ (kernelReading γ c) (distinctCoordinates c) :=
  Iff.rfl

omit [IsManifold (𝓡 n) ∞ N] in
/-- The coordinates of distinct points form an open set. -/
theorem isOpen_distinctCoordinates [T2Space N] (c : Fin m → N) :
    IsOpen (distinctCoordinates (n := n) c) := by
  have h1 : IsOpen {u : PowerVector n m | ∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun v =>
      (isOpen_extChartAt_target (I := 𝓡 n) (c v)).preimage (continuous_apply v)
  have h2 : ContinuousOn (fun (u : PowerVector n m) v => (extChartAt (𝓡 n) (c v)).symm (u v))
      {u | ∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target} :=
    continuousOn_pi.2 fun v => (continuousOn_extChartAt_symm (c v)).comp
      (continuous_apply v).continuousOn fun u hu => hu v
  have h3 : IsOpen {y : Fin m → N | Injective y} := by
    have h : {y : Fin m → N | Injective y} = ⋂ v, ⋂ w, {y | y v = y w → v = w} := by
      ext y
      simp [Injective]
    rw [h]
    refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun w => ?_
    by_cases h : v = w
    · simp [h]
    · have h4 : IsClosed {y : Fin m → N | y v = y w} :=
        isClosed_eq (continuous_apply v) (continuous_apply w)
      simpa [h, compl_ofPred] using h4.isOpen_compl
  exact h2.isOpen_inter_preimage h1 h3

/-- The form on configurations without bulk points. -/
def noBulkForm (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (_ : Fin 0 → Empty)
    (y : Fin m → N) : ConfigurationVector n 0 m [⋀^Fin d]→L[ℝ] ℝ :=
  (γ y).compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _)

/-- A form that does not depend on a first variable is differentiable where it is in the second. -/
theorem differentiableAt_comp_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : F → F [⋀^Fin d]→L[ℝ] ℝ} {u : E × F}
    (h : DifferentiableAt ℝ θ u.2) : DifferentiableAt ℝ (fun u : E × F =>
      (θ u.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F)) u :=
  (DifferentiableAt.comp u h differentiableAt_snd).continuousAlternatingMapCompContinuousLinearMap
    (differentiableAt_const _)

/-- The exterior derivative of a form that does not depend on a first variable. -/
theorem extDeriv_comp_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : F → F [⋀^Fin d]→L[ℝ] ℝ} {u : E × F}
    (h : DifferentiableAt ℝ θ u.2) :
    extDeriv (fun u : E × F => (θ u.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F)) u =
      (extDeriv θ u.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F) := by
  have hs := extDeriv_pullback (f := ContinuousLinearMap.snd ℝ E F) (x := u) (r := 2) h
    (ContinuousLinearMap.contDiff _).contDiffAt (by simp)
  simp only [ContinuousLinearMap.fderiv] at hs
  exact hs

/-- The differential on configurations without bulk points. -/
theorem configurationDifferential_noBulkForm
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} {y : Fin m → N}
    (h : DifferentiableAt ℝ (kernelReading γ y) fun v => extChartAt (𝓡 n) (y v) (y v))
    (x : Fin 0 → Empty) :
    configurationDifferential (noBulkForm γ) x y = noBulkForm (kernelDifferential γ) x y :=
  extDeriv_comp_snd (u := configurationCoordinates x y) h

/-- **The differential does not depend on the charts.** -/
theorem extDeriv_kernelReading [T2Space N]
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : (formTerm γ).IsSmooth)
    {c : Fin m → N} {u : PowerVector n m} (hu : u ∈ distinctCoordinates c) :
    extDeriv (kernelReading γ c) u = kernelReading (kernelDifferential γ) c u := by
  have hd : ∀ {c : Fin m → N} {u : PowerVector n m}, u ∈ distinctCoordinates c →
      DifferentiableAt ℝ (kernelReading γ c) u := fun {c u} hu =>
    ((isSmooth_formTerm_iff.1 hγ c).contDiffAt
      ((isOpen_distinctCoordinates c).mem_nhds hu)).differentiableAt (by simp)
  set y : Fin m → N := fun v => (extChartAt (𝓡 n) (c v)).symm (u v)
  have hy := mem_distinctCoordinates (n := n) (y := y) hu.2
  have hc : ∀ x : Fin 0 → Empty, DifferentiableAt ℝ (configurationReading (noBulkForm γ) x y)
      (configurationCoordinates (n := n) x y) := fun x =>
    differentiableAt_comp_snd (u := configurationCoordinates (n := n) x y) (hd hy)
  have h := extDeriv_configurationReading (M := Empty) (η := noBulkForm γ) (c := Fin.elim0) (e := c)
    (u := (0, u)) ⟨fun v => v.elim0, hu.1⟩ (hc _)
  have hl : extDeriv (configurationReading (noBulkForm γ) Fin.elim0 c) (0, u) = _ :=
    extDeriv_comp_snd (u := ((0, u) : ConfigurationVector n 0 m)) (hd hu)
  rw [hl] at h
  ext w
  have hw := congrArg (fun a => a fun i => (0, w i)) h
  have he := configurationDifferential_noBulkForm (hd hy)
    (configurationBulkPoint (M := Empty) Fin.elim0 ((0, u) : ConfigurationVector n 0 m))
  exact hw.trans (congrArg (fun a => a.compContinuousLinearMap
    (chartTangent (M := Empty) Fin.elim0 c (0, u)) fun i => (0, w i)) he)

/-- The differential of a form smooth at distinct points is smooth there. -/
theorem isSmooth_kernelDifferential [T2Space N]
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : (formTerm γ).IsSmooth) :
    (formTerm (kernelDifferential γ)).IsSmooth := by
  refine isSmooth_formTerm_iff.2 fun c => ?_
  have h := isSmooth_formTerm_iff.1 hγ c
  refine ContDiffOn.congr (f := extDeriv (kernelReading γ c)) ?_ fun u hu =>
    (extDeriv_kernelReading hγ hu).symm
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (PowerVector n m)
    ℝ).contDiff.comp_contDiffOn (h.fderiv_of_isOpen (isOpen_distinctCoordinates c) (by simp))

end QuantisationTheory.BVBFV

end
