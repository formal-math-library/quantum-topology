/-
Forms with a width read in coordinates at a seam, the width varying.
-/
import Canon.Lemmas.Manifold.DifferentialForm.SliceIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CentredFactors

/-!
# Factors given by forms with a width

A form on points, or on pairs of points, and widths gives a factor depending on the width, its
slices.  In coordinates at a seam it is read with the width varying; on velocities without width
velocity this is the factor in the coordinates.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.pointReading`, `pairReading`: the forms in
  coordinates with the width varying.
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.boundaryReading`: a factor at a boundary point.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.pointReading_fst`, `pairReading_fst`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m q : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  (K : SeamCentring P seam W t c e s)

/-- A form on points and widths at one point in the coordinates, the width varying. -/
def SeamCentring.pointReading
    (σ : (x : P.M × ℝ) → TangentSpace ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ)
    (p : Fin k ⊕ Fin m) (h : ℝ) (w : ConfigurationVector (n + 1) k m) :
    (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  (Manifold.formInChartB ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre p, (0 : ℝ)) σ
    ((K.patch p).symm (patchPosition p w), h)).compContinuousLinearMap
      (((fderiv ℝ (K.patch p).symm (patchPosition p w)).comp (patchPosition p)).prodMap
        (ContinuousLinearMap.id ℝ ℝ))

/-- A form on pairs and widths at two points in the coordinates, the width varying. -/
def SeamCentring.pairReading
    (σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ)
    (p p' : Fin k ⊕ Fin m) (h : ℝ) (w : ConfigurationVector (n + 1) k m) :
    (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  (Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
    ((K.centre p, K.centre p'), (0 : ℝ)) σ
    (((K.patch p).symm (patchPosition p w), (K.patch p').symm (patchPosition p' w)),
      h)).compContinuousLinearMap
      ((((fderiv ℝ (K.patch p).symm (patchPosition p w)).comp (patchPosition p)).prod
          ((fderiv ℝ (K.patch p').symm (patchPosition p' w)).comp (patchPosition p'))).prodMap
        (ContinuousLinearMap.id ℝ ℝ))

/-- A factor at a boundary point, with velocities of width that it does not see. -/
def SeamCentring.boundaryReading
    (f : (y : P.N) → TangentSpace (𝓡 (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ) (b : Fin m) (h : ℝ)
    (w : ConfigurationVector (n + 1) k m) :
    (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  (K.factorForm h w (SeamFactor.boundary b q f : SeamFactor P k m)).compContinuousLinearMap
    (ContinuousLinearMap.fst ℝ _ ℝ)

variable {K} {w : ConfigurationVector (n + 1) k m}

/-- **Without width velocity a form on points and widths is the slice.** -/
theorem SeamCentring.pointReading_fst
    {σ : (x : P.M × ℝ) → TangentSpace ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    {p : Fin k ⊕ Fin m} {h : ℝ}
    (hp : (K.patch p).symm (patchPosition p w) ∈ (extChartAt (𝓡∂ (n + 2)) (K.centre p)).target)
    (x : Fin q → ConfigurationVector (n + 1) k m) :
    K.pointReading σ p h w (fun i => (x i, 0)) =
      K.factorForm h w (SeamFactor.point p q fun h =>
        Manifold.pullback (𝓡∂ (n + 2)) ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (fun y : P.M => (y, h)) σ) x := by
  simp only [pointReading, factorForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [Manifold.formInChartB_slice σ (K.centre p) (0 : ℝ) hp (y := h) (by simp [chartAt_self_eq])]
  rfl

/-- **Without width velocity a form on pairs and widths is the slice.** -/
theorem SeamCentring.pairReading_fst
    {σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    {p p' : Fin k ⊕ Fin m} {h : ℝ}
    (hp : (K.patch p).symm (patchPosition p w) ∈ (extChartAt (𝓡∂ (n + 2)) (K.centre p)).target)
    (hp' : (K.patch p').symm (patchPosition p' w) ∈
      (extChartAt (𝓡∂ (n + 2)) (K.centre p')).target)
    (x : Fin q → ConfigurationVector (n + 1) k m) :
    K.pairReading σ p p' h w (fun i => (x i, 0)) =
      K.factorForm h w (SeamFactor.pair p p' q fun h =>
        Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (fun y : P.M × P.M => (y, h)) σ) x := by
  simp only [pairReading, factorForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [Manifold.formInChartB_slice σ (K.centre p, K.centre p') (0 : ℝ) (y := h)
    (z := ((K.patch p).symm (patchPosition p w), (K.patch p').symm (patchPosition p' w)))
    (by rw [extChartAt_prod]; exact ⟨hp, hp'⟩) (by simp [chartAt_self_eq])]
  rfl

/-- The positions of a configuration in the image lie in the charts. -/
theorem SeamCentring.symm_patchPosition_mem (hw : w ∈ K.coords '' s) (p : Fin k ⊕ Fin m) :
    (K.patch p).symm (patchPosition p w) ∈ (extChartAt (𝓡∂ (n + 2)) (K.centre p)).target := by
  obtain ⟨u, hu, rfl⟩ := hw
  rw [SeamCentring.patchPosition_coords hu, (K.patch p).left_inv (K.mem_patch u hu p)]
  exact (extChartAt (𝓡∂ (n + 2)) _).map_source (K.source_mem u hu p)

end QuantisationTheory.BVBFV.ClusterLimit

end
