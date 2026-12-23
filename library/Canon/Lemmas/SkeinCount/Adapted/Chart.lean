/-
Coordinates which carry a brane to the flat model: differentials and linear parts.
-/
import Canon.Geometry.SkeinCount.Models
import Canon.Lemmas.Manifold.Orientation.PositiveFrame

/-!
# Adapted coordinates

In adapted coordinates the four-chain lies in `{y₁ = y₂ = 0}`, with coordinates
`(y₃, x₁, x₂, x₃)`.

## Main statements

* `SkeinsOnBranes.chainCoord`, `SkeinsOnBranes.chainSection`: the coordinates of the chain.
* `SkeinsOnBranes.normalPart`, `SkeinsOnBranes.tangentPart`: the imaginary and the real parts of the
  first two coordinates.
* `SkeinsOnBranes.BraneFamily.IsPointChart`: charts without the condition on the orientation of the
  chain.
* `SkeinsOnBranes.BraneFamily.IsPointChart.exists_linearEquiv`: the differential of the chart.
* `SkeinsOnBranes.BraneFamily.IsPointChart.injective_mfderiv_chainCoord`: the chain is a graph over
  its coordinates.
-/

open Set Module Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The coordinates `(y₃, x₁, x₂, x₃)` of `{y₁ = y₂ = 0}`. -/
def chainCoord : (Fin 3 → ℂ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![Complex.imCLM.comp (ContinuousLinearMap.proj 2),
    Complex.reCLM.comp (ContinuousLinearMap.proj 0), Complex.reCLM.comp
    (ContinuousLinearMap.proj 1), Complex.reCLM.comp (ContinuousLinearMap.proj 2)]

/-- The point of `{y₁ = y₂ = 0}` with coordinates `(y₃, x₁, x₂, x₃)`. -/
def chainSection : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi ![Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1),
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2),
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj 3) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0)]

theorem chainCoord_apply (z : Fin 3 → ℂ) :
    chainCoord z = ![(z 2).im, (z 0).re, (z 1).re, (z 2).re] := by
  funext i
  fin_cases i <;> rfl

theorem chainCoord_chainSection (v : Fin 4 → ℝ) : chainCoord (chainSection v) = v := by
  funext i
  fin_cases i <;> simp [chainCoord, chainSection]

theorem chainSection_im_zero (v : Fin 4 → ℝ) : (chainSection v 0).im = 0 := by
  simp [chainSection]

theorem chainSection_im_one (v : Fin 4 → ℝ) : (chainSection v 1).im = 0 := by
  simp [chainSection]

theorem chainSection_chainCoord {z : Fin 3 → ℂ} (h0 : (z 0).im = 0) (h1 : (z 1).im = 0) :
    chainSection (chainCoord z) = z := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [chainCoord, chainSection, h0, h1]

/-- The imaginary parts `(y₁, y₂)` of the first two coordinates. -/
def normalPart : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  (Complex.imCLM.comp (ContinuousLinearMap.proj 0)).smulRight 1 +
    (Complex.imCLM.comp (ContinuousLinearMap.proj 1)).smulRight Complex.I

theorem normalPart_apply (z : Fin 3 → ℂ) : normalPart z = ⟨(z 0).im, (z 1).im⟩ := by
  apply Complex.ext <;> simp [normalPart]

/-- The real parts `(x₁, x₂)` of the first two coordinates. -/
def tangentPart : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  (Complex.reCLM.comp (ContinuousLinearMap.proj 0)).smulRight 1 +
    (Complex.reCLM.comp (ContinuousLinearMap.proj 1)).smulRight Complex.I

theorem tangentPart_apply (z : Fin 3 → ℂ) : tangentPart z = ⟨(z 0).re, (z 1).re⟩ := by
  apply Complex.ext <;> simp [tangentPart]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ}

namespace BraneFamily

/-- The chain at one time is smooth. -/
theorem contMDiff_chainMap_time (B : BraneFamily σ IM M) (s : ℝ) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ (B.chainMap s) :=
  B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id)

/-- The Lagrangian at one time is smooth. -/
theorem contMDiff_map_time (B : BraneFamily σ IM M) (s : ℝ) :
    ContMDiff IM 𝓘(ℝ, E) ∞ (B.map s) :=
  B.contMDiff_map.comp (contMDiff_const.prodMk contMDiff_id)

/-- The conditions on an adapted chart except that on the orientation of the chain. -/
def IsPointChart (B : BraneFamily σ IM M) (s : ℝ) (U : Set X) (Φ : X → Fin 3 → ℂ) : Prop :=
  IsOpen U ∧ BijOn Φ U univ ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ U ∧
    (∀ x ∈ U, B.ambientOrientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℂ) complexFrame.orientation) Φ x) ∧
    (∀ x ∈ U, x ∈ range (B.map s) ↔ ∀ i, (Φ x i).im = 0) ∧
    (∀ m, B.map s m ∈ U → ∃ r : ℝ, r ≠ 0 ∧
      (show Fin 3 → ℂ from mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Φ (B.map s m')) m
        (B.vectorField s m)) = Pi.single 2 (r : ℂ)) ∧
    (∀ w, B.chainMap s w ∈ U → (Φ (B.chainMap s w) 0).im = 0 ∧ (Φ (B.chainMap s w) 1).im = 0 ∧
      B.chainWeight w = 1 ∧
      Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w)) ∧
    ∀ x ∈ U, x ∉ range (B.map s) → (Φ x 0).im = 0 → (Φ x 1).im = 0 → ∃! w, B.chainMap s w = x

/-- An adapted chart satisfies all these conditions. -/
theorem IsAdaptedChart.isPointChart (h : B.IsAdaptedChart s U Φ) : B.IsPointChart s U Φ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1⟩

namespace IsPointChart

variable (h : B.IsPointChart s U Φ)
include h

/-- The chart is smooth at the points of its domain. -/
theorem contMDiffAt {x : X} (hx : x ∈ U) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ x :=
  h.2.2.1.contMDiffAt (h.1.mem_nhds hx)

/-- The chart is differentiable at the points of its domain. -/
theorem mdifferentiableAt {x : X} (hx : x ∈ U) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x :=
  (h.contMDiffAt hx).mdifferentiableAt (by simp)

/-- The differential of the chart is an isomorphism carrying the orientation of `X` to that of
`ℂ³`. -/
theorem exists_linearEquiv {x : X} (hx : x ∈ U) :
    ∃ L : E ≃ₗ[ℝ] (Fin 3 → ℂ),
      (∀ v : E, L v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x v) ∧
      _root_.Orientation.reindex ℝ (Fin 3 → ℂ) (finCongr L.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) L
          (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from B.ambientOrientation.toFun x)) =
        complexFrame.orientation :=
  h.2.2.2.1 x hx

/-- The differential of the chart is bijective. -/
theorem bijective_mfderiv {x : X} (hx : x ∈ U) :
    Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x) := by
  obtain ⟨L, hL, -⟩ := h.exists_linearEquiv hx
  rw [show ⇑(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x) = ⇑L from (funext hL).symm]
  exact L.bijective

/-- In the chart, near a point of the chain the chain is the image of its coordinates. -/
theorem eventuallyEq_chainSection {w : B.Chain} (hw : B.chainMap s w ∈ U) :
    (Φ ∘ B.chainMap s) =ᶠ[𝓝 w] chainSection ∘ chainCoord ∘ Φ ∘ B.chainMap s := by
  filter_upwards [(B.contMDiff_chainMap_time s).continuous.continuousAt.preimage_mem_nhds
    (h.1.mem_nhds hw)] with w' hw'
  exact (chainSection_chainCoord (h.2.2.2.2.2.2.1 w' hw').1 (h.2.2.2.2.2.2.1 w' hw').2.1).symm

/-- The coordinates of the chain are smooth. -/
theorem contMDiffAt_chainCoord {w : B.Chain} (hw : B.chainMap s w ∈ U) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) ∞ (chainCoord ∘ Φ ∘ B.chainMap s) w :=
  chainCoord.contMDiff.contMDiffAt.comp _
    ((h.contMDiffAt hw).comp _ (B.contMDiff_chainMap_time s).contMDiffAt)

/-- The differential of the coordinates of the chain is that of the chart on the chain. -/
theorem mfderiv_chainCoord {w : B.Chain} (hw : B.chainMap s w ∈ U)
    (v : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s) w v =
      chainCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.chainMap s w)
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w v)) := by
  have hc := (B.contMDiff_chainMap_time s).contMDiffAt (x := w) |>.mdifferentiableAt (by simp)
  rw [mfderiv_comp w chainCoord.mdifferentiableAt ((h.mdifferentiableAt hw).comp w hc),
    mfderiv_comp w (h.mdifferentiableAt hw) hc, ContinuousLinearMap.mfderiv_eq]
  rfl

/-- The differential of the chart on the chain is tangent to `{y₁ = y₂ = 0}`. -/
theorem chainSection_mfderiv_chainCoord {w : B.Chain} (hw : B.chainMap s w ∈ U)
    (v : EuclideanSpace ℝ (Fin 4)) :
    chainSection (mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s) w v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.chainMap s w)
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w v) := by
  have hc := (B.contMDiff_chainMap_time s).contMDiffAt (x := w) |>.mdifferentiableAt (by simp)
  have h1 := (h.eventuallyEq_chainSection hw).mfderiv_eq (I := 𝓡∂ 4) (I' := 𝓘(ℝ, Fin 3 → ℂ))
  rw [mfderiv_comp w (h.mdifferentiableAt hw) hc, mfderiv_comp w chainSection.mdifferentiableAt
    ((h.contMDiffAt_chainCoord hw).mdifferentiableAt (by simp)),
    ContinuousLinearMap.mfderiv_eq] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- The coordinates of the chain have injective differential. -/
theorem injective_mfderiv_chainCoord {w : B.Chain} (hw : B.chainMap s w ∈ U) :
    Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s) w) := by
  intro v v' hv
  apply (h.2.2.2.2.2.2.1 w hw).2.2.2
  apply (h.bijective_mfderiv hw).1
  exact (h.chainSection_mfderiv_chainCoord hw v).symm.trans
    ((congrArg chainSection hv).trans (h.chainSection_mfderiv_chainCoord hw v'))

/-- A point of the model `{y₁ = y₂ = 0}` off `ℝ³` is that of exactly one point of the chain. -/
theorem existsUnique_chainMap {x : X} (hx : x ∈ U) (h0 : (Φ x 0).im = 0) (h1 : (Φ x 1).im = 0)
    (h2 : (Φ x 2).im ≠ 0) : ∃! w, B.chainMap s w = x :=
  h.2.2.2.2.2.2.2 x hx (fun hm => h2 ((h.2.2.2.2.1 x hx).1 hm 2)) h0 h1

end IsPointChart

end BraneFamily

end SkeinsOnBranes
