/-
The Pontryagin form of an isometrically immersed manifold.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.TopDensity
import Canon.Lemmas.Manifold.SignatureFormula.FramePontryagin
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Idempotent

/-!
# Isometrically immersed manifolds

A Riemannian manifold is immersed isometrically in a Euclidean space.  The positive orthonormal
frames of its charts are frames of immersed open sets, and the orthogonal projections onto the
tangent spaces are tangent data.  In dimension four the Pontryagin form of these data is the wedge
square of the curvature divided by `8 π²`, times the volume.

## Main definitions

* `Supplements.IsIsometricImmersion`: the immersions considered.
* `Supplements.IsIsometricImmersion.tangentData`: the tangent data.

## Main results

* `Supplements.IsIsometricImmersion.isImmersedFrame`.
* `Supplements.IsIsometricImmersion.topDensity_eq`.
-/

open Set AngularForm Module
open FurtherNotions.WeightFiltration (modelDeriv contDiffOn_comp_extChartAt_symm
  fderiv_comp_extChartAt_symm)
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Supplements

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The change of coordinates of tangent vectors from a chart to the one at the point. -/
def coordChangeEquiv {c x : M} (hx : x ∈ (extChartAt (𝓡 n) c).source) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.equivOfInverse (tangentCoordChange (𝓡 n) c x x)
    (tangentCoordChange (𝓡 n) x c x)
    (fun _ => (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans
      (tangentCoordChange_self hx))
    (fun _ => (tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source x)))

/-- A smooth map to a Euclidean space which induces the metric. -/
structure IsIsometricImmersion (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) (f : M → F) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f
  /-- Its differential is isometric. -/
  inner_eq : ∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)),
    ⟪modelDeriv f x u, modelDeriv f x v⟫ = g.inner x u v

namespace IsIsometricImmersion

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {f : M → F} (h : IsIsometricImmersion g f)
include h

/-- **The frames of the charts are frames of immersed open sets.** -/
theorem isImmersedFrame [NeZero n] (o : Manifold.Orientation (𝓡 n) M) (c : M) :
    IsImmersedFrame (f ∘ (extChartAt (𝓡 n) c).symm) (Manifold.positiveFrameInChart g o c)
      (extChartAt (𝓡 n) c).target where
  isOpen := isOpen_extChartAt_target c
  contDiffOn_map := contDiffOn_comp_extChartAt_symm h.contMDiff c
  contDiffOn_frame := Manifold.contDiffOn_positiveFrameInChart c
  inner_apply z hz u v := by
    have hx := (extChartAt (𝓡 n) c).map_target hz
    have hL := Manifold.positiveFrameMap_eq (g := g) (o := o) hx
    rw [(extChartAt (𝓡 n) c).right_inv hz] at hL
    rw [fderiv_comp_extChartAt_symm h.contMDiff c hz, fderiv_comp_extChartAt_symm h.contMDiff c hz,
      h.inner_eq, ← (Manifold.isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx).inner_apply,
      hL]
    rfl

/-- The differential read in a chart. -/
theorem fderiv_eq_comp {c x : M} (hx : x ∈ (extChartAt (𝓡 n) c).source) :
    fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) (extChartAt (𝓡 n) c x) =
      (modelDeriv f x).comp (tangentCoordChange (𝓡 n) c x x) :=
  ContinuousLinearMap.ext fun v => by
    rw [fderiv_comp_extChartAt_symm h.contMDiff c ((extChartAt (𝓡 n) c).map_source hx),
      (extChartAt (𝓡 n) c).left_inv hx]
    rfl

/-- The differential read in a chart is smooth. -/
theorem contMDiffAt_fderiv (c : M) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] F) ∞
      (fun x => fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) (extChartAt (𝓡 n) c x)) c :=
  (((contDiffOn_comp_extChartAt_symm h.contMDiff c).fderiv_of_isOpen (m := ∞)
    (isOpen_extChartAt_target c) (by simp)).contDiffAt ((isOpen_extChartAt_target c).mem_nhds
      (mem_extChartAt_target c))).contMDiffAt.comp c contMDiffAt_extChartAt

variable [FiniteDimensional ℝ F]

/-- The differential is injective. -/
theorem modelDeriv_mem_immersive (x : M) : modelDeriv (n := n) f x ∈ immersive :=
  mem_immersive_of_injective <| (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h0
    have hp := g.pos x v h0
    rw [← h.inner_eq x v v, hv, inner_zero_left] at hp
    exact lt_irrefl _ hp

/-- The orthogonal projection read in a chart. -/
theorem leftInv_fderiv {c x : M} (hx : x ∈ (extChartAt (𝓡 n) c).source) :
    leftInv (fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) (extChartAt (𝓡 n) c x)) =
      (tangentCoordChange (𝓡 n) x c x).comp (leftInv (modelDeriv f x)) := by
  rw [h.fderiv_eq_comp hx]
  exact leftInv_comp (h.modelDeriv_mem_immersive x) (coordChangeEquiv hx)

/-- **The tangent data of an isometric immersion**: the differential and the orthogonal projection
onto its image. -/
def tangentData : Manifold.TangentData (𝓡 n) M F where
  incl := modelDeriv f
  proj x := leftInv (modelDeriv f x)
  proj_incl x v := leftInv_apply_self (h.modelDeriv_mem_immersive x) v
  smooth_incl c := (h.contMDiffAt_fderiv c).congr_of_eventuallyEq <| by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) c] with x hx
    exact (h.fderiv_eq_comp hx).symm
  smooth_proj c := by
    have hi : fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) (extChartAt (𝓡 n) c c) ∈ immersive :=
      mem_immersive_of_injective <| by
        rw [h.fderiv_eq_comp (mem_extChartAt_source c)]
        exact (injective_of_mem_immersive (h.modelDeriv_mem_immersive c)).comp
          (coordChangeEquiv (mem_extChartAt_source c)).injective
    refine (((contDiffOn_leftInv.contDiffAt (isOpen_immersive.mem_nhds hi)).contMDiffAt).comp c
      (h.contMDiffAt_fderiv c)).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) c] with x hx
    exact (h.leftInv_fderiv hx).symm

/-- The projection at a point, in the coordinates of a chart. -/
theorem projector_eq {c : M} {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    h.tangentData.projector ((extChartAt (𝓡 n) c).symm z) =
      rangeProj (fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) z) := by
  have hx := (extChartAt (𝓡 n) c).map_target hz
  have e := h.fderiv_eq_comp hx
  rw [(extChartAt (𝓡 n) c).right_inv hz] at e
  rw [e]
  exact (rangeProj_comp (h.modelDeriv_mem_immersive _) (coordChangeEquiv hx)).symm

end IsIsometricImmersion

section Four

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [FiniteDimensional ℝ F]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)} {f : M → F}

/-- The frame data of forms in the chart at `c` of an immersed manifold. -/
def chartFormFrame (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)) (o : Manifold.Orientation (𝓡 4) M) (f : M → F) (c : M) :
    Riemannian.Weitzenbock.DiracFrame (Fin 4) (EuclideanSpace ℝ (Fin 4)) (FormCoeff.Coeff 4) :=
  formFrame (f ∘ (extChartAt (𝓡 4) c).symm) (Manifold.positiveFrameInChart g o c)
    (extChartAt (𝓡 4) c).target

/-- **The density of the Pontryagin form** is the wedge square of the curvature divided by
`8 π²`. -/
theorem IsIsometricImmersion.topDensity_eq (h : IsIsometricImmersion g f)
    (o : Manifold.Orientation (𝓡 4) M) {c : M} {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ (extChartAt (𝓡 4) c).target) :
    Manifold.topDensity g o h.tangentData.form ((extChartAt (𝓡 4) c).symm z) =
      (8 * Real.pi ^ 2)⁻¹ *
        CliffordFour.curvatureWedge fun a b d e => (chartFormFrame g o f c).riemann a b d e z := by
  set x := (extChartAt (𝓡 4) c).symm z with hxd
  have hx : x ∈ (extChartAt (𝓡 4) c).source := (extChartAt (𝓡 4) c).map_target hz
  have hP := h.tangentData.contMDiff_projector
  have hev : h.tangentData.projector ∘ (extChartAt (𝓡 4) c).symm =ᶠ[𝓝 z]
      fun y => rangeProj (fderiv ℝ (f ∘ (extChartAt (𝓡 4) c).symm) y) :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target c).mem_nhds hz)
      fun y hy => h.projector_eq hy
  have hd : ∀ i, (show F →L[ℝ] F from mfderiv (𝓡 4) 𝓘(ℝ, F →L[ℝ] F) h.tangentData.projector x
      (Manifold.positiveFrameMap g o c x (FormCoeff.stdBasis 4 i))) =
        fderiv ℝ (fun y => rangeProj (fderiv ℝ (f ∘ (extChartAt (𝓡 4) c).symm) y)) z
          (Manifold.positiveFrameInChart g o c z (FormCoeff.stdBasis 4 i)) := fun i => by
    rw [← hev.fderiv_eq, fderiv_comp_extChartAt_symm hP c hz, Manifold.positiveFrameMap_eq hx,
      (extChartAt (𝓡 4) c).right_inv hz, Manifold.mfderiv_apply_eq_fderivWithin
        (hP.mdifferentiableAt (by simp)), ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  rw [← (Manifold.isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx).apply_eq_topDensity]
  show -(1 / (8 * Real.pi ^ 2)) * Manifold.idemForm (Manifold.clmTrace F)
    (h.tangentData.projector x) (fun i => show F →L[ℝ] F from mfderiv (𝓡 4) 𝓘(ℝ, F →L[ℝ] F)
      h.tangentData.projector x (Manifold.positiveFrameMap g o c x (FormCoeff.stdBasis 4 i))) = _
  rw [funext hd, h.projector_eq hz, (h.isImmersedFrame o c).idemForm_eq hz, chartFormFrame]
  ring

end Four

end Supplements
