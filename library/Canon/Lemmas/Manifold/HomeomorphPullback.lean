/-
The manifold structure pulled back along a homeomorphism.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The manifold structure pulled back along a homeomorphism

Let `e : M' ≃ₜ M` be a homeomorphism onto a manifold `M`.  The charts of `M` composed with `e`
are charts of `M'`, and with them `M'` is a manifold of the same class and `e` is a
diffeomorphism.  The tangent spaces of `M'` are those of `M` at the corresponding points, so
that differentiability of a map into `M'` and continuity of a vector field on `M'` can be read on
`M`.

## Main definitions

* `Homeomorph.chartedSpacePullback e`: the charts of `M'`.  Not an instance: it depends on `e`.

## Main results

* `Homeomorph.isManifold_pullback`: with these charts `M'` is a manifold.
* `Homeomorph.hasMFDerivWithinAt_pullback_iff`, `Homeomorph.contMDiffOn_pullback`: a map `f` into
  `M'` has the same derivatives as `e ∘ f`, and it is of class `Cⁿ` when `e ∘ f` is.
* `Homeomorph.continuous_tangent_pullback`: a continuous vector field `u` on `M` gives the
  continuous vector field `x ↦ u (e x)` on `M'`.
-/

open Set Topology
open scoped Manifold

namespace Homeomorph

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  {M' : Type*} [TopologicalSpace M']

/-- The charts of `M'` pulled back from the charts of `M` along a homeomorphism `e : M' ≃ₜ M`:
the charts of `M` composed with `e`. -/
@[reducible] def chartedSpacePullback (e : M' ≃ₜ M) [ChartedSpace H M] : ChartedSpace H M' where
  atlas := (fun c => e.toOpenPartialHomeomorph.trans c) '' atlas H M
  chartAt x := e.toOpenPartialHomeomorph.trans (chartAt H (e x))
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨_, chart_mem_atlas H (e x), rfl⟩

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H)

/-- With the charts pulled back along a homeomorphism onto a manifold of class `Cⁿ`, the source
is a manifold of class `Cⁿ`: the changes of charts are those of the target. -/
theorem isManifold_pullback (e : M' ≃ₜ M) [ChartedSpace H M] (n : WithTop ℕ∞)
    [IsManifold I n M] : @IsManifold 𝕜 _ E _ _ H _ I n M' _ e.chartedSpacePullback := by
  let _ := e.chartedSpacePullback (H := H)
  have : HasGroupoid M' (contDiffGroupoid n I) := by
    constructor
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    refine StructureGroupoid.mem_of_eqOnSource _ (StructureGroupoid.compatible _ hc hc') ?_
    constructor
    · ext z
      simp
    · intro z hz
      simp
  exact IsManifold.mk' I n M'

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners 𝕜 F G) {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- For the charts pulled back along a homeomorphism `e`, a map `f` into the source has the
derivative `L` within a set at a point if and only if `e ∘ f` has. -/
theorem hasMFDerivWithinAt_pullback_iff (e : M' ≃ₜ M) [ChartedSpace H M] {f : N → M'}
    {s : Set N} {y : N} {L : TangentSpace J y →L[𝕜] E} :
    letI := e.chartedSpacePullback (H := H)
    HasMFDerivWithinAt J I f s y L ↔ HasMFDerivWithinAt J I (e ∘ f) s y L := by
  let _ := e.chartedSpacePullback (H := H)
  exact and_congr (e.comp_continuousWithinAt_iff f s y) Iff.rfl

/-- For the charts pulled back along a homeomorphism `e`, a map `f` into the source is of class
`Cⁿ` on a set as soon as `e ∘ f` is. -/
theorem contMDiffOn_pullback (e : M' ≃ₜ M) [ChartedSpace H M] {f : N → M'} {s : Set N}
    {n : WithTop ℕ∞} (h : ContMDiffOn J I n (e ∘ f) s) :
    letI := e.chartedSpacePullback (H := H)
    ContMDiffOn J I n f s := by
  let _ := e.chartedSpacePullback (H := H)
  intro y hy
  have h1 := h y hy
  exact ⟨(e.comp_continuousWithinAt_iff f s y).2 h1.1, h1.2⟩

section Tangent

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (I' : ModelWithCorners ℝ E' H)

/-- For the charts pulled back along a homeomorphism `e`, the coordinates of a tangent vector in
the trivialisation of the tangent bundle at `x₀` are its coordinates, as a tangent vector at the
corresponding point of the target, in the trivialisation at `e x₀`. -/
theorem trivializationAt_pullback_snd (e : M' ≃ₜ M) [ChartedSpace H M] [IsManifold I' 1 M]
    (x₀ x : M') (v : E') :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I' 1
    (trivializationAt E' (TangentSpace I') x₀ (⟨x, v⟩ : TangentBundle I' M')).2 =
      (trivializationAt E' (TangentSpace I') (e x₀) (⟨e x, v⟩ : TangentBundle I' M)).2 := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I' 1
  rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
  have hfun : ((chartAt H x₀).extend I' ∘ ((chartAt H x).extend I').symm) =
      ((chartAt H (e x₀)).extend I' ∘ ((chartAt H (e x)).extend I').symm) := by
    funext z
    show I' ((e.toOpenPartialHomeomorph.trans (chartAt H (e x₀)))
      ((e.toOpenPartialHomeomorph.trans (chartAt H (e x))).symm (I'.symm z))) = _
    simp
  show fderivWithin ℝ _ _ _ v = fderivWithin ℝ _ _ _ v
  rw [hfun]
  rfl

/-- For the charts pulled back along a homeomorphism `e`, a continuous vector field `u` on the
target gives the continuous vector field `x ↦ u (e x)` on the source. -/
theorem continuous_tangent_pullback (e : M' ≃ₜ M) [ChartedSpace H M] [IsManifold I' 1 M]
    {u : ∀ x : M, TangentSpace I' x}
    (hu : Continuous (fun x => (⟨x, u x⟩ : TangentBundle I' M))) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I' 1
    Continuous (fun x : M' => (⟨x, u (e x)⟩ : TangentBundle I' M')) := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I' 1
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have h1 := hu.continuousAt (x := e x₀)
  rw [FiberBundle.continuousAt_totalSpace] at h1
  have h2 := ContinuousAt.comp (f := e) (x := x₀) h1.2 e.continuous.continuousAt
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  exact (trivializationAt_pullback_snd I' e x₀ x (u (e x))).symm

end Tangent

end Homeomorph
