/-
Maps into the half-space written in its coordinates.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Maps into the half-space written in coordinates

A map `p` into Euclidean space whose coordinate of index `0` is nonnegative gives the map
`(𝓡∂ n).symm ∘ p` into the half-space, as a manifold over itself.  It is as smooth as `p`, it
has the same differential, and it meets the boundary where that coordinate vanishes.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {p : A → EuclideanSpace ℝ (Fin n)} {s : Set A}

/-- A point is in the range of the model exactly when its coordinate `0` is nonnegative. -/
theorem mem_range_model {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ range (𝓡∂ n) ↔ 0 ≤ y 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- The coordinates of the point with given coordinates. -/
theorem val_symm {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y 0) :
    ((𝓡∂ n).symm y).1 = y :=
  (𝓡∂ n).right_inv (mem_range_model.2 hy)

/-- A point of the half-space is a boundary point exactly when its coordinate `0` vanishes. -/
theorem mem_boundary_iff {z : EuclideanHalfSpace n} :
    z ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n) ↔ z.1 0 = 0 := by
  change (𝓡∂ n).IsBoundaryPoint z ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace,
    extChartAt_coe, chartAt_self_eq]
  exact eq_comm

/-- A point of the half-space is an interior point exactly when its coordinate `0` is positive. -/
theorem mem_interior_iff {z : EuclideanHalfSpace n} :
    z ∈ (𝓡∂ n).interior (EuclideanHalfSpace n) ↔ 0 < z.1 0 := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_iff]
  exact ⟨fun h => lt_of_le_of_ne z.2 (Ne.symm h), fun h => h.ne'⟩

/-- A smooth map with values in the range of the model gives a smooth map to the half-space. -/
theorem contMDiffOn_symm_comp {m : ℕ∞ω}
    (hp : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m p s) (h0 : ∀ x ∈ s, 0 ≤ p x 0) :
    ContMDiffOn I (𝓡∂ n) m ((𝓡∂ n).symm ∘ p) s :=
  ((𝓡∂ n).contMDiffOn_symm).comp hp fun x hx => mem_range_model.2 (h0 x hx)

/-- A smooth map with values in the range of the model gives a smooth map to the half-space. -/
theorem contMDiff_symm_comp {m : ℕ∞ω} (hp : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m p)
    (h0 : ∀ x, 0 ≤ p x 0) : ContMDiff I (𝓡∂ n) m ((𝓡∂ n).symm ∘ p) :=
  contMDiffOn_univ.1 (contMDiffOn_symm_comp hp.contMDiffOn fun x _ => h0 x)

/-- The inverse of the model of the half-space has the identity as its differential. -/
theorem hasMFDerivWithinAt_symm {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y 0) :
    HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) (𝓡∂ n).symm (range (𝓡∂ n)) y
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨(𝓡∂ n).continuousWithinAt_symm, ?_⟩
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, extChartAt_self_apply, preimage_id_eq, id_eq, Function.comp_id,
    modelWithCornersSelf_coe, range_id, inter_univ]
  refine (hasFDerivWithinAt_id y _).congr' (fun z hz => ?_) (mem_range_model.2 hy)
  simp only [Function.comp_apply, extChartAt_coe, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    id_eq]
  exact (𝓡∂ n).right_inv hz

/-- The map to the half-space has the differential of the map of coordinates. -/
theorem hasMFDerivWithinAt_symm_comp {x : A} {p' : E →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hp : HasMFDerivWithinAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p s x p')
    (hx : 0 ≤ p x 0) (h0 : ∀ y ∈ s, 0 ≤ p y 0) :
    HasMFDerivWithinAt I (𝓡∂ n) ((𝓡∂ n).symm ∘ p) s x p' := by
  have h := (hasMFDerivWithinAt_symm hx).comp x hp fun y hy => mem_range_model.2 (h0 y hy)
  exact h


section Disc

/-- The closed unit disc has unique differentials. -/
theorem uniqueMDiffWithinAt_closedDisc {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    UniqueMDiffWithinAt (𝓡 2) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) x :=
  (uniqueDiffOn_convex (convex_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩) x hx).uniqueMDiffWithinAt

/-- The product of the closed unit disc and the plane has unique differentials. -/
theorem uniqueMDiffWithinAt_closedDisc_prod {x v : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    UniqueMDiffWithinAt ((𝓡 2).prod (𝓡 2))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ univ) (x, v) :=
  UniqueMDiffWithinAt.prod (uniqueMDiffWithinAt_closedDisc hx) (uniqueMDiffWithinAt_univ _)

/-- The differential within the disc of a disc given in coordinates is the derivative of the
coordinates. -/
theorem mfderivWithin_closedDisc {q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n)}
    {q' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (hq : HasFDerivAt q q' x)
    (h0 : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ q y 0) :
    mfderivWithin (𝓡 2) (𝓡∂ n) ((𝓡∂ n).symm ∘ q) (Metric.closedBall 0 1) x = q' :=
  (hasMFDerivWithinAt_symm_comp hq.hasFDerivWithinAt.hasMFDerivWithinAt (h0 x hx) h0).mfderivWithin
    (uniqueMDiffWithinAt_closedDisc hx)

end Disc

end Manifold.HalfSpace

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n]

/-- An injective map of coordinates gives an injective map to the half-space. -/
theorem injOn_symm_comp {A : Type*} {p : A → EuclideanSpace ℝ (Fin n)} {s : Set A}
    (hp : InjOn p s) (h0 : ∀ x ∈ s, 0 ≤ p x 0) : InjOn ((𝓡∂ n).symm ∘ p) s := fun x hx y hy h =>
  hp hx hy (((val_symm (h0 x hx)).symm.trans (congrArg Subtype.val h)).trans (val_symm (h0 y hy)))

/-- An injective map of coordinates gives a map with at most one preimage of each point. -/
theorem encard_fiber_symm_comp_le {A : Type*} {p : A → EuclideanSpace ℝ (Fin n)} {s : Set A}
    (hp : InjOn p s) (h0 : ∀ x ∈ s, 0 ≤ p x 0) (q : EuclideanHalfSpace n) :
    (s ∩ ((𝓡∂ n).symm ∘ p) ⁻¹' {q}).encard ≤ 1 :=
  Set.encard_le_one_iff_subsingleton.2 fun _ ha _ hb =>
    injOn_symm_comp hp h0 ha.1 hb.1 (ha.2.trans hb.2.symm)

end Manifold.HalfSpace
