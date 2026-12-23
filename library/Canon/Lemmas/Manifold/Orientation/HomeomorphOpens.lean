/-
Restricting an orientation-preserving homeomorphism to open subsets.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.OrientedHomeomorphic

/-!
# Orientation-preserving homeomorphisms and open subsets

## Main results

* `Manifold.Orientation.HomeomorphPreserves.restrictOpens`: if a homeomorphism preserves
  orientation, then so does any homeomorphism it induces from one open subset to another.
-/

open Set Topology TopologicalSpace
open scoped Manifold

namespace Manifold.Orientation

-- The source manifold `X`, modelled on `V₁` through `J₁`.
variable {V₁ : Type*} [NormedAddCommGroup V₁]
  [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
variable {B₁ : Type*} [TopologicalSpace B₁]
variable {J₁ : ModelWithCorners ℝ V₁ B₁} {X : Type*}
  [TopologicalSpace X] [ChartedSpace B₁ X]
  [IsManifold J₁ 1 X]

-- The target manifold `Y`, modelled on `V₂` through `J₂`.
variable {V₂ : Type*} [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂]
variable {B₂ : Type*} [TopologicalSpace B₂]
variable {J₂ : ModelWithCorners ℝ V₂ B₂} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace B₂ Y]
  [IsManifold J₂ 1 Y]

/-- Let `f` be an orientation-preserving homeomorphism, and let `k` be a homeomorphism between
open subsets that agrees with `f`. Then `k` preserves the restricted orientations. -/
theorem HomeomorphPreserves.restrictOpens
    {μ : Orientation J₁ X} {ν : Orientation J₂ Y} {f : X ≃ₜ Y}
    (hf : μ.HomeomorphPreserves ν f)
    {U : Opens X} {V : Opens Y} {k : U ≃ₜ V}
    (agree : ∀ p, (k p : Y) = f p) :
    (μ.restrictOpens U).HomeomorphPreserves
      (ν.restrictOpens V) k := by
  intro x hx
  -- A point of an open subset lies in the restricted chart once it lies in the ambient one.
  have sourceS : ∀ y : U, (y : X) ∈ (extChartAt J₁ (x : X)).source →
      y ∈ (extChartAt J₁ x).source := by
    intro y hy
    rw [extChartAt_source] at hy ⊢
    exact ((chartAt B₁ x.1).subtypeRestr_source ⟨x⟩).symm.subset hy
  have sourceT : ∀ z : V, (z : Y) ∈ (extChartAt J₂ (k x : Y)).source →
      z ∈ (extChartAt J₂ (k x)).source := by
    intro z hz
    rw [extChartAt_source] at hz ⊢
    exact ((chartAt B₂ (k x).1).subtypeRestr_source ⟨k x⟩).symm.subset hz
  -- Pull the data that `f` provides at `x` back along the inclusion of `U`.
  have ambient := hf x (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.1 hx)
  rw [← agree x] at ambient
  obtain ⟨A, W, G, hA, hW, hsrc, hmaps, hcont, hpt⟩ := ambient
  refine ⟨A, Subtype.val ⁻¹' W, fun p => G (p.1, p.2), hA,
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW,
    fun y hyW => sourceS y (hsrc hyW), fun y hyW => sourceT (k y) ?_,
    hcont.comp (by fun_prop) fun p hp => ⟨hp.1, hp.2⟩, fun y hyW => ?_⟩
  · rw [agree y]
    exact hmaps hyW
  · obtain ⟨start, avoid, fibre⟩ := hpt y hyW
    rw [← agree] at start
    refine ⟨start, avoid, ?_⟩
    intro t ht
    exact (fibre t ht).trans Subtype.ext_iff.symm

end Manifold.Orientation
