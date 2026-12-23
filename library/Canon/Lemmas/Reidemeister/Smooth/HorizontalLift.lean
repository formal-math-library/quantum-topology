/-
The horizontal plane in 3-space, and generic parameters near a point.
-/
import Canon.Lemmas.Reidemeister.Smooth.MultiJet

/-!
# The horizontal plane in 3-space, and generic parameters near a point

* `Reidemeister.Smooth.horizLift`: the plane as the horizontal plane of 3-space.
* `Reidemeister.Smooth.exists_and_of_eventually_of_ae`: parameters with a property near a point and
  one that holds almost everywhere.
-/

open scoped Topology
open MeasureTheory
noncomputable section

namespace Reidemeister.Smooth

/-- The inclusion of the plane in 3-space as the horizontal plane of height zero, the linear map
`(x, y) ↦ (x, y, 0)`. -/
def horizLift : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1, 0]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp }

variable {ι : Type*}

/-- The field with zero coefficients vanishes. -/
theorem pertField_zero (S D : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : pertField S D 0 x = 0 := by
  have h := pertField_smul S D 0 0 x
  rwa [zero_smul, zero_smul] at h

/-- A property which holds near a point and a property which holds almost everywhere, for a
measure which is positive on open sets, hold together at some point. -/
theorem exists_and_of_eventually_of_ae {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {Q R : X → Prop} (x : X) (hQ : ∀ᶠ p in 𝓝 x, Q p)
    (hR : ∀ᵐ p ∂μ, R p) : ∃ p, Q p ∧ R p := by
  obtain ⟨V, hVQ, hVo, hxV⟩ := mem_nhds_iff.1 hQ
  obtain ⟨p, hpR, hpV⟩ := (Measure.dense_of_ae hR).exists_mem_open hVo ⟨x, hxV⟩
  exact ⟨p, hVQ hpV, hpR⟩

end Reidemeister.Smooth
