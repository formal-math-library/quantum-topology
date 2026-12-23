/-
Two-forms on the product of the line with a three-manifold in different frames.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.MovingPath.FormValue

/-!
# Two-forms in different frames

The values of a two-form at a point depend on the frame at this point only, and the integral of a
product of two-forms depends on the frame over its support only.

## Main results

* `SeibergWitten.MovingPath.PathForm.apply_congr`: the values.
* `SeibergWitten.MovingPath.PathForm.integral_wedge_congr`: the integrals.
-/

open Manifold MeasureTheory Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath.PathForm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)

/-- The values of a two-form depend on the frame at the point only. -/
theorem apply_congr (θ : PathForm M) {p : ℝ × M} (h : ∀ k, e k p.2 = e' k p.2)
    (u v : ℝ × EuclideanSpace ℝ (Fin 3)) : θ.apply he p u v = θ.apply he' p u v := by
  have h1 : he.toBasisAt (mem_univ p.2) = he'.toBasisAt (mem_univ p.2) :=
    Module.Basis.eq_of_apply_eq fun k => by
      rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe, h]
  rw [PathForm.apply, PathForm.apply, h1]

include he he' in
/-- The integral of a product of two-forms depends on the frame over its support only. -/
theorem integral_wedge_congr [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {U : Set M} (hU : IsOpen U) (h : ∀ x ∈ U, ∀ k, e k x = e' k x)
    {τ τ' : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ p : ℝ × M, p.2 ∈ U → τ p = τ' p) {θ : PathForm M} (hs : θ.closedSupport ⊆ univ ×ˢ U) :
    ∫ p : ℝ × M, θ.wedge (.ofForm e τ) p.1 p.2 ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × M, θ.wedge (.ofForm e' τ') p.1 p.2 ∂(volume.prod (frameVolume e')) := by
  have h1 : IsSameOn he he' 0 0 0 0 U := ⟨hU, h, fun y hy => by simp [direction], fun _ _ => rfl⟩
  have h2 {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
      (τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.prod (frameVolume e))
      (s := univ ×ˢ U) (f := fun p : ℝ × M => θ.wedge (.ofForm e τ) p.1 p.2)
        fun p hp => wedge_eq_zero _ fun h => hp (hs h)
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he'
  rw [← h2, ← h2, ← Measure.prod_restrict, ← Measure.prod_restrict, h1.restrict_eq subset_rfl,
    Measure.prod_restrict]
  refine setIntegral_congr_fun (MeasurableSet.univ.prod hU.measurableSet) fun p hp => ?_
  simp only [wedge, ofForm, hτ p hp.2, h p.2 hp.2]

end SeibergWitten.MovingPath.PathForm
