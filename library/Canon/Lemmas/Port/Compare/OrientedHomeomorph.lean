/-
Orientation preserving homeomorphisms of manifolds in the two parts of the library.
-/
import Canon.Lemmas.Port.Compare.LocalDegree
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Lemmas.Port.Notions.Manifold.OrientedHomeomorph
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Manifold.OrientedHomeomorphic

/-!
# Orientation preserving homeomorphisms in the two parts of the library

A homeomorphism that preserves orientation through deformations in charts has, in the sense of the
ported lemmas, local degree one on small spheres.

## Main results

* `Manifold.Orientation.HomeomorphPreserves.portPreserves`
-/

open Metric Filter Set Module
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) 1 M']

/-- A homeomorphism with a deformation in charts to an orientation preserving affine map has
local degree one on small spheres. -/
theorem Orientation.HomeomorphPreserves.portPreserves
    {o : Orientation (𝓡 n) M} {o' : Orientation (𝓡 n) M'} {h : M ≃ₜ M'}
    (hh : o.HomeomorphPreserves o' h) :
    Port.IsTopologicallyOrientationPreserving o.toPort o'.toPort h := by
  refine ⟨h.continuous, fun x hx => ?_⟩
  obtain ⟨A, U, G, hA, hU, -, hUh, hG, hGy⟩ := hh x hx
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (show EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) from A).toContinuousLinearEquiv
  refine ⟨L, ?_, Port.Compare.portPreservingAt_of_preservingAt ?_⟩
  · exact (Port.preservesOrientation_iff_exists_linearEquiv _ _ _).2 ⟨A, fun v => rfl, hA⟩
  set φ := extChartAt (𝓡 n) x
  set ψ := extChartAt (𝓡 n) (h x)
  have hcs : ContinuousAt φ.symm (φ x) := continuousAt_extChartAt_symm x
  have hx0 : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
  have hUp : ∀ᶠ v in 𝓝 (φ x), φ.symm v ∈ U := hcs.preimage_mem_nhds (hx0.symm ▸ hU)
  have hT : ∀ᶠ v in 𝓝 (φ x), v ∈ φ.target :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hT.and hUp)
  have hb : ∀ v ∈ ball (φ x) ε \ {φ x}, v ∈ φ.target ∧ φ.symm v ∈ U :=
    fun v hv => hball (mem_ball.1 hv.1)
  refine isOrientationPreservingAt_of_homotopy ?_ hε
    (fun t v => L.symm (G (φ.symm v, t) - ψ (h x))) ?_ (fun v hv => ?_) (fun v hv => ?_)
    fun t ht v hv => ?_
  · refine L.symm.continuous.continuousAt.comp ?_
    refine ContinuousAt.comp (g := ψ) (x := φ x) ?_ (h.continuous.continuousAt.comp hcs)
    show ContinuousAt ψ (h (φ.symm (φ x)))
    rw [hx0]
    exact continuousAt_extChartAt (h x)
  · refine L.symm.continuous.comp_continuousOn (ContinuousOn.sub ?_ continuousOn_const)
    exact hG.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) => (φ.symm q.2, q.1))
      (((continuousOn_extChartAt_symm x).comp continuousOn_snd
        fun q hq => (hb _ hq.2).1).prodMk continuousOn_fst)
      fun q hq => ⟨(hb _ hq.2).2, hq.1⟩
  · show L.symm (G (φ.symm v, 0) - ψ (h x)) = _
    rw [(hGy _ (hb v hv).2).1, map_sub, hx0]
  · show L.symm (G (φ.symm v, 1) - ψ (h x)) = _
    rw [(hGy _ (hb v hv).2).2.1, φ.right_inv (hb v hv).1]
    exact L.symm_apply_apply _
  · rw [Ne, L.symm.map_eq_zero_iff, sub_eq_zero, (hGy _ (hb v hv).2).2.2 t ht]
    intro e
    exact hv.2 (by rw [mem_singleton_iff, ← e, φ.right_inv (hb v hv).1])

end Manifold

end
