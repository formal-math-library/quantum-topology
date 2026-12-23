/-
The arch with a jump of the curvature is not a smooth relative multicurve.
-/
import Canon.Lemmas.Surface.KinkedArch
import Canon.Surface.SmoothRelMulticurve

/-!
# The arch with a jump of the curvature

## Main results

* `Surface.HalfPlaneArcs.not_isSmoothRelMulticurve_kinkedArch`: the arcs of a smooth relative
  multicurve are smooth, not only continuously differentiable.
-/

open scoped Manifold ContDiff Topology
open Set Skein.SurfaceDiagram

namespace Surface.HalfPlaneArcs

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- The arch with a jump of the curvature is not a smooth relative multicurve, whatever the end
points. -/
theorem not_isSmoothRelMulticurve_kinkedArch (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P (graphOn kinkedArch (-1) 1) := by
  rintro ⟨n, m, c, γ, hc, hγ, -, -, -, hC, -⟩
  have hq : (⟨!₂[2, 0], by simp⟩ : EuclideanHalfSpace 2) ∈ graphOn kinkedArch (-1) 1 :=
    ⟨show (0 : ℝ) ∈ Icc (-1) 1 by simp, show (2 : ℝ) = (1 - 0 ^ 2) * (2 + 0 * |0|) by norm_num⟩
  rw [hC] at hq
  rcases hq with hq | hq
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain ⟨σ, hσ, -, hv, -, -, hr⟩ := (hc i).1
    obtain ⟨t, ht⟩ := hr.symm ▸ hi
    have h0 := mfderivWithin_eq_zero_of_kinkedArch (σ := σ) (t := t) Filter.univ_mem
      (hσ.of_le (by norm_cast)).contMDiffOn (fun u _ => (show σ u ∈ graphOn kinkedArch (-1) 1 from
        hC ▸ Or.inl (mem_iUnion.2 ⟨i, hr ▸ mem_range_self u⟩)).2) (by rw [ht]; rfl)
    rw [mfderivWithin_univ] at h0
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hv t (by rw [h0]; rfl))
  · obtain ⟨j, t, ht, htq⟩ := mem_iUnion.1 hq
    obtain ⟨hsm, hv, -, hbd, -⟩ := hγ j
    have ht' : ¬ (t = 0 ∨ t = 1) := fun h => by
      have := (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 ((hbd t ht).2 h)
      rw [htq] at this
      exact two_ne_zero (α := ℝ) this
    push Not at ht'
    exact hv t ht (mfderivWithin_eq_zero_of_kinkedArch
      (Icc_mem_nhds (ht.1.lt_of_ne' ht'.1) (ht.2.lt_of_ne ht'.2)) (hsm.of_le (by norm_cast))
      (fun u hu => (show γ j u ∈ graphOn kinkedArch (-1) 1 from
        hC ▸ Or.inr (mem_iUnion.2 ⟨j, u, hu, rfl⟩)).2) (by rw [htq]; rfl))

end Surface.HalfPlaneArcs
