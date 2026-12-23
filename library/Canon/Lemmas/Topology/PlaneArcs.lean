/-
Arcs in the plane do not fill open sets.
-/
import Canon.Lemmas.Topology.CircleMaps
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UnitInterval

/-!
# Arcs in the plane

An arc is the image of a continuous injective map of the unit interval.  This file proves that
an arc in the complex plane contains no round circle, and that two arcs meeting at most in one
point do not cover a neighbourhood of that point.  Both facts come from the intermediate value
theorem on the circle: a continuous real function on the circle is not injective.
-/

open Set Function

namespace PlaneArcs

/-- An arc in the plane contains no round circle of positive radius. -/
theorem not_sphere_subset_range {γ : unitInterval → ℂ} (hγ : Continuous γ) (hi : Injective γ)
    (c : ℂ) {r : ℝ} (hr : 0 < r) : ¬ Metric.sphere c r ⊆ range γ := by
  intro hsub
  let e : unitInterval ≃ₜ range γ := (hγ.isClosedEmbedding hi).isEmbedding.toHomeomorph
  have hmem : ∀ z : Circle, c + (r : ℂ) * (z : ℂ) ∈ range γ := by
    intro z
    refine hsub ?_
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hf : Continuous fun z : Circle =>
      ((e.symm ⟨c + (r : ℂ) * (z : ℂ), hmem z⟩ : unitInterval) : ℝ) :=
    continuous_subtype_val.comp (e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
  refine Circle.not_injective_of_continuous hf fun z w hzw => ?_
  have h1 : e.symm ⟨c + (r : ℂ) * (z : ℂ), hmem z⟩ = e.symm ⟨c + (r : ℂ) * (w : ℂ), hmem w⟩ :=
    Subtype.ext hzw
  have h2 : c + (r : ℂ) * (z : ℂ) = c + (r : ℂ) * (w : ℂ) :=
    congrArg Subtype.val (e.symm.injective h1)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  exact Circle.ext (mul_left_cancel₀ hr' (add_left_cancel h2))

/-- Two arcs in the plane that meet at most in the point `c` do not cover a neighbourhood of
`c`. -/
theorem notMem_interior_union_range {γ₁ γ₂ : unitInterval → ℂ} (h₁ : Continuous γ₁)
    (h₂ : Continuous γ₂) (i₁ : Injective γ₁) (i₂ : Injective γ₂) {c : ℂ}
    (hmeet : ∀ s t, γ₁ s = γ₂ t → γ₁ s = c) : c ∉ interior (range γ₁ ∪ range γ₂) := by
  intro hc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hr : 0 < ε / 2 := by positivity
  have hsph : Metric.sphere c (ε / 2) ⊆ range γ₁ ∪ range γ₂ := by
    intro z hz
    refine hball ?_
    rw [Metric.mem_ball, Metric.mem_sphere.1 hz]
    linarith
  have hconn : IsPreconnected (Metric.sphere c (ε / 2)) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) c (ε / 2)
  have hcl₁ : IsClosed (range γ₁) := (isCompact_range h₁).isClosed
  have hcl₂ : IsClosed (range γ₂) := (isCompact_range h₂).isClosed
  by_cases hne₁ : (Metric.sphere c (ε / 2) ∩ range γ₁).Nonempty
  · by_cases hne₂ : (Metric.sphere c (ε / 2) ∩ range γ₂).Nonempty
    · obtain ⟨z, hz, ⟨s, hs⟩, ⟨t, ht⟩⟩ :=
        isPreconnected_closed_iff.1 hconn _ _ hcl₁ hcl₂ hsph hne₁ hne₂
      have hzc : z = c := by rw [← hs]; exact hmeet s t (hs.trans ht.symm)
      rw [hzc, Metric.mem_sphere, dist_self] at hz
      linarith
    · exact not_sphere_subset_range h₁ i₁ c hr fun z hz =>
        (hsph hz).resolve_right fun h => hne₂ ⟨z, hz, h⟩
  · exact not_sphere_subset_range h₂ i₂ c hr fun z hz =>
      (hsph hz).resolve_left fun h => hne₁ ⟨z, hz, h⟩

end PlaneArcs
