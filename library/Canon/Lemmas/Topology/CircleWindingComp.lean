/-
Windings of composites with planar local homeomorphisms.
-/
import Canon.Lemmas.Topology.CircleMapExtension
import Canon.Lemmas.Topology.PlanarSign

/-!
# Windings under a change of the coordinate of the plane

The winding of a circle valued map around a puncture, composed with a planar map that is
continuous and takes the value at the puncture only there, is multiplied by the local degree
`d = ±1` of that map.

* `Circle.degree_comp_direction_eq`: the loop of a composite through a direction.
* `Circle.exists_winding_comp_eq`: the winding of a composite on all small circles.
-/

open Set Metric Filter Topology
open scoped ComplexConjugate

namespace Circle

/-- A loop of a planar map inside a punctured disc, followed by a circle valued map of the
punctured disc, has as degree the winding of that map times the degree of the direction of the
loop. -/
theorem degree_comp_direction_eq {g : ℂ → Circle} {y : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (closedBall y R \ {y})) {γ : Circle → ℂ} (hγ : Continuous γ)
    (hmem : ∀ u, γ u ∈ closedBall y R \ {y}) {f : C(Circle, Circle)}
    (hf : ∀ u, γ u - y = ‖γ u - y‖ * f u) :
    degree ⟨fun u => g (γ u), hg.comp_continuous hγ hmem⟩ = winding g y R * degree f := by
  have hsph : sphere y R ⊆ closedBall y R \ {y} := fun z hz =>
    ⟨sphere_subset_closedBall hz, ne_of_mem_sphere hz hR.ne'⟩
  rw [winding_eq_degree hR.le (hg.mono hsph), ← degree_comp]
  refine degree_eq_of_homotopic ⟨{
    toFun := fun x => g (y + (((1 - (x.1 : ℝ)) * ‖γ x.2 - y‖ + x.1 * R : ℝ) : ℂ) * f x.2)
    continuous_toFun := hg.comp_continuous (by fun_prop) fun x => ?_
    map_zero_left := fun u => by simp [← hf]
    map_one_left := fun u => by simp }⟩
  obtain ⟨⟨t, ht₀, ht₁⟩, u⟩ := x
  have h1 : ‖γ u - y‖ ≤ R := by rw [← dist_eq_norm]; exact mem_closedBall.1 (hmem u).1
  have h2 : 0 < ‖γ u - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (hmem u).2)
  have h3 : 0 < (1 - t) * ‖γ u - y‖ + t * R := by
    rcases eq_or_lt_of_le ht₀ with h | h
    · simp [← h, h2]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht₁) h2.le) (mul_pos h hR)
  refine ⟨?_, fun h => ?_⟩
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg h3.le]
    nlinarith
  · rw [mem_singleton_iff, add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero] at h
    exact h.elim h3.ne' (Circle.coe_ne_zero _)

/-- The winding of a composite with a planar map of local degree `d = ±1` at `x` is, on all small
circles around `x`, `d` times the winding around the image of `x`. -/
theorem exists_winding_comp_eq {g : ℂ → Circle} {G : ℂ → ℂ} {x : ℂ} {R : ℝ} {d : ℤ} (hR : 0 < R)
    (hg : ContinuousOn g (closedBall (G x) R \ {G x}))
    (hGc : ∀ᶠ z in 𝓝 x, ContinuousAt G z)
    (hd : (d = 1 ∧ IsOrientationPreservingAt G x) ∨
      (d = -1 ∧ IsOrientationPreservingAt (fun z => conj (G z)) x)) :
    ∃ ρ > 0, ∀ r ∈ Ioc (0 : ℝ) ρ, (∀ z ∈ sphere x r, G z ∈ closedBall (G x) R \ {G x}) ∧
      winding (fun z => g (G z)) x r = d * winding g (G x) R := by
  obtain ⟨ε, hε, hdir⟩ : ∃ ε > 0, ∀ r : ℝ, 0 < r → r < ε → (∀ u : Circle, G (x + r * u) ≠ G x) ∧
      ∃ f : C(Circle, Circle),
        (∀ u : Circle, G (x + r * u) - G x = ‖G (x + r * u) - G x‖ * f u) ∧ degree f = d := by
    rcases hd with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> obtain ⟨ε, hε, H⟩ := h.exists_homotopic_id_circle <;>
      refine ⟨ε, hε, fun r hr hrε => ?_⟩ <;> obtain ⟨hne, f, hf, hom⟩ := H r hr hrε
    · exact ⟨hne, f, hf, by rw [degree_eq_of_homotopic hom, degree_id]⟩
    · refine ⟨fun u hu => hne u (by simp only [hu]), invMap.comp f, fun u => ?_,
        by rw [degree_invMap_comp, degree_eq_of_homotopic hom, degree_id]⟩
      have h := congrArg conj (hf u)
      simp only [map_sub, Complex.conj_conj, map_mul, Complex.conj_ofReal] at h
      rw [← map_sub, RCLike.norm_conj, ← Circle.coe_inv_eq_conj] at h
      exact h
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_ball.eventually_iff.1
    (hGc.and (hGc.self_of_nhds.preimage_mem_nhds (closedBall_mem_nhds (G x) hR)))
  refine ⟨min ε δ / 2, half_pos (lt_min hε hδ), fun r hr => ?_⟩
  have hrε : r < ε := by
    have := min_le_left ε δ; linarith [hr.1, hr.2, lt_min hε hδ]
  have hrδ : r < δ := by
    have := min_le_right ε δ; linarith [hr.1, hr.2, lt_min hε hδ]
  obtain ⟨hne, f, hf, hdeg⟩ := hdir r hr.1 hrε
  have hmem : ∀ z ∈ sphere x r, G z ∈ closedBall (G x) R \ {G x} := fun z hz => by
    have hzb : z ∈ ball x δ := by rw [mem_ball]; rwa [mem_sphere.1 hz]
    obtain ⟨u, rfl⟩ : ∃ u : Circle, x + r * u = z := by
      refine ⟨Jordan.dir (z - x), ?_⟩
      have hn : ‖z - x‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.1 hz
      rw [← hn, Jordan.norm_mul_dir (norm_ne_zero_iff.1 (by rw [hn]; exact hr.1.ne')),
        add_sub_cancel]
    exact ⟨(hball hzb).2, hne u⟩
  refine ⟨hmem, ?_⟩
  have hGs : ContinuousOn G (sphere x r) := fun z hz => (hball (by
    rw [mem_ball]; rwa [mem_sphere.1 hz])).1.continuousWithinAt
  rw [winding_eq_degree hr.1.le (g := fun z => g (G z)) (hg.comp hGs hmem), ← hdeg, mul_comm]
  exact degree_comp_direction_eq hR hg
    (hGs.comp_continuous (by fun_prop) fun u => add_mul_mem_sphere hr.1.le u)
    (fun u => hmem _ (add_mul_mem_sphere hr.1.le u)) hf

end Circle
