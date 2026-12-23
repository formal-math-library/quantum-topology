import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

universe u w

open Topology TopologicalSpace

namespace CanonModels.CircleCGGroup

/-- If `G` is a k-space and the shearing map `(g, h) ↦ (g, gh)` is a homeomorphism of `G × G`
with the k-ification of the product topology, then inversion `g ↦ g⁻¹` is continuous. -/
theorem continuous_inv_of_isHomeomorph_shear {G : Type w} [Group G] [TopologicalSpace G]
    [UCompactlyGeneratedSpace.{u} G]
    (h : @IsHomeomorph (G × G) (G × G) (compactlyGenerated.{u} (G × G))
      (compactlyGenerated.{u} (G × G)) fun p => (p.1, p.1 * p.2)) :
    Continuous fun g : G => g⁻¹ := by
  have hF : Continuous[_, compactlyGenerated.{u} (G × G)]
      (fun x : (Σ i : (K : CompHaus.{u}) × C(K, G × G), i.1) => x.1.2 x.2) :=
    continuous_coinduced_rng
  have hi : Continuous[_, compactlyGenerated.{u} (G × G)] fun g : G => (g, (1 : G)) := by
    refine continuous_from_uCompactlyGeneratedSpace (tY := compactlyGenerated.{u} (G × G)) _
      fun S g => ?_
    have hσ : Continuous (@Sigma.mk ((K : CompHaus.{u}) × C(K, G × G)) (fun i => (i.1 : Type u))
        ⟨S, g.prodMk (ContinuousMap.const S 1)⟩) :=
      continuous_sigmaMk
    let _ : TopologicalSpace (G × G) := compactlyGenerated.{u} (G × G)
    exact hF.comp hσ
  have hs : Continuous[compactlyGenerated.{u} (G × G), _] (Prod.snd : G × G → G) :=
    continuous_from_compactlyGenerated _ fun _ g => continuous_snd.comp g.continuous
  let _ : TopologicalSpace (G × G) := compactlyGenerated.{u} (G × G)
  let e := h.homeomorph
  have he : ∀ g : G, e (g, g⁻¹) = (g, 1) := fun g => by
    change (g, g * g⁻¹) = (g, 1)
    rw [mul_inv_cancel]
  have hfun : (fun g : G => g⁻¹) = Prod.snd ∘ e.symm ∘ fun g => (g, 1) := by
    funext g
    change g⁻¹ = (e.symm (g, 1)).2
    rw [← he g, Homeomorph.symm_apply_apply]
  rw [hfun]
  exact hs.comp (e.symm.continuous.comp hi)

/-- Every complex number of norm one is a point of the circle group. -/
theorem exists_circle_coe_eq (c : ℂ) (hc : ‖c‖ = 1) : ∃ z : Circle, (z : ℂ) = c :=
  ⟨⟨c, show c ∈ Metric.sphere (0 : ℂ) 1 from mem_sphere_zero_iff_norm.2 hc⟩, rfl⟩

/-- The point `1` of the circle group is not an open subset of the circle. -/
theorem not_isOpen_singleton_one : ¬ IsOpen ({1} : Set Circle) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (h.preimage Circle.exp.continuous) 0
    (by simp [Circle.exp_zero])
  set t : ℝ := min (ε / 2) 1
  have ht0 : 0 < t := lt_min (half_pos hε) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hmem : Circle.exp t = 1 :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε)
  have hre := congrArg (fun z : Circle => (z : ℂ).re) hmem
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Circle.coe_one, Complex.one_re] at hre
  have hpi : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 hre
  linarith

end CanonModels.CircleCGGroup
