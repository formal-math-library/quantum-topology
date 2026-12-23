/-
The core of an antipodal quotient of the cylinder.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ProjectiveCap

/-!
# The core of an antipodal quotient of the cylinder

* `Riemannian.Surgery.IsCylinderMap.exists_injOn_shell_of_antipodal`: after a dilation a cylinder
  map with antipodal fibres is injective on any given shell, and the image of the middle sphere
  bounds a compact connected core with interior.
-/

open Bundle Set Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

/-- **The core.** Let the fibres of a cylinder map `ρ` be the pairs `x, -(c / |x|²) x`.  For every
`L` a dilation `ρ'` of `ρ` is a cylinder map, injective on the shell of width `L`, and the image of
its middle sphere contains the frontier of a compact connected set with interior. -/
theorem IsCylinderMap.exists_injOn_shell_of_antipodal {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {Q c : ℝ} {ρ : Space 3 → M} (h : IsCylinderMap g Q ρ) (hc : 0 < c)
    (hfib : ∀ x ≠ 0, ∀ y ≠ 0, ρ x = ρ y ↔ y = x ∨ y = -((c / ‖x‖ ^ 2) • x)) (L : ℝ) :
    ∃ ρ' : Space 3 → M, IsCylinderMap g Q ρ' ∧ InjOn ρ' (shell 3 L) ∧
      ∃ D, IsCompact D ∧ IsPreconnected D ∧ (interior D).Nonempty ∧
        frontier D ⊆ ρ' '' sphere 0 1 := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  set a := √c * (Real.exp L + 1)
  have ha : √c < a := lt_mul_of_one_lt_right hs (lt_add_of_pos_left 1 (Real.exp_pos L))
  have ha0 : 0 < a := hs.trans ha
  let σ : Space 3 → Space 3 := fun x => a • x
  have hnorm : ∀ x, ‖σ x‖ = a * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg ha0.le]
  refine ⟨ρ ∘ σ, h.comp fun x hx => Neck.isCylinderIsometryAt_dilation ha0.ne'
    (LinearIsometryEquiv.refl ℝ (Space 3)) hx, ?_, ρ '' {y | √c ≤ ‖y‖ ∧ ‖y‖ ≤ a},
    h.isCompact_image_annulus hc, ?_, ?_, ?_⟩
  · have hout : ∀ z ∈ shell 3 L, √c < ‖σ z‖ := fun z hz => by
      rw [hnorm]
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hz.1.le ha0.le)
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos L)]
      exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ one_pos) hs
    exact fun x hx y hy hxy =>
      smul_right_injective (Space 3) ha0.ne' (injOn_outer hc hfib (hout x hx) (hout y hy) hxy)
  · have : PreconnectedSpace (sphere (0 : Space 3) 1) := Subtype.preconnectedSpace <|
      isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1
    have heq : {y : Space 3 | √c ≤ ‖y‖ ∧ ‖y‖ ≤ a} =
        (fun p : sphere (0 : Space 3) 1 × ℝ => p.2 • (p.1 : Space 3)) '' (univ ×ˢ Icc (√c) a) := by
      ext y
      constructor
      · intro hy
        have hy0 : ‖y‖ ≠ 0 := (hs.trans_le hy.1).ne'
        exact ⟨(⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0])⟩, ‖y‖), ⟨trivial, hy⟩,
          smul_inv_smul₀ hy0 y⟩
      · rintro ⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩
        show √c ≤ ‖t • (θ : Space 3)‖ ∧ ‖t • (θ : Space 3)‖ ≤ a
        rw [norm_smul, mem_sphere_zero_iff_norm.1 θ.2, mul_one,
          Real.norm_of_nonneg (hs.le.trans ht.1)]
        exact ht
    refine IsPreconnected.image ?_ ρ fun y hy => (h.contMDiffAt y (norm_pos_iff.1
      (hs.trans_le hy.1))).continuousAt.continuousWithinAt
    rw [heq]
    exact (isPreconnected_univ.prod isPreconnected_Icc).image _
      (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).continuousOn
  · obtain ⟨u, hu⟩ := exists_norm_eq (Space 3) hs.le
    exact ⟨ρ u, h.mem_interior_image hc hfib ha hu.ge (hu.trans_lt ha)⟩
  · rintro _ ⟨hcl, hint⟩
    rw [(h.isCompact_image_annulus hc).isClosed.closure_eq] at hcl
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hcl
    obtain hlt | hxa := hx2.lt_or_eq
    · exact absurd (h.mem_interior_image hc hfib ha hx1 hlt) hint
    · exact ⟨a⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ha0.le, hxa, inv_mul_cancel₀ ha0.ne']),
        congrArg ρ (smul_inv_smul₀ ha0.ne' x)⟩

end Riemannian.Surgery

end
