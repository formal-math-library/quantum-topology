/-
The gradient of a pseudo-holomorphic map on an annulus of small energy.
-/
import Canon.Lemmas.FloerAnalysis.REG.Removal.GradientDecay

/-!
# The gradient on a neck

A neck is an annulus, or half annulus at an edge, on which a solution carries little energy.  On
its interior part the gradient is small compared with the inverse of the distance from the centre,
uniformly in the structures of a family, the solutions, the centres and the two radii.

## Main results

* `Symplectic.GromovCompactness.exists_gradient_le_of_small_neck`: the bound.
-/

open Set Metric MeasureTheory
open scoped Manifold ContDiff Topology
open FloerAnalysis

namespace Symplectic.GromovCompactness

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **The gradient on a neck.**  In a compact target, for every `η > 0` there is an energy `q` such
that a solution with energy below `q` on the part of the strip at distance between `r` and `R ≤ 1`
from `z₀` has gradient at most `η` divided by the distance from `z₀`, at distances between `2 r`
and `R / 2`. -/
theorem exists_gradient_le_of_small_neck [FiniteDimensional ℝ E] [CompactSpace X]
    (hT : IsStripTarget (E := E) T₀ T₁ e) (hJ : IsStructureFamily T₀ T₁ J) {η : ℝ} (hη : 0 < η) :
    ∃ q > 0, ∀ (i : ι) (D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X), IsStripSolution T₀ T₁ (J i) D v →
      ∀ (z₀ : ℝ × ℝ) (r R : ℝ), 0 < r → R ≤ 1 → closedBall z₀ R \ ball z₀ r ⊆ D →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ (closedBall z₀ R \ ball z₀ r),
          ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) < ENNReal.ofReal q →
        ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), 2 * r ≤ dist w z₀ → 2 * dist w z₀ ≤ R →
          dist w z₀ * ‖fderivWithin ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) w‖ ≤ η := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ
  have hsc : Convex ℝ S := (convex_Icc _ _).prod convex_univ
  have hSc : IsClosed S := isClosed_Icc.prod isClosed_univ
  -- the estimate for all solutions of all the structures at once
  obtain ⟨ρ₀, -, hder⟩ := exists_scaled_deriv_bound_center
    (ι := {a : ι × Set (ℝ × ℝ) × (ℝ × ℝ → X) // IsStripSolution T₀ T₁ (J a.1) a.2.1 a.2.2})
    (v := fun a => a.1.2.2) (D := fun a => a.1.2.1) hT (hJ.comp fun a => a.1.1)
    (fun a => a.2) isCompact_univ fun _ _ _ => mem_univ _
  obtain ⟨C₂, hC₂⟩ := hder 2
  set m := max ρ₀ 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm0 : 0 < m := one_pos.trans_le hm1
  set L := 4 * (C₂ * m ^ 2)
  have hq := gradientQuantum_pos L
  set q := min (gradientQuantum L) ((η / 4) ^ 4 / (4 * (8 * |L| + 16) ^ 2)) with hqdef
  have hq0 : 0 < q := lt_min hq (by positivity)
  refine ⟨q, hq0, fun i D v hv z₀ r R hr hR hRD hE w hw hwr hwR => ?_⟩
  have he : ContDiffOn ℝ ∞ (e ∘ v) (S ∩ D) := hv.contDiffOn_embedding hT.contMDiff
  set ρ : ℝ × ℝ → ℝ := fun w => ‖fderivWithin ℝ (e ∘ v) S w‖
  have hlip : IsScaleLipschitz S D L 1 ρ := by
    refine isScaleLipschitz_of_norm_iteratedFDerivWithin_two_le hsc hSu hv.isOpen
      (he.of_le (WithTop.coe_le_coe.2 le_top)) le_rfl fun w hw M hM hwD hgr => ?_
    have hM0 : 0 < M := one_pos.trans_le hM
    have hsub : closedBall w (ρ₀ / (m * M)) ⊆ closedBall w (1 / M) := by
      refine closedBall_subset_closedBall ?_
      rw [div_mul_eq_div_div]
      refine div_le_div_of_nonneg_right ?_ hM0.le
      rw [div_le_one hm0]
      exact le_max_left _ _
    have := hC₂ ⟨(i, D, v), hv⟩ w hw (m * M) (one_le_mul_of_one_le_of_one_le hm1 hM)
      (hsub.trans hwD)
      fun p hp => (hgr p ⟨hp.1, hsub hp.2⟩).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM0.le hm1) two_pos.le)
    rw [mul_pow, ← mul_assoc] at this
    exact this
  set D' := closedBall z₀ R \ ball z₀ r
  have hlip' : IsScaleLipschitz S D' L 1 ρ := fun w hw s hs hs1 hwD =>
    hlip w hw s hs hs1 (hwD.trans hRD)
  have hcont : ContinuousOn ρ (S ∩ D') :=
    (continuousOn_norm_fderivWithin_inter hSu hv.isOpen
      (he.of_le (WithTop.coe_le_coe.2 le_top))).mono (inter_subset_inter_right _ hRD)
  have hsmall : ∀ w ∈ S, ∀ s : ℝ, closedBall w s ⊆ D' →
      ∫ p in S ∩ closedBall w s, ρ p ^ 2 < q := by
    intro w _ s hs
    rw [setIntegral_sq_norm_fderivWithin_strip (e ∘ v)
      (hcont.mono (inter_subset_inter_right _ hs))]
    have h1 := (lintegral_mono_set (inter_subset_inter_right _ hs)).trans_lt hE
    have h2 := (ENNReal.toReal_lt_toReal h1.ne_top ENNReal.ofReal_ne_top).2 h1
    rwa [ENNReal.toReal_ofReal hq0.le] at h2
  have hd : 0 < dist w z₀ := by linarith
  have hd1 : dist w z₀ / 4 ≤ 1 := by linarith
  have hsub : closedBall w (2 * (dist w z₀ / 4)) ⊆ D' := by
    intro p hp
    rw [mem_closedBall] at hp
    refine ⟨mem_closedBall.2 (by linarith [dist_triangle p w z₀]), fun h => ?_⟩
    rw [mem_ball] at h
    linarith [dist_triangle w p z₀, dist_comm p w]
  have hkey := hlip'.pow_four_mul_pow_four_le_energy hasInnerDiscs_strip hSc hcont
    (fun p _ => norm_nonneg _) (by positivity) hd1 hd1
    (fun p hp hpD => (hsmall p hp _ hpD).trans_le (min_le_left _ _)) hw hsub
  have hlt := hsmall w hw (dist w z₀ / 4)
    ((closedBall_subset_closedBall (by linarith)).trans hsub)
  have h4 : (dist w z₀ / 4 * ρ w) ^ 4 ≤ (η / 4) ^ 4 := by
    refine hkey.trans ?_
    calc 4 * (8 * |L| + 16) ^ 2 * ∫ p in S ∩ closedBall w (dist w z₀ / 4), ρ p ^ 2
        ≤ 4 * (8 * |L| + 16) ^ 2 * ((η / 4) ^ 4 / (4 * (8 * |L| + 16) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hlt.le.trans (min_le_right _ _)) (by positivity)
      _ = (η / 4) ^ 4 := by field_simp
  have h5 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  show dist w z₀ * ρ w ≤ η
  linarith

end Symplectic.GromovCompactness
