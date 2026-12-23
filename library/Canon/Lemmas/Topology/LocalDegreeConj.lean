/-
Local degree one at a fixed point is invariant under conjugation by a local homeomorphism.
-/
import Canon.Lemmas.Topology.LocalDegreeNormed

/-!
# Local degree at a fixed point and changes of coordinates

A map `g` of a finite-dimensional real normed space that fixes a point `x` and preserves
orientation there (`IsOrientationPreservingAt`) still does so after a change of coordinates by
any local homeomorphism `h` around `x`, differentiable or not: the map `h ∘ g ∘ h⁻¹` preserves
orientation at `h x`.  The deformation of `y ↦ g y - x` to `y ↦ y - x` is carried over by reading
its values as points near `x`: a vector `v` becomes the point `x + v`, made short enough to lie
in the domain of `h`.

## Main results

* `IsOrientationPreservingAt.conj_of_leftInverse`: the statement above, for a map `h` with a
  local inverse `h'`.
-/

open Metric Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Invariance of the local degree at a fixed point under changes of coordinates.**  Let `g`
fix `x` and preserve orientation at `x`, and let `h` be a local homeomorphism at `x`: it is
continuous near `x` and has a local inverse `h'`, continuous near `h x`.  Then `h ∘ g ∘ h'`
preserves orientation at `h x`.  No differentiability of `h` is asked. -/
theorem IsOrientationPreservingAt.conj_of_leftInverse {g h h' : E → E} {x : E}
    (hg : IsOrientationPreservingAt g x) (hgx : g x = x)
    (hl : ∀ᶠ y in 𝓝 x, h' (h y) = y) (hr : ∀ᶠ z in 𝓝 (h x), h (h' z) = z)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt h y) (hc' : ∀ᶠ z in 𝓝 (h x), ContinuousAt h' z) :
    IsOrientationPreservingAt (h ∘ g ∘ h') (h x) := by
  have hgc := hg.eventually_continuousAt
  obtain ⟨hg0, ε₁, hε₁, φ, ψ, hφ, hψ, hom⟩ := hg
  obtain ⟨H, hH, hH0, hH1, hHne, -⟩ := NonvanishingHomotopy.exists_continuousOn_of_homotopic hom
  -- a ball around `x` on which `h` is continuous and inverted by `h'`, and `g` is continuous
  obtain ⟨r, hr0, hrball⟩ := Metric.eventually_nhds_iff.1 (hc.and (hl.and hgc))
  have hx' : h' (h x) = x := hl.self_of_nhds
  have hc'0 : ContinuousAt h' (h x) := hc'.self_of_nhds
  -- a ball around `h x` which `h'` and `g ∘ h'` map into small balls around `x`
  have h1 : ∀ᶠ z in 𝓝 (h x), h' z ∈ ball x (min ε₁ r) := by
    have := hc'0 (ball_mem_nhds (h' (h x)) (lt_min hε₁ hr0))
    rwa [hx'] at this
  have h2 : ∀ᶠ z in 𝓝 (h x), g (h' z) ∈ ball x r := by
    have hgh : ContinuousAt (g ∘ h') (h x) := by
      refine ContinuousAt.comp ?_ hc'0
      rwa [hx']
    have := hgh (ball_mem_nhds ((g ∘ h') (h x)) hr0)
    rwa [Function.comp_apply, hx', hgx] at this
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 (hc'.and (hr.and (h1.and h2)))
  -- the points of the punctured ball around `h x`, read near `x`
  have hS : ∀ z ∈ ball (h x) ε \ {h x}, h' z ∈ ball x ε₁ \ {x} := by
    intro z hz
    obtain ⟨-, hz2, hz3, -⟩ := hεball (mem_ball.1 hz.1)
    refine ⟨ball_subset_ball (min_le_left _ _) hz3, fun hzx => hz.2 ?_⟩
    rw [mem_singleton_iff] at hzx ⊢
    rw [← hz2, hzx]
  have hv0 : ∀ z (hz : z ∈ ball (h x) ε \ {h x}), H (0, h' z) = g (h' z) - x := by
    intro z hz
    rw [hH0 ⟨h' z, hS z hz⟩, hφ, hgx]
  have hv1 : ∀ z (hz : z ∈ ball (h x) ε \ {h x}), H (1, h' z) = h' z - x := by
    intro z hz
    rw [hH1 ⟨h' z, hS z hz⟩, hψ]
  have ha : ∀ z ∈ ball (h x) ε \ {h x}, 0 < ‖g (h' z) - x‖ ∧ ‖g (h' z) - x‖ < r := by
    intro z hz
    refine ⟨norm_pos_iff.2 ?_, ?_⟩
    · rw [← hv0 z hz]
      exact hHne 0 _ (hS z hz)
    · have := (hεball (mem_ball.1 hz.1)).2.2.2
      rwa [mem_ball, dist_eq_norm] at this
  have hb : ∀ z ∈ ball (h x) ε \ {h x}, 0 < ‖h' z - x‖ ∧ ‖h' z - x‖ < r := by
    intro z hz
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 (hS z hz).2), ?_⟩
    have := (hεball (mem_ball.1 hz.1)).2.2.1
    rw [mem_ball, dist_eq_norm] at this
    exact lt_of_lt_of_le this (min_le_right _ _)
  -- the length of the vector at time `t`
  have hcpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (h x) ε \ {h x},
      0 < (1 - t) * ‖g (h' z) - x‖ + t * ‖h' z - x‖ ∧
        (1 - t) * ‖g (h' z) - x‖ + t * ‖h' z - x‖ < r := by
    intro t ht z hz
    obtain ⟨ha0, har⟩ := ha z hz
    obtain ⟨hb0, hbr⟩ := hb z hz
    obtain ⟨ht0, ht1⟩ := ht
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 ht1) ha0.le, mul_nonneg ht0 hb0.le,
        mul_pos ha0 hb0]
    · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_pos.2 har).le,
        mul_nonneg ht0 (sub_pos.2 hbr).le, mul_pos (sub_pos.2 har) (sub_pos.2 hbr)]
  -- the vector at time `t`: the value of the deformation, with the length above
  set w : ℝ → E → E := fun t z =>
    ((1 - t) * ‖g (h' z) - x‖ + t * ‖h' z - x‖) • (‖H (t, h' z)‖⁻¹ • H (t, h' z)) with hw
  have hwnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (h x) ε \ {h x},
      ‖w t z‖ = (1 - t) * ‖g (h' z) - x‖ + t * ‖h' z - x‖ := by
    intro t ht z hz
    have hne : ‖H (t, h' z)‖ ≠ 0 := norm_ne_zero_iff.2 (hHne t _ (hS z hz))
    rw [hw]
    simp only
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne, mul_one,
      Real.norm_of_nonneg (hcpos t ht z hz).1.le]
  have hwball : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (h x) ε \ {h x}, x + w t z ∈ ball x r := by
    intro t ht z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hwnorm t ht z hz]
    exact (hcpos t ht z hz).2
  refine isOrientationPreservingAt_of_homotopy ?_ hε (fun t z => h (x + w t z) - h x) ?_ ?_ ?_ ?_
  · -- continuity of the conjugate at `h x`
    refine ContinuousAt.comp ?_ (ContinuousAt.comp ?_ hc'0)
    · rw [Function.comp_apply, hx', hgx]
      exact hc.self_of_nhds
    · rwa [hx']
  · -- joint continuity of the deformation
    have hpair : ContinuousOn (fun p : ℝ × E => ((p.1, h' p.2) : ℝ × E))
        (Icc (0 : ℝ) 1 ×ˢ (ball (h x) ε \ {h x})) := by
      refine continuousOn_fst.prodMk ?_
      intro p hp
      exact ((hεball (mem_ball.1 hp.2.1)).1.continuousWithinAt).comp
        continuousWithinAt_snd (mapsTo_snd_prod)
    have hHc : ContinuousOn (fun p : ℝ × E => H (p.1, h' p.2))
        (Icc (0 : ℝ) 1 ×ˢ (ball (h x) ε \ {h x})) :=
      hH.comp hpair fun p hp => ⟨mem_univ _, hS p.2 hp.2⟩
    have hh'c : ContinuousOn (fun p : ℝ × E => h' p.2)
        (Icc (0 : ℝ) 1 ×ˢ (ball (h x) ε \ {h x})) := by
      intro p hp
      exact ((hεball (mem_ball.1 hp.2.1)).1.continuousWithinAt).comp
        continuousWithinAt_snd (mapsTo_snd_prod)
    have hgc' : ContinuousOn (fun p : ℝ × E => g (h' p.2))
        (Icc (0 : ℝ) 1 ×ˢ (ball (h x) ε \ {h x})) := by
      intro p hp
      have hin : h' p.2 ∈ ball x r :=
        ball_subset_ball (min_le_right _ _) (hεball (mem_ball.1 hp.2.1)).2.2.1
      exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℝ × E => h' p.2)
        (hrball (mem_ball.1 hin)).2.2 (hh'c p hp)
    have hwc : ContinuousOn (fun p : ℝ × E => x + w p.1 p.2)
        (Icc (0 : ℝ) 1 ×ˢ (ball (h x) ε \ {h x})) := by
      refine continuousOn_const.add (ContinuousOn.smul ?_ (ContinuousOn.smul ?_ hHc))
      · exact ((continuousOn_const.sub continuousOn_fst).mul
          (hgc'.sub continuousOn_const).norm).add
            (continuousOn_fst.mul (hh'c.sub continuousOn_const).norm)
      · exact hHc.norm.inv₀ fun p hp => norm_ne_zero_iff.2 (hHne p.1 _ (hS p.2 hp.2))
    refine ContinuousOn.sub ?_ continuousOn_const
    intro p hp
    exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℝ × E => x + w p.1 p.2)
      (hrball (mem_ball.1 (hwball p.1 hp.1 p.2 hp.2))).1 (hwc p hp)
  · -- at time `0` the conjugate of `g`
    intro z hz
    have hne : ‖g (h' z) - x‖ ≠ 0 := (ha z hz).1.ne'
    have e : w 0 z = g (h' z) - x := by
      rw [hw]
      simp only
      rw [hv0 z hz, sub_zero, one_mul, zero_mul, add_zero, smul_smul, mul_inv_cancel₀ hne,
        one_smul]
    simp only [e, add_sub_cancel, Function.comp_apply, hx', hgx]
  · -- at time `1` the identity
    intro z hz
    have hne : ‖h' z - x‖ ≠ 0 := (hb z hz).1.ne'
    have e : w 1 z = h' z - x := by
      rw [hw]
      simp only
      rw [hv1 z hz, sub_self, zero_mul, zero_add, one_mul, smul_smul, mul_inv_cancel₀ hne,
        one_smul]
    simp only [e, add_sub_cancel]
    rw [(hεball (mem_ball.1 hz.1)).2.1]
  · -- the deformation has no zero: `h` is injective near `x`
    intro t ht z hz h0
    have h3 : h (x + w t z) = h x := sub_eq_zero.1 h0
    have h4 : x + w t z = x := by
      rw [← (hrball (mem_ball.1 (hwball t ht z hz))).2.1, h3, hx']
    have h5 : w t z = 0 := by simpa using h4
    have h6 := hwnorm t ht z hz
    rw [h5, norm_zero] at h6
    exact (hcpos t ht z hz).1.ne h6
