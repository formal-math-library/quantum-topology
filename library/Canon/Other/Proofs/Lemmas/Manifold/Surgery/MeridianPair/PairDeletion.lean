import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Deletion

/-!
# Deleting a pair at a disc

When a zero-framed component of a framed link runs along the edge of a disc, given only near the
closed unit disc, which meets the rest of the link once, across a second component, both are
deleted by Kirby moves.

## Main results

* `Canon.SpatialFramedLink.isKirbyEquivalent_of_meridianDisc`
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped ContDiff

namespace Canon.SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A zero-framed component on the edge of a disc that meets the rest of the link only at its
centre, across a second component, is deleted together with that component. -/
theorem isKirbyEquivalent_of_meridianDisc {F G : SpatialFramedLink}
    (e : Option (Option (Fin G.numComponents)) ≃ Fin F.numComponents)
    (hG : ∀ k, range (F.curve (e (some (some k)))) = range (G.curve k) ∧
      G.framingNumber k = F.framingNumber (e (some (some k))))
    (h0 : F.framingNumber (e none) = 0) {η : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hcU : closedBall (0 : ℂ) 1 ⊆ U) (hs : ContDiffOn ℝ ∞ η U)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ η z))
    (hinj : InjOn η (closedBall 0 1)) (hrim : range (F.curve (e none)) = η '' sphere 0 1)
    (hcross : ∃ t, η 0 = F.curve (e (some none)) t ∧
      ∀ z, fderiv ℝ η 0 z ≠ deriv (F.curve (e (some none))) t)
    (havoid : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → ∀ x, η z ∉ range (F.curve (e (some x)))) :
    F.IsKirbyEquivalent G := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU hcU
  rw [cthickening_closedBall hδ.le zero_le_one] at hδU
  let χ : ContDiffBump (0 : ℂ) := ⟨1 + δ / 2, 1 + δ, by linarith, by linarith⟩
  let r : ℂ → ℂ := fun z => χ z • z
  have hrs : ContDiff ℝ ∞ r := χ.contDiff.smul contDiff_id
  have hrU : ∀ z, r z ∈ U := fun z => by
    refine hδU (mem_closedBall_zero_iff.2 ?_)
    by_cases hz : ‖z‖ ≤ δ + 1
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg z) χ.le_one).trans hz
    · simp only [r, χ.zero_of_le_dist (x := z) (by simp only [dist_zero_right, χ]; linarith),
        zero_smul, norm_zero]
      linarith
  have heq : ∀ z ∈ closedBall (0 : ℂ) 1, η ∘ r =ᶠ[𝓝 z] η := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) (1 + δ / 2) by
      rw [mem_ball_zero_iff]; linarith)] with w hw
    simp only [comp_apply, r, χ.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul]
  have hval : ∀ z ∈ closedBall (0 : ℂ) 1, η (r z) = η z := fun z hz => (heq z hz).self_of_nhds
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, fderiv ℝ (η ∘ r) z = fderiv ℝ η z := fun z hz =>
    (heq z hz).fderiv_eq
  let σ := finSuccEquivLast (n := G.numComponents)
  let M : Link :=
    { numComponents := G.numComponents + 1
      curve := fun i => F.curve (e (some (σ i)))
      smooth := fun _ => F.smooth _
      periodic := fun _ => F.periodic _
      deriv_ne_zero := fun _ => F.deriv_ne_zero _
      eq_imp := fun i j s t h => ⟨σ.injective (Option.some_injective _
        (e.injective (F.eq_imp _ _ s t h).1)), (F.eq_imp _ _ s t h).2⟩ }
  have hring : F.IsRinged M (σ.symm none) (fun i => F.framingNumber (e (some (σ i)))) 0 := by
    refine ⟨(Equiv.optionCongr σ).trans e, fun k => ⟨rfl, rfl⟩, ⟨η ∘ r, ⟨hs.comp_contDiff hrs hrU,
      fun z hz => by rw [hd z hz]; exact himm z hz,
      fun z hz w hw h => hinj hz hw (by simpa only [comp_apply, hval z hz, hval w hw] using h),
      ?_, ?_⟩, ?_⟩, h0⟩
    · obtain ⟨t, ht, hne⟩ := hcross
      have h1 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
      refine ⟨t, ?_, fun z => ?_⟩
      · simp only [M, comp_apply, hval 0 h1, Equiv.apply_symm_apply]
        exact ht
      · simp only [M, hd 0 h1, Equiv.apply_symm_apply]
        exact hne z
    · intro z hz hz0 hm
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      rw [comp_apply, hval z hz] at hi
      exact havoid z hz hz0 (σ i) hi
    · refine hrim.trans (image_congr fun z hz => ?_)
      exact (hval z (sphere_subset_closedBall hz)).symm
  refine hring.isKirbyEquivalent_of_others σ.symm rfl fun k => ⟨?_, ?_⟩
  · simp only [M, Equiv.apply_symm_apply]
    exact (hG k).1
  · simp only [Equiv.apply_symm_apply]
    exact (hG k).2

end Canon.SpatialFramedLink

end
