import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.CappedHalves

/-!
# Joining balls along a disc

A level sphere that meets a box of an open set in the vertical cylinder bounds a smooth ball in
that set as soon as its two halves, closed off by caps in the box, do. If the middle of the box is
in the ball of the lower half the whole sphere is, and Alexander's theorem applies there;
otherwise a diffeomorphism supported in the set pushes the lower half across its ball.

## Main results

* `Canon.IsLevelSphere.boundsSmoothBallIn_of_cappedHalves`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon

open Alexander

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A sphere bounding smooth balls on both sides of a box bounds one. -/
theorem IsLevelSphere.boundsSmoothBallIn_of_cappedHalves {N : Type*} [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {O Z P Q : Set N} (hO : IsOpen O)
    {κ : OpenPartialHomeomorph (ℂ × ℝ) N} {ε : ℝ} (hε : 0 < ε) (hbox : cutBox ε ⊆ κ.source)
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ κ.source)
    (hκ' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ κ.symm κ.target) (hκO : κ '' cutBox ε ⊆ O)
    (hZ : IsLevelSphere Z) (hZe : Z = P ∪ κ '' cylinder (Icc (-2) 2) ∪ Q) (hP : IsCompact P)
    (hPQ : Disjoint P Q) (hPb : ∀ p ∈ cutBox ε, κ p ∈ P ↔ p ∈ cylinder (Icc 2 5))
    (hQb : ∀ p ∈ cutBox ε, κ p ∈ Q ↔ p ∈ cylinder (Icc (-5) (-2)))
    (hPB : BoundsSmoothBallIn O (P ∪ κ '' capBelow 2))
    (hQB : BoundsSmoothBallIn O (Q ∪ κ '' capAbove (-2))) : BoundsSmoothBallIn O Z := by
  have hPc : IsPreconnected (P ∪ κ '' capBelow 2) := by
    obtain ⟨Φ, -, -, ht, h, -⟩ := hPB
    rw [h]
    exact ((isConnected_sphere (by
      rw [← Module.finrank_eq_rank ℝ E3, finrank_euclideanSpace_fin]; norm_num) 0
        zero_le_one).image _ (Φ.continuousOn_symm.mono (ht ▸ subset_univ _))).isPreconnected
  obtain ⟨Φ, hΦ, hΦ', ht, hΦS, hΦO⟩ := hQB
  let L : E3 ≃L[ℝ] ℂ × ℝ := Knot.cylCoord
  let F : OpenPartialHomeomorph (ℂ × ℝ) N := (Φ.transHomeomorph L.toHomeomorph).symm
  have hF : F.source = univ := by ext p; simp [F, ht]
  have hFs : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ F F.source :=
    (hΦ'.comp L.symm.contDiff.contMDiff.contMDiffOn fun p _ => ht ▸ mem_univ _).congr
      fun p _ => rfl
  have hFs' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ F.symm F.target :=
    ((L.contDiff.contMDiff.comp_contMDiffOn hΦ).mono fun p hp => by simpa [F] using hp).congr
      fun p _ => rfl
  have hFimg : ∀ A : Set E3, F '' (L '' A) = Φ.symm '' A := fun A => by
    rw [← image_comp]
    exact image_congr fun x _ => congrArg Φ.symm (L.symm_apply_apply x)
  have hLB : L '' closedBall 0 1 = {p : ℂ × ℝ | sqNorm p ≤ 1} := by
    ext p
    obtain ⟨x, rfl⟩ := L.surjective p
    rw [L.injective.mem_set_image, mem_closedBall_zero_iff]
    change _ ↔ sqNorm (L x) ≤ 1
    rw [Knot.sqNorm_cylCoord, sq_le_one_iff₀ (norm_nonneg _)]
  have hFB : F '' {p | sqNorm p ≤ 1} = Φ.symm '' closedBall 0 1 := by rw [← hLB, hFimg]
  have hFS : F '' roundSphere = Q ∪ κ '' capAbove (-2) := by
    rw [← Knot.image_cylCoord_sphere, hΦS]
    exact hFimg _
  by_cases h0 : κ 0 ∈ F '' {p | sqNorm p ≤ 1}
  · -- everything is in the ball of the lower half
    have hup := (upper_subset_ball_or_compl hε.le hbox hF hPb hQb hPQ hPc hFS).resolve_right
      fun h => h (mem_insert _ _) h0
    have hball : F '' roundBall ⊆ F '' {p | sqNorm p ≤ 1} :=
      image_mono fun u (hu : sqNorm u < 1) => hu.le
    have hsph : F '' roundSphere ⊆ F '' {p | sqNorm p ≤ 1} :=
      image_mono fun u (hu : sqNorm u = 1) => hu.le
    refine (hZ.boundsSmoothBallIn_of_subset hΦ hΦ' ht (hFB ▸ ?_)).mono hΦO
    rw [hZe]
    rintro y ((hy | ⟨p, hp, rfl⟩) | hy)
    · exact hball (hup (Or.inr (Or.inl hy)))
    · rcases hp.2.1.lt_or_eq with h | h
      · exact hball (hup (Or.inr (Or.inr (mem_image_of_mem _ ⟨hp.1, h, hp.2.2⟩))))
      · exact hsph (hFS ▸ Or.inl ((hQb p (mem_cutBox hε.le hp.1.le (by linarith) (by linarith))).2
          ⟨hp.1, by linarith, h.symm.le⟩))
    · exact hsph (hFS ▸ Or.inl hy)
  · obtain ⟨Ψ, hΨ, hΨZ⟩ := exists_diffeomorph_pushAcross (I := 𝓡 3) hε hbox hκ hκ' hF hFs hFs' hO
      hκO (hFB ▸ hΦO) hP hPb hQb hPQ hPc hFS h0
    refine BoundsSmoothBallIn.of_image Ψ hΨ ?_
    rwa [hZe, hΨZ]

end Canon

end
