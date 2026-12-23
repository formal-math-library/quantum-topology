/-
The planar vertex lemma: a small embedding of a disc moves a star onto a star that a
homeomorphism of the plane produces.
-/
import Canon.Lemmas.MarkedSurface.Moves.VertexArcs
import Canon.Lemmas.MarkedSurface.GeneralPosition.PointPush
import Canon.Lemmas.MarkedSurface.GeneralPosition.Cone

/-!
# The planar vertex lemma

For a star with unit directions and `δ > 0` there is `ε > 0` such that for every embedding `σ`
of the closed disc of radius `3` that moves no point by `ε` there is a homeomorphism `g` of the
plane, the identity off the disc of radius `2`, with `g 0 = σ 0`, which maps each arm `[0, 2 u]`
of the star onto an arc in the `δ`-neighbourhood of the arm that begins with `σ '' [0, u / 2]`;
the image of the star under `g` meets the image under `σ` of the disc of radius `1 / 2` only in
the image of the star under `σ`.

The arcs are the arms of `Canon/Lemmas/MarkedSurface/Moves/VertexArcs.lean`.  A homeomorphism of
the plane supported in the unit disc moves the origin to `σ 0`; the cone lemma in the disc,
applied to the preimages of the arms, gives the rest.

## Main results

* `MarkedSurface.exists_homeomorph_star_of_dist_lt`: the planar vertex lemma.
-/

open Set Metric

noncomputable section

namespace MarkedSurface

open VertexArcs

/-- **The planar vertex lemma.**  For a star with unit directions `dirs` and `δ > 0` there is
`ε > 0` such that for every embedding `σ` of the disc of radius `3` that moves no point by `ε`
there is a homeomorphism `g` of the plane, the identity off the disc of radius `2`, with
`g 0 = σ 0`, which maps each arm `[0, 2 u]` onto an arc in the `δ`-neighbourhood of the arm that
begins with `σ '' [0, u / 2]`, and whose star meets `σ '' D(1 / 2)` only in the image of the old
star. -/
theorem exists_homeomorph_star_of_dist_lt {dirs : Finset ℂ} (hd : ∀ u ∈ dirs, ‖u‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ σ : ℂ → ℂ, ContinuousOn σ (closedBall 0 3) →
      InjOn σ (closedBall 0 3) → (∀ z ∈ closedBall (0 : ℂ) 3, dist (σ z) z < ε) →
      ∃ g : ℂ ≃ₜ ℂ, (∀ z : ℂ, 2 ≤ ‖z‖ → g z = z) ∧ g 0 = σ 0 ∧
        (∀ u ∈ dirs, σ '' segment ℝ 0 ((1 / 2 : ℝ) • u) ⊆ g '' segment ℝ 0 ((2 : ℝ) • u) ∧
          g '' segment ℝ 0 ((2 : ℝ) • u) ⊆ thickening δ (segment ℝ 0 ((2 : ℝ) • u))) ∧
        g '' star dirs ∩ σ '' closedBall 0 (1 / 2) ⊆ σ '' star dirs := by
  obtain ⟨ε, hε0, hε, harms⟩ := exists_arms hd hδ
  refine ⟨ε, hε0, fun σ hc hinj hclose => ?_⟩
  have hD : ∀ u ∈ dirs, segment ℝ 0 ((3 / 2 : ℝ) • u) ⊆ closedBall 0 3 := by
    intro u hu z hz
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_segment_zero_smul (by norm_num)).1 hz
    rw [mem_closedBall_zero_iff, norm_smul, hd u hu, mul_one, Real.norm_of_nonneg hs0]
    linarith
  obtain ⟨t, ht⟩ := harms σ _ hc hinj hD hclose
  -- the origin is pushed to `σ 0`
  have hσ0 : ‖σ 0‖ < 1 := by
    have := hclose 0 (mem_closedBall_self (by norm_num))
    rw [dist_zero_right] at this
    linarith
  obtain ⟨P, hP1, hP0⟩ := exists_homeomorph_apply_zero_of_norm_lt_one hσ0
  have hPs0 : P.symm (σ 0) = 0 := by rw [P.symm_apply_eq, hP0]
  have hPs1 : ∀ z : ℂ, 1 ≤ ‖z‖ → P.symm z = z := fun z hz => by rw [P.symm_apply_eq, hP1 z hz]
  have hPs2 : ∀ z : ℂ, ‖z‖ < 2 → ‖P.symm z‖ < 2 := by
    intro z hz
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : P (P.symm z) = P.symm z := hP1 _ (by linarith)
    rw [P.apply_symm_apply] at h1
    rw [← h1] at hcon
    linarith
  have h2u : ∀ u ∈ dirs, P.symm ((2 : ℝ) • u) = (2 : ℝ) • u := fun u hu =>
    hPs1 _ (by rw [norm_smul, hd u hu, mul_one, Real.norm_of_nonneg (by norm_num)]; norm_num)
  -- the cone lemma for the halves of the preimages of the arms
  obtain ⟨H, hH1, hH0, hHa⟩ := exists_homeomorph_cone (fun j : {u // u ∈ dirs} => (j : ℂ))
    (fun j => hd j j.2) Subtype.val_injective
    (fun j => (fun z : ℂ => (2 : ℝ)⁻¹ • z) '' (P.symm '' arm σ (t j) j))
    (fun j => by
      have h := isArc_image_inv_two_smul ((ht j j.2).2.1.image P.symm.continuous.continuousOn
        P.symm.injective.injOn)
      rwa [hPs0, smul_zero, h2u j j.2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h)
    (fun j => by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rcases (ht j j.2).2.2.1 hy with hy2 | hy2
      · refine Or.inl (mem_ball_zero_iff.2 ?_)
        have := hPs2 y (mem_ball_zero_iff.1 hy2)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      · refine Or.inr ?_
        rw [mem_singleton_iff] at hy2 ⊢
        rw [hy2, h2u j j.2]
        exact (smul_smul _ _ _).trans (by rw [inv_mul_cancel₀ two_ne_zero, one_smul]))
    (fun i j hij => by
      rw [← image_inter (smul_right_injective ℂ (inv_ne_zero two_ne_zero)),
        ← image_inter P.symm.injective,
        (ht i i.2).2.2.2.1 j j.2 fun h => hij (Subtype.ext h), image_singleton, image_singleton,
        hPs0, smul_zero])
  have hg2 : ∀ z : ℂ, 2 ≤ ‖z‖ → (conjTwo H).trans P z = z := fun z hz => by
    have h1 : conjTwo H z = z := by
      refine conjTwo_of_apply_eq (hH1 _ ?_)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    rw [Homeomorph.trans_apply, h1, hP1 z (by linarith)]
  have hga : ∀ u ∈ dirs, (conjTwo H).trans P '' segment ℝ 0 ((2 : ℝ) • u) = arm σ (t u) u := by
    intro u hu
    have h1 : ((conjTwo H).trans P : ℂ → ℂ) = P ∘ conjTwo H := rfl
    rw [h1, image_comp, conjTwo_image_segment (hHa ⟨u, hu⟩), image_image]
    simp only [P.apply_symm_apply, image_id']
  refine ⟨(conjTwo H).trans P, hg2, ?_, fun u hu => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, conjTwo_apply, smul_zero, hH0, smul_zero, hP0]
  · rw [hga u hu]
    exact ⟨(ht u hu).2.2.2.2.1, (ht u hu).2.2.2.2.2⟩
  · exact image_star_inter_subset hε hD hclose (fun u hu => (ht u hu).1) hg2 hga
      fun z hz => ⟨hz, closedBall_subset_closedBall (by norm_num) hz⟩

end MarkedSurface
