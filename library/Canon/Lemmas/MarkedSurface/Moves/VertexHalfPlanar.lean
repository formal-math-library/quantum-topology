/-
The vertex lemma at a marked point of the boundary: a small embedding of a half disc moves a
half star onto a star that a homeomorphism of the plane produces.
-/
import Canon.Lemmas.MarkedSurface.Moves.VertexArcs
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# The half planar vertex lemma

For a star with unit directions in the open upper half plane and `δ > 0` there is `ε > 0` such
that for every embedding `σ` of the closed upper half disc of radius `3` into the closed upper
half plane that fixes `0` and moves no point by `ε` there is a homeomorphism `g` of the plane,
the identity off the disc of radius `2`, which fixes `0`, preserves the closed upper half plane
and maps each arm `[0, 2 u]` of the star onto an arc in the `δ`-neighbourhood of the arm that
begins with `σ '' [0, u / 2]`; the image of the star under `g` meets the image under `σ` of the
half disc of radius `1 / 2` only in the image of the star under `σ`.

The arcs are the arms of `Canon/Lemmas/MarkedSurface/Moves/VertexArcs.lean`; the homeomorphism
comes from the cone lemma in the half disc.

## Main results

* `MarkedSurface.exists_homeomorph_halfStar_of_dist_lt`: the half planar vertex lemma.
-/

open Set Metric

noncomputable section

namespace MarkedSurface

namespace VertexArcs

/-- A homeomorphism of the plane that fixes every point of the closed lower half plane maps the
closed upper half plane onto itself. -/
theorem image_halfPlane_eq {g : ℂ ≃ₜ ℂ} (hg : ∀ z : ℂ, z.im ≤ 0 → g z = z) :
    g '' halfPlane = halfPlane := by
  have key : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (g z).im := by
    intro z hz
    by_contra h
    rw [not_le] at h
    have h1 : g (g z) = g z := hg _ h.le
    rw [g.injective h1] at h
    exact absurd hz (not_le.2 h)
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact key z hz
  · refine ⟨g.symm w, ?_, g.apply_symm_apply w⟩
    by_contra h
    have h' : (g.symm w).im < 0 := not_le.1 h
    have h1 : g (g.symm w) = g.symm w := hg _ h'.le
    rw [g.apply_symm_apply] at h1
    rw [← h1] at h'
    exact absurd hw (not_le.2 h')

/-- A map of the closed upper half disc of radius `3` into the closed upper half plane that is
continuous and injective maps the points of the open upper half plane in the open disc into the
open upper half plane. -/
theorem im_pos_of_injOn {σ : ℂ → ℂ} (hc : ContinuousOn σ (closedBall 0 3 ∩ halfPlane))
    (hinj : InjOn σ (closedBall 0 3 ∩ halfPlane))
    (hσ : ∀ z ∈ closedBall (0 : ℂ) 3 ∩ halfPlane, 0 ≤ (σ z).im) {z : ℂ} (hz : ‖z‖ < 3)
    (hz' : 0 < z.im) : 0 < (σ z).im := by
  have hU : IsOpen (ball (0 : ℂ) 3 ∩ {w : ℂ | 0 < w.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : ball (0 : ℂ) 3 ∩ {w : ℂ | 0 < w.im} ⊆ closedBall 0 3 ∩ halfPlane :=
    fun w hw => ⟨ball_subset_closedBall hw.1, (le_of_lt hw.2 : 0 ≤ w.im)⟩
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn hU (hc.mono hsub) (hinj.mono hsub)
  have hmem : σ z ∈ σ '' (ball (0 : ℂ) 3 ∩ {w : ℂ | 0 < w.im}) :=
    mem_image_of_mem σ ⟨mem_ball_zero_iff.2 hz, hz'⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  by_contra hcon
  rw [not_lt] at hcon
  have hp : σ z - ((r / 2 : ℝ) : ℂ) * Complex.I ∈ ball (σ z) r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨y, hy, hyz⟩ := hball hp
  have h1 := hσ y (hsub hy)
  rw [hyz] at h1
  simp at h1
  linarith

end VertexArcs

open VertexArcs

/-- **The half planar vertex lemma.**  For a star with unit directions in the open upper half
plane and `δ > 0` there is `ε > 0` such that for every embedding `σ` of the closed upper half
disc of radius `3` into the closed upper half plane that fixes `0` and moves no point by `ε`
there is a homeomorphism `g` of the plane, the identity off the disc of radius `2`, which fixes
`0`, preserves the closed upper half plane, maps each arm `[0, 2 u]` onto an arc in the
`δ`-neighbourhood of the arm that begins with `σ '' [0, u / 2]`, and whose star meets
`σ '' D(1 / 2)` only in the image of the old star. -/
theorem exists_homeomorph_halfStar_of_dist_lt {dirs : Finset ℂ}
    (hd : ∀ u ∈ dirs, ‖u‖ = 1) (hpos : ∀ u ∈ dirs, 0 < u.im) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ σ : ℂ → ℂ, ContinuousOn σ (closedBall 0 3 ∩ halfPlane) →
      InjOn σ (closedBall 0 3 ∩ halfPlane) → σ 0 = 0 →
      (∀ z ∈ closedBall (0 : ℂ) 3 ∩ halfPlane, dist (σ z) z < ε ∧ 0 ≤ (σ z).im ∧
        (z.im = 0 → (σ z).im = 0)) →
      ∃ g : ℂ ≃ₜ ℂ, (∀ z : ℂ, 2 ≤ ‖z‖ → g z = z) ∧ g 0 = 0 ∧ g '' halfPlane = halfPlane ∧
        (∀ u ∈ dirs, σ '' segment ℝ 0 ((1 / 2 : ℝ) • u) ⊆ g '' segment ℝ 0 ((2 : ℝ) • u) ∧
          g '' segment ℝ 0 ((2 : ℝ) • u) ⊆ thickening δ (segment ℝ 0 ((2 : ℝ) • u))) ∧
        g '' star dirs ∩ σ '' (closedBall 0 (1 / 2) ∩ halfPlane) ⊆ σ '' star dirs := by
  obtain ⟨ε, hε0, hε, harms⟩ := exists_arms hd hδ
  refine ⟨ε, hε0, fun σ hc hinj hσ0 hσ => ?_⟩
  have hD : ∀ u ∈ dirs, segment ℝ 0 ((3 / 2 : ℝ) • u) ⊆ closedBall 0 3 ∩ halfPlane := by
    intro u hu z hz
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_segment_zero_smul (by norm_num)).1 hz
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, hd u hu, mul_one, Real.norm_of_nonneg hs0]
      linarith
    · show 0 ≤ (s • u).im
      rw [Complex.smul_im]
      exact mul_nonneg hs0 (hpos u hu).le
  have hclose : ∀ z ∈ closedBall (0 : ℂ) 3 ∩ halfPlane, dist (σ z) z < ε := fun z hz =>
    (hσ z hz).1
  obtain ⟨t, ht⟩ := harms σ _ hc hinj hD hclose
  -- the arms lie in the open upper half plane, except for the origin
  have hray : ∀ u ∈ dirs, ∀ s : ℝ, 0 < s → s ≤ t u → 0 < (σ (s • u)).im := by
    intro u hu s hs0 hst
    have h1 := ((ht u hu).1.le hε).2
    refine im_pos_of_injOn hc hinj (fun z hz => (hσ z hz).2.1) ?_ ?_
    · rw [norm_smul, hd u hu, mul_one, Real.norm_of_nonneg hs0.le]
      linarith
    · rw [Complex.smul_im]
      exact mul_pos hs0 (hpos u hu)
  have harm : ∀ u ∈ dirs, ∀ z ∈ arm σ (t u) u, z = 0 ∨ 0 < z.im := by
    intro u hu z hz
    have ht0 : 0 < t u := by linarith [((ht u hu).1.le hε).1]
    rcases hz with ⟨y, hy, rfl⟩ | hz
    · obtain ⟨s, hs0, hst, rfl⟩ := (mem_segment_zero_smul ht0.le).1 hy
      rcases hs0.eq_or_lt with rfl | hs0'
      · left
        rw [zero_smul, hσ0]
      · exact Or.inr (hray u hu s hs0' hst)
    · right
      have h2 : 0 < ((2 : ℝ) • u).im := by
        rw [Complex.smul_im]
        exact mul_pos two_pos (hpos u hu)
      exact (convex_halfSpace_im_gt 0).segment_subset (hray u hu (t u) ht0 le_rfl) h2 hz
  -- the cone lemma in the half disc for the halves of the arms
  obtain ⟨H, hH1, hHa⟩ := exists_homeomorph_halfCone
    (fun j : {u // u ∈ dirs} => (j : ℂ)) (fun j => hd j j.2) (fun j => hpos j j.2)
    Subtype.val_injective (fun j => (fun z : ℂ => (2 : ℝ)⁻¹ • z) '' arm σ (t j) j)
    (fun j => by
      have h := isArc_image_inv_two_smul (ht j j.2).2.1
      rwa [hσ0, smul_zero, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h)
    (fun j => by
      rintro _ ⟨y, hy, rfl⟩
      rcases (ht j j.2).2.2.1 hy with hy2 | hy2
      · rcases harm j j.2 y hy with rfl | hy0
        · exact Or.inr (Or.inl (smul_zero _))
        · refine Or.inl ⟨?_, ?_⟩
          · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            have := mem_ball_zero_iff.1 hy2
            linarith
          · rw [Complex.smul_im]
            exact mul_pos (by norm_num) hy0
      · refine Or.inr (Or.inr ?_)
        rw [mem_singleton_iff] at hy2 ⊢
        rw [hy2]
        exact (smul_smul _ _ _).trans (by rw [inv_mul_cancel₀ two_ne_zero, one_smul]))
    (fun i j hij => by
      rw [← image_inter (smul_right_injective ℂ (inv_ne_zero two_ne_zero)),
        (ht i i.2).2.2.2.1 j j.2 fun h => hij (Subtype.ext h), image_singleton, hσ0, smul_zero])
  have hg2 : ∀ z : ℂ, 2 ≤ ‖z‖ → conjTwo H z = z := fun z hz => by
    refine conjTwo_of_apply_eq (hH1 _ (Or.inl ?_))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hglow : ∀ z : ℂ, z.im ≤ 0 → conjTwo H z = z := fun z hz => by
    refine conjTwo_of_apply_eq (hH1 _ (Or.inr ?_))
    rw [Complex.smul_im]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hz
  have hga : ∀ u ∈ dirs, conjTwo H '' segment ℝ 0 ((2 : ℝ) • u) = arm σ (t u) u := fun u hu =>
    conjTwo_image_segment (hHa ⟨u, hu⟩)
  refine ⟨conjTwo H, hg2, hglow 0 (by simp), image_halfPlane_eq hglow, fun u hu => ?_, ?_⟩
  · rw [hga u hu]
    exact ⟨(ht u hu).2.2.2.2.1, (ht u hu).2.2.2.2.2⟩
  · exact image_star_inter_subset hε hD hclose (fun u hu => (ht u hu).1) hg2 hga
      fun z hz => ⟨hz.1, closedBall_subset_closedBall (by norm_num) hz.1, hz.2⟩

end MarkedSurface
