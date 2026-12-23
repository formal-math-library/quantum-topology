/-
The descending band of the half-plane clasped by a closed band has no arc parallel to the
boundary.
-/
import Canon.Lemmas.Skein.HalfPlaneClasp
import Canon.Lemmas.Skein.MarkedEnds
import Canon.Lemmas.Topology.SquareWinding

/-!
# A clasped arc is not parallel to the boundary

In the thickened half-plane with the two marked points `(0, -1)` and `(0, 1)`, the descending
semicircular band passes through the hole of the closed band `halfPlaneBall '' standardAnnulus`
(`Canon.Lemmas.Skein.HalfPlaneClasp`).  The link made of the two bands has no arc parallel to the
boundary: a disc between an edge of the descending band and the boundary wall has to meet the
closed band, because its boundary winds once around that band.

## Main statement

* `Skein.HalfPlaneBand.not_hasBoundaryParallelArc_arcBand_descent_union`: the descending band
  together with the closed band clasped around it has no arc parallel to the boundary.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.HalfPlaneBand

/-- The complex number `-(P + z i)` at a point of the thickened half-plane at height `z` over
the point `(x, y)`, where `P = (x - 1)² + x (y² - 2)`.  It vanishes only on the closed band
`halfPlaneBall '' standardAnnulus`, and its argument measures the winding around that band. -/
noncomputable def claspWinding (q : EuclideanHalfSpace 2 × ℝ) : ℂ :=
  ⟨-((q.1.val 0 - 1) ^ 2 + q.1.val 0 * (q.1.val 1 ^ 2 - 2)), -q.2⟩

theorem continuous_claspWinding : Continuous claspWinding := by
  have h0 : Continuous fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 0 :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).comp
      continuous_fst
  have h1 : Continuous fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 1 :=
    continuous_val_one.comp continuous_fst
  have hre : Continuous fun q : EuclideanHalfSpace 2 × ℝ =>
      -((q.1.val 0 - 1) ^ 2 + q.1.val 0 * (q.1.val 1 ^ 2 - 2)) := by fun_prop
  have him : Continuous fun q : EuclideanHalfSpace 2 × ℝ => -q.2 := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)

theorem claspWinding_re (q : EuclideanHalfSpace 2 × ℝ) :
    (claspWinding q).re = -((q.1.val 0 - 1) ^ 2 + q.1.val 0 * (q.1.val 1 ^ 2 - 2)) := rfl

theorem claspWinding_im (q : EuclideanHalfSpace 2 × ℝ) : (claspWinding q).im = -q.2 := rfl

/-- The descending band of the half-plane together with the closed band clasped around it has
no arc parallel to the boundary: a disc between an edge of the descending band and the boundary
wall meets the closed band. -/
theorem not_hasBoundaryParallelArc_arcBand_descent_union
    (h : IsMarkedLink (𝓡∂ 2) markedPair
      ((arcBand 1 fun p => 1 / 2 - p.1) '' bandRect ∪ halfPlaneBall '' standardAnnulus)) :
    ¬ MarkedLink.HasBoundaryParallelArc (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedPair) := by
  intro hb
  have : T2Space (EuclideanHalfSpace 2) := t2Space_euclideanHalfSpace 2
  obtain ⟨g, hcont, hbot, hwall, hinter, q, hq, q', hq', hne, hqB, hq'B,
    ⟨S₀, hS₀, hS₀pre, h0, hqS⟩, S₁, hS₁, hS₁pre, h1, hq'S⟩ := hb.exists_square
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- a point of the link on the boundary wall lies on an end of the descending band
  have hbd : ∀ x ∈ (arcBand 1 fun p => 1 / 2 - p.1) '' bandRect ∪
      halfPlaneBall '' standardAnnulus,
      x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) →
      (x.2 = 1 / 2 ∧ x.1.val 1 < 0) ∨ (x.2 = -1 / 2 ∧ 0 < x.1.val 1) := by
    rintro x (⟨⟨t, s⟩, hp, rfl⟩ | ⟨p, -, rfl⟩) hx
    · obtain ⟨k0, k1⟩ := arcBand_one_val (ζ := fun p => 1 / 2 - p.1) hp.1 hp.2
      have hr : 0 < 7 / 8 + s / 4 := by linarith [hp.2.1]
      have hsin : Real.sin (Real.pi * t) = 0 := by
        have := mem_boundary_thickened_iff.1 hx
        rw [k0] at this
        exact (mul_eq_zero.1 this).resolve_left hr.ne'
      rcases (sin_pi_mul_eq_zero_iff hp.1).1 hsin with rfl | rfl
      · refine Or.inl ⟨by simp [arcBand_snd], ?_⟩
        rw [k1]
        simp only [mul_zero, Real.cos_zero, mul_one]
        linarith
      · refine Or.inr ⟨by simp only [arcBand_snd]; norm_num, ?_⟩
        rw [k1]
        simp only [mul_one, Real.cos_pi]
        linarith
    · exact absurd hx (halfPlaneBall_notMem_boundary p)
  -- the height is constant on a connected set of points of the link on the wall
  have hconst : ∀ S ⊆ ((arcBand 1 fun p => 1 / 2 - p.1) '' bandRect ∪
      halfPlaneBall '' standardAnnulus) ∩
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ), IsPreconnected S →
      ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 := by
    intro S hS hSpre x hx y hy
    by_contra hxy
    have hx' := hbd x (hS hx).1 (hS hx).2
    have hy' := hbd y (hS hy).1 (hS hy).2
    have key : ∀ a ∈ S, ∀ b ∈ S, a.2 = -1 / 2 → b.2 = 1 / 2 → False := by
      intro a ha b hb ha2 hb2
      have hsub := hSpre.intermediate_value ha hb continuous_snd.continuousOn
      obtain ⟨w, hw, hw0⟩ := hsub (show (0 : ℝ) ∈ Icc a.2 b.2 by
        rw [ha2, hb2]; constructor <;> norm_num)
      rcases hbd w (hS hw).1 (hS hw).2 with hw' | hw'
      · rw [hw'.1] at hw0; norm_num at hw0
      · rw [hw'.1] at hw0; norm_num at hw0
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
    · exact hxy (hx'.1.trans hy'.1.symm)
    · exact key y hy x hx hy'.1 hx'.1
    · exact key x hx y hy hx'.1 hy'.1
    · exact hxy (hx'.1.trans hy'.1.symm)
  -- the two marked ends lie at different heights
  have hmark : ∀ x ∈ (arcBand 1 fun p => 1 / 2 - p.1) '' bandRect ∪
      halfPlaneBall '' standardAnnulus, x.1 ∈ markedPair →
      (x.2 = 1 / 2 ∧ x.1 = pt 0 (-1)) ∨ (x.2 = -1 / 2 ∧ x.1 = pt 0 1) := by
    intro x hx hxB
    have hxbd : x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
      rw [mem_boundary_thickened_iff]
      rcases hxB with e | e <;> rw [e, pt_val_zero, max_self]
    rcases hbd x hx hxbd with ⟨h2, hlt⟩ | ⟨h2, hlt⟩
    · refine Or.inl ⟨h2, ?_⟩
      rcases hxB with e | e
      · exact e
      · rw [e, pt_val_one] at hlt
        norm_num at hlt
    · refine Or.inr ⟨h2, ?_⟩
      rcases hxB with e | e
      · rw [e, pt_val_one] at hlt
        norm_num at hlt
      · exact e
  have hprod : (g (0, 0)).2 * (g (1, 0)).2 < 0 := by
    rw [hconst S₀ hS₀ hS₀pre _ h0 _ hqS, hconst S₁ hS₁ hS₁pre _ h1 _ hq'S]
    rcases hmark q hq hqB with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hmark q' hq' hq'B with ⟨f, f'⟩ | ⟨f, f'⟩
    · exact absurd (Prod.ext (e'.trans f'.symm) (e.trans f.symm)) hne
    · rw [e, f]; norm_num
    · rw [e, f]; norm_num
    · exact absurd (Prod.ext (e'.trans f'.symm) (e.trans f.symm)) hne
  -- the bottom side of the disc lies in the descending band
  have hHk : IsClosed ((arcBand 1 fun p => 1 / 2 - p.1) '' bandRect) :=
    ((show IsCompact bandRect from isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (contMDiffOn_arcBand one_pos contDiffOn_descent).continuousOn).isClosed
  have hAn : IsClosed (halfPlaneBall '' standardAnnulus) :=
    (isCompact_standardAnnulus.image isOrientedBall_halfPlaneBall.1.continuous).isClosed
  have hPsub : g '' (Icc (0 : ℝ) 1 ×ˢ {0}) ⊆ (arcBand 1 fun p => 1 / 2 - p.1) '' bandRect := by
    have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
      exact ⟨hx, z0⟩
    have hPpre : IsPreconnected (g '' (Icc (0 : ℝ) 1 ×ˢ {0})) :=
      (isPreconnected_Icc.prod isPreconnected_singleton).image _ (hcont.mono hsub)
    have hcover : g '' (Icc (0 : ℝ) 1 ×ˢ {0}) ⊆ (arcBand 1 fun p => 1 / 2 - p.1) '' bandRect ∪
        halfPlaneBall '' standardAnnulus := by
      rintro _ ⟨⟨x, y⟩, ⟨hx, rfl : y = 0⟩, rfl⟩
      exact hbot x hx
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hPpre _ _ hHk hAn hcover
      (by rw [disjoint_arcBand_descent_annulus.inter_eq, inter_empty]) with hP | hP
    · exact hP
    · obtain ⟨p, -, hp⟩ := hP ⟨(0, 0), ⟨z0, rfl⟩, rfl⟩
      have := hwall (0, 0) ⟨z0, z0⟩ (Or.inl rfl)
      rw [← hp] at this
      exact absurd this (halfPlaneBall_notMem_boundary p)
  -- the disc does not meet the closed band
  have hoff : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g p ∉ halfPlaneBall '' standardAnnulus := by
    intro p hp hgp
    have h2 := hPsub (hinter ⟨⟨p, hp, rfl⟩, Or.inr hgp⟩)
    exact Set.disjoint_left.1 disjoint_arcBand_descent_annulus h2 hgp
  -- the boundary of the disc winds around the closed band
  refine Complex.false_of_continuousOn_square (G := fun p => claspWinding (g p))
    (continuous_claspWinding.comp_continuousOn hcont) (fun p hp h0 => ?_) (fun t ht => ?_)
    (fun p hp hside => ?_) ?_
  · refine hoff p hp (mem_annulus_of_eq_zero ?_ ?_)
    · have := congrArg Complex.im h0
      rw [claspWinding_im, Complex.zero_im, neg_eq_zero] at this
      exact this
    · have := congrArg Complex.re h0
      rw [claspWinding_re, Complex.zero_re, neg_eq_zero] at this
      exact this
  · obtain ⟨⟨t', s⟩, hp, e⟩ := hPsub ⟨(t, 0), ⟨ht, rfl⟩, rfl⟩
    rw [Complex.mem_slitPlane_iff, claspWinding_re, claspWinding_im, ← e]
    obtain ⟨k0, k1⟩ := arcBand_one_val (ζ := fun p => 1 / 2 - p.1) hp.1 hp.2
    by_cases ht' : t' = 1 / 2
    · left
      subst ht'
      have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
        rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      have hcos : Real.cos (Real.pi * (1 / 2)) = 0 := by
        rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      rw [k0, k1, hsin, hcos]
      nlinarith [hp.2.1, hp.2.2]
    · right
      show -(1 / 2 - t') ≠ 0
      intro h
      exact ht' (by linarith)
  · rw [Complex.mem_slitPlane_iff]
    left
    have hx := mem_boundary_thickened_iff.1 (hwall p hp hside)
    rw [Complex.neg_re, claspWinding_re, hx]
    norm_num
  · simp only [claspWinding_im]
    linarith [hprod]

end Skein.HalfPlaneBand
