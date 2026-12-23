/-
The frontier of a convex set of hyperbolic space has area near each point away from a carrier.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Euclidean
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Klein
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Area of the frontier of a convex set

Let `P` be a closed convex set of hyperbolic 3-space and `T` a connected subset of `P` whose
closed convex hull comes within a small distance of every point of `P`.  Near every point of the
frontier of `P` there is either a universal amount of area of the frontier or a point of `T`.

If the space is too thin at the point for the first case, the points of `P` at a fixed distance
lie in two narrow opposite cones, and `T` cannot stay on one side.

## Main results

* `LowDimensionalTopology.le_hausdorffMeasure_frontier_or_exists_dist_le`
-/

open MeasureTheory Metric Set Hyperbolic Hyperbolic.UpperHalfSpace Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

/-- A set is closed under betweenness: it contains every point between two of its points. -/
theorem convex_image_klein {P : Set UpperHalfSpace}
    (hP : ∀ a ∈ P, ∀ b ∈ P, ∀ u, dist a u + dist u b = dist a b → u ∈ P) :
    Convex ℝ (klein '' P) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ v hv
  obtain ⟨u, rfl, hu⟩ := exists_between_of_mem_segment hv
  exact ⟨u, hP a ha b hb u hu, rfl⟩

/-- The hyperbolic tangent exceeds `3/4` from distance one on. -/
theorem dist_le_one_of_norm_klein_le {q : UpperHalfSpace} (h : ‖klein q‖ ≤ 3 / 4) :
    dist basePoint q ≤ 1 := by
  rw [norm_klein_eq_tanh, tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos _), sinh_eq, cosh_eq] at h
  set d := dist basePoint q with hd
  by_contra hlt
  have he : exp d * exp (-d) = 1 := by rw [← exp_add]; simp
  have h1 : exp 1 < exp d := exp_lt_exp.2 (not_le.1 hlt)
  have h2 := Real.exp_one_gt_d9
  have h3 : 7 < exp d * exp d := by nlinarith
  nlinarith [exp_pos (-d), exp_pos d]

/-- The case of the base point. -/
theorem le_hausdorffMeasure_frontier_or_exists_dist_le_basePoint {P T : Set UpperHalfSpace}
    (hP : ∀ a ∈ P, ∀ b ∈ P, ∀ u, dist a u + dist u b = dist a b → u ∈ P) (hPc : IsClosed P)
    (hTP : T ⊆ P) (hT : IsPreconnected T)
    (hgen : ∀ C : Set UpperHalfSpace, IsClosed C →
      (∀ a ∈ C, ∀ b ∈ C, ∀ u, dist a u + dist u b = dist a b → u ∈ C) → T ⊆ C →
        ∀ p ∈ P, ∃ q ∈ C, dist p q ≤ 1 / 6)
    (hx : basePoint ∈ frontier P) :
    ENNReal.ofReal (1 / 160000) ≤ μH[2] (frontier P ∩ closedBall basePoint 1) ∨
      ∃ t ∈ T, dist basePoint t ≤ 1 := by
  have hxP : basePoint ∈ P := hPc.frontier_subset hx
  have hK := convex_image_klein hP
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ klein '' P := ⟨basePoint, hxP, klein_basePoint⟩
  by_cases hfat : ∃ y ∈ klein '' P, ∃ z ∈ klein '' P,
      ‖y‖ = 1 / 2 ∧ ‖z‖ = 1 / 2 ∧ |⟪y, z⟫| ≤ 1 / 5
  · obtain ⟨y, hy, z, hz, hy2, hz2, hyz⟩ := hfat
    left
    have hF : ∀ p ∈ klein '' P, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, w ∉ klein '' P →
        ∃ f ∈ klein '' frontier P, f ∈ segment ℝ p w := by
      rintro _ ⟨a, ha, rfl⟩ w hw hwP
      rw [mem_ball_zero_iff] at hw
      obtain ⟨b, rfl⟩ := exists_klein_eq hw
      obtain ⟨f, hf, hfs⟩ :=
        exists_frontier_klein_mem_segment ha fun hb => hwP ⟨b, hb, rfl⟩
      exact ⟨klein f, ⟨f, hf, rfl⟩, hfs⟩
    have hout : (0 : EuclideanSpace ℝ (Fin 3)) ∉ interior (klein '' P) := by
      intro h
      refine hx.2 (interior_maximal (fun p hp => ?_)
        ((isOpen_interior (s := klein '' P)).preimage lipschitzWith_klein.continuous) ?_)
      · obtain ⟨p', hp', he⟩ := interior_subset (s := klein '' P) hp
        exact klein_injective he ▸ hp'
      · rwa [mem_preimage, klein_basePoint]
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel (EuclideanSpace ℝ (Fin 3))
    have : BorelSpace (EuclideanSpace ℝ (Fin 3)) := ⟨rfl⟩
    have h := le_hausdorffMeasure_of_triangle hK hF h0 hout hy hz hy2 hz2 hyz
    have hsub : klein '' frontier P ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4) ⊆
        klein '' (frontier P ∩ closedBall basePoint 1) := by
      rintro _ ⟨⟨f, hf, rfl⟩, hfb⟩
      rw [mem_closedBall_zero_iff] at hfb
      refine ⟨f, ⟨hf, ?_⟩, rfl⟩
      rw [mem_closedBall, dist_comm]
      exact dist_le_one_of_norm_klein_le hfb
    have hle := (h.trans (measure_mono hsub)).trans
      (lipschitzWith_klein.hausdorffMeasure_image_le (d := 2) (by norm_num) _)
    have h4 : ((2 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) = 4 := by
      rw [ENNReal.rpow_two]; norm_num
    rw [h4] at hle
    have h5 : ENNReal.ofReal (1 / 40000) = 4 * ENNReal.ofReal (1 / 160000) := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [h5] at hle
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 hle
  · right
    push Not at hfat
    by_contra hno
    push Not at hno
    -- points of `T` have coordinates outside the ball of radius `1/2`
    have hhalf : ∀ t ∈ T, (1 / 2 : ℝ) ≤ ‖klein t‖ := by
      intro t ht
      by_contra h
      exact absurd (dist_le_one_of_norm_klein_le (q := t) (by linarith)) (not_le.2 (hno t ht))
    set nrm : UpperHalfSpace → EuclideanSpace ℝ (Fin 3) := fun t =>
        (1 / (2 * ‖klein t‖)) • klein t with hnrm
    have hscale : ∀ t ∈ T, nrm t ∈ klein '' P ∧ ‖nrm t‖ = 1 / 2 := by
      intro t ht
      have := hhalf t ht
      have hle : 1 / (2 * ‖klein t‖) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      refine ⟨hK.smul_mem_of_zero_mem h0 ⟨t, hTP ht, rfl⟩ ⟨by positivity, hle⟩, ?_⟩
      rw [hnrm, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · obtain ⟨q, hq, -⟩ := hgen ∅ isClosed_empty (fun _ h => h.elim) Subset.rfl _ hxP
      exact hq
    obtain ⟨hy0, hy0n⟩ := hscale t₀ ht₀
    set y₀ := nrm t₀ with hy₀
    have hne : ∀ t ∈ T, 1 / 5 < |⟪y₀, klein t⟫| := by
      intro t ht
      obtain ⟨hy, hyn⟩ := hscale t ht
      have h := hfat y₀ hy0 (nrm t) hy hy0n hyn
      have := hhalf t ht
      rw [hnrm] at h
      simp only [real_inner_smul_right, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ 1 / (2 * ‖klein t‖) by positivity)] at h
      rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at h
      nlinarith [abs_nonneg ⟪y₀, klein t⟫]
    have hpos0 : 1 / 5 < ⟪y₀, klein t₀⟫ := by
      have h := hne t₀ ht₀
      rwa [abs_of_nonneg (by
        rw [hy₀, hnrm, real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity)] at h
    have hcont : Continuous fun t : UpperHalfSpace => ⟪y₀, klein t⟫ :=
      continuous_const.inner lipschitzWith_klein.continuous
    set C : Set UpperHalfSpace := {q | 1 / 5 ≤ ⟪y₀, klein q⟫} with hC
    have hTC : T ⊆ C := by
      intro t ht
      by_contra hlt
      rw [hC, mem_ofPred_eq, not_le] at hlt
      have himg := (hT.image _ hcont.continuousOn).Icc_subset (mem_image_of_mem _ ht)
        (mem_image_of_mem _ ht₀)
      obtain ⟨s, hs, hs'⟩ := himg (⟨le_rfl, by linarith⟩ :
        ⟪y₀, klein t⟫ ∈ Icc ⟪y₀, klein t⟫ ⟪y₀, klein t₀⟫)
      rcases lt_abs.1 (hne t ht) with h | h
      · linarith
      · obtain ⟨r, hr, hr'⟩ := himg (⟨by linarith, by linarith⟩ :
          (0 : ℝ) ∈ Icc ⟪y₀, klein t⟫ ⟪y₀, klein t₀⟫)
        have := hne r hr
        simp only at hr'
        rw [hr'] at this
        norm_num at this
    have hCconv : ∀ a ∈ C, ∀ b ∈ C, ∀ u, dist a u + dist u b = dist a b → u ∈ C :=
      fun a ha b hb u hu => (convex_halfSpace_ge (r := (1 / 5 : ℝ))
        ⟨fun v w => inner_add_right y₀ v w, fun c v => real_inner_smul_right y₀ v c⟩).segment_subset
          ha hb (klein_mem_segment_of_between hu)
    obtain ⟨q, hq, hqd⟩ := hgen C (isClosed_le continuous_const hcont) hCconv hTC _ hxP
    have h1 : ‖klein q‖ ≤ 2 * (1 / 6) := by
      have := lipschitzWith_klein.dist_le_mul basePoint q
      rw [klein_basePoint, dist_zero_left, NNReal.coe_ofNat] at this
      linarith
    have h2 := abs_real_inner_le_norm y₀ (klein q)
    rw [hy0n] at h2
    have h3 : 1 / 5 ≤ ⟪y₀, klein q⟫ := hq
    linarith [le_abs_self ⟪y₀, klein q⟫]

/-- **The frontier dichotomy.**  Near a point of the frontier of a closed convex set there is a
universal amount of area of the frontier, or a point of a connected set that spans the convex
set. -/
theorem le_hausdorffMeasure_frontier_or_exists_dist_le {P T : Set UpperHalfSpace}
    (hP : ∀ a ∈ P, ∀ b ∈ P, ∀ u, dist a u + dist u b = dist a b → u ∈ P) (hPc : IsClosed P)
    (hTP : T ⊆ P) (hT : IsPreconnected T)
    (hgen : ∀ C : Set UpperHalfSpace, IsClosed C →
      (∀ a ∈ C, ∀ b ∈ C, ∀ u, dist a u + dist u b = dist a b → u ∈ C) → T ⊆ C →
        ∀ p ∈ P, ∃ q ∈ C, dist p q ≤ 1 / 6)
    {x : UpperHalfSpace} (hx : x ∈ frontier P) :
    ENNReal.ofReal (1 / 160000) ≤ μH[2] (frontier P ∩ closedBall x 1) ∨
      ∃ t ∈ T, dist x t ≤ 1 := by
  obtain ⟨g, hg⟩ := exists_isometryEquiv_basePoint x
  have hgf : g '' frontier P = frontier (g '' P) := g.toHomeomorph.image_frontier P
  have hconv : ∀ {A : Set UpperHalfSpace} (e : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (∀ a ∈ A, ∀ b ∈ A, ∀ u, dist a u + dist u b = dist a b → u ∈ A) →
      ∀ a ∈ e '' A, ∀ b ∈ e '' A, ∀ u, dist a u + dist u b = dist a b → u ∈ e '' A := by
    rintro A e hA _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ u hu
    refine ⟨e.symm u, hA a ha b hb _ ?_, e.apply_symm_apply u⟩
    rwa [← e.dist_eq a, ← e.dist_eq _ b, ← e.dist_eq a b, e.apply_symm_apply]
  have hgen' : ∀ C : Set UpperHalfSpace, IsClosed C →
      (∀ a ∈ C, ∀ b ∈ C, ∀ u, dist a u + dist u b = dist a b → u ∈ C) → g '' T ⊆ C →
        ∀ p ∈ g '' P, ∃ q ∈ C, dist p q ≤ 1 / 6 := by
    rintro C hC hCv hTC _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := hgen (g ⁻¹' C) (hC.preimage g.continuous)
      (fun a ha b hb u hu => hCv _ ha _ hb _ (by rwa [g.dist_eq, g.dist_eq, g.dist_eq]))
      (image_subset_iff.1 hTC) p hp
    exact ⟨g q, hq, by rwa [g.dist_eq]⟩
  rcases le_hausdorffMeasure_frontier_or_exists_dist_le_basePoint (hconv g hP)
      (g.toHomeomorph.isClosed_image.2 hPc) (image_mono hTP)
      (hT.image g g.continuous.continuousOn) hgen'
      (by rw [← hgf, ← hg]; exact mem_image_of_mem g hx) with h | ⟨_, ⟨t, ht, rfl⟩, htd⟩
  · left
    rwa [← hgf, ← hg, ← g.image_closedBall, ← image_inter g.injective,
      g.hausdorffMeasure_image] at h
  · exact Or.inr ⟨t, ht, by rwa [← hg, g.dist_eq] at htd⟩

end LowDimensionalTopology
