/-
The surface of a book is folded along its middle page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DoubledCircles
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Whisker

/-!
# The fold of the surface of a book

The surface of a tube with tunnels in a page is symmetric in this page.  Folded along the page it is
its lower half.  So a symmetric set that does not separate the surface does not separate the part
between the page and the page of the parallel either.

## Main definitions and results

* `FurtherProofs.ContactClass.BookFrame.IsDoubledSet`: the symmetric sets.
* `FurtherProofs.ContactClass.BookFrame.exists_lastBand`: a band about the last lower circle with
  one side over the page and one below it.
* `FurtherProofs.ContactClass.BookFrame.isPreconnected_bottom_diff`: the part below the page is
  connected off a symmetric set.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Metric
open FarFloer.LensSpace Diag
open Isotopy (IsBand)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} (B : BookFrame S)

/-- A set of the surface that is its own mirror image and consists of arcs of meridians off the half
of the pages about the tunnels. -/
structure IsDoubledSet (Z : Set B.Surface) : Prop where
  mirror_mem : ∀ p ∈ Z, ∀ q, B.inclusion q = mirror ρ B.turn (B.inclusion p) → q ∈ Z
  meridian_mem : ∀ (a : ℝ) (u v : Circle) (p q : B.Surface), 0 ≤ (u : ℂ).re → 0 ≤ (v : ℂ).re →
    B.inclusion p = B.tube 0 (a, (u : ℂ)) → B.inclusion q = B.tube 0 (a, (v : ℂ)) → p ∈ Z → q ∈ Z

/-- The angle of the pages is continuous on the surface. -/
theorem continuous_angle : Continuous fun p => ρ (B.inclusion p) := by
  have := X.t2Space
  exact B.isPageTunnels.continuousOn.comp_continuous B.isEmbedding_inclusion.continuous
    fun p => B.isCollar.mem_complement _

/-- The angle of the pages has modulus one on the surface. -/
theorem norm_angle (p : B.Surface) : ‖ρ (B.inclusion p)‖ = 1 :=
  B.isPageTunnels.norm_eq_one _ (B.isCollar.mem_complement _)

/-- The points of the surface off the half of the pages about the tunnels. -/
theorem exists_eq_tube {p : B.Surface} (hp : 0 ≤ (ρ (B.inclusion p)).re) :
    ∃ a : ℝ, B.inclusion p = B.tube 0 (a, ρ (B.inclusion p)) := by
  rcases B.exists_inclusion_eq p with ⟨⟨a, s, h⟩, -⟩ | ⟨i, v, -, h⟩
  · refine ⟨a, ?_⟩
    rw [h, B.backTube_eq_rimPoint, B.angle_rimPoint, rimPoint]
  · rw [h, B.angle_tunnel, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hp
    linarith [Real.cos_arctan_pos (v 0)]

/-- The torus off the half of the pages about the tunnels lies on the surface. -/
theorem exists_inclusion_eq_tube (a : ℝ) {w : ℂ} (hw : ‖w‖ = 1) (hre : 0 ≤ w.re) :
    ∃ p, B.inclusion p = B.tube 0 (a, w) := by
  have h0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  have e : B.tube 0 (a, w) = backTube B.tube 0 (a, -conj w) := by
    rw [backTube_apply, map_neg, Complex.conj_conj, neg_neg]
  rw [← mem_range, B.range_inclusion]
  refine Or.inl ⟨e ▸ (backTube B.tube).apply_mem_boundaryTorus_iff.2 ⟨rfl, by simpa using hw⟩,
    fun hm => ?_⟩
  obtain ⟨i, v, -, h⟩ := mem_iUnion.1 hm
  have h1 := B.isPageTunnels.angle_tube a w h0
  rw [← h, B.angle_tunnel, hw, Complex.ofReal_one, div_one] at h1
  rw [← h1, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hre
  linarith [Real.cos_arctan_pos (v 0)]

/-- The angle over the page as a real number. -/
theorem angle_eq (p : B.Surface) :
    ρ (B.inclusion p) = -(Circle.exp (pageAngle ρ (B.inclusion p)) : ℂ) := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (-ρ (B.inclusion p))
  rw [norm_neg, B.norm_angle, Complex.ofReal_one, one_mul] at h1
  rw [pageAngle, Circle.coe_exp, h1, neg_neg]

/-- The angle of the mirror image of a point. -/
theorem angle_mirror (p : B.Surface) :
    ρ (mirror ρ B.turn (B.inclusion p)) = conj (ρ (B.inclusion p)) := by
  have h3 := B.isPageTunnels.isPageTurn.2.2.2 (-2 * pageAngle ρ (B.inclusion p)) (B.inclusion p)
    (B.isCollar.mem_complement _)
  rw [mirror, h3, B.angle_eq, mul_neg, ← Circle.coe_mul, ← Circle.exp_add, map_neg,
    ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  congr 3
  ring

/-- The surface is symmetric. -/
theorem exists_eq_mirror {p : B.Surface} (hp : (ρ (B.inclusion p)).re ≤ 0) :
    ∃ q, B.inclusion q = mirror ρ B.turn (B.inclusion p) ∧
      mirror ρ B.turn (B.inclusion q) = B.inclusion p := by
  have := X.t2Space
  have hne : pageAngle ρ (B.inclusion p) ≠ π := fun h => by
    rw [pageAngle, Complex.arg_eq_pi_iff, Complex.neg_re] at h
    linarith
  have hbody : tunnelBody (backTube B.tube) B.tunnel = tunnelBody B.tube B.tunnel := by
    rw [tunnelBody, tunnelBody, closedTube_backTube]
  have hr : range B.inclusion = frontier (tunnelBody B.tube B.tunnel) := by
    rw [← hbody, ← B.isCollar.range_level]
    exact B.toLevel.surjective.range_comp _
  obtain ⟨q, hq⟩ := hr.ge (mirror_mem_frontier B.isPageTunnels (hr.le (mem_range_self p))
    (B.isCollar.mem_complement _) hne)
  exact ⟨q, hq, hq ▸ (pageAngle_mirror B.isPageTunnels (B.isCollar.mem_complement _) hne).2⟩

/-- **The half of the surface below the page** is the image of a fold of the surface. -/
theorem isPreconnected_half_diff {Z : Set B.Surface} (hZ : IsPreconnected Zᶜ)
    (hm : B.IsDoubledSet Z) :
    IsPreconnected ({p | (ρ (B.inclusion p)).re ≤ 0 ∧ 0 ≤ (ρ (B.inclusion p)).im} \ Z) := by
  have := X.t2Space
  have h := B.isPageTunnels
  have hι := B.isEmbedding_inclusion.continuous
  obtain ⟨f, hf⟩ : ∃ f : B.Surface → X.carrier, f = fun p =>
    B.turn (-2 * max 0 (pageAngle ρ (B.inclusion p))) (B.inclusion p) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : B.Surface → X.carrier, g = fun p =>
    B.turn (π / 2 - Complex.arg (ρ (B.inclusion p))) (B.inclusion p) := ⟨_, rfl⟩
  have hgt : ∀ p, 0 ≤ (ρ (B.inclusion p)).re → ∃ a,
      B.inclusion p = B.tube 0 (a, ρ (B.inclusion p)) ∧ g p = B.tube 0 (a, Complex.I) :=
    fun p hp => by
      obtain ⟨a, ha⟩ := B.exists_eq_tube hp
      refine ⟨a, ha, ?_⟩
      have h1 := Complex.norm_mul_exp_arg_mul_I (ρ (B.inclusion p))
      rw [B.norm_angle, Complex.ofReal_one, one_mul] at h1
      have h2 := h.turn_tube (π / 2 - Complex.arg (ρ (B.inclusion p))) a (ρ (B.inclusion p))
        (B.norm_angle p).le
      rw [← ha] at h2
      rw [hg]
      simp only
      rw [h2]
      congr 2
      nth_rw 2 [← h1]
      rw [Circle.coe_exp, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel,
        Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hsl : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ w.re → w ∈ Complex.slitPlane := fun w hw hre => by
    rw [Complex.mem_slitPlane_iff]
    by_contra! hn
    obtain ⟨h1, h2⟩ := hn
    rw [show w = 0 from Complex.ext (h1.antisymm hre) h2, norm_zero] at hw
    exact zero_ne_one hw
  have hf0 : ∀ p, (ρ (B.inclusion p)).re ≤ 0 → 0 ≤ (ρ (B.inclusion p)).im → f p = B.inclusion p :=
    fun p hp hp' => by
      have h1 : pageAngle ρ (B.inclusion p) ≤ 0 := by
        rcases hp'.lt_or_eq with h0 | h0
        · exact (Complex.arg_neg_iff.2 (by simpa using h0)).le
        · exact (Complex.arg_eq_zero_iff.2 ⟨by simpa using hp, by simpa using h0.symm⟩).le
      rw [hf]
      simp only
      rw [max_eq_left h1, mul_zero]
      exact h.isPageTurn.2.1 _
  have hf1 : ∀ p, (ρ (B.inclusion p)).im ≤ 0 → f p = mirror ρ B.turn (B.inclusion p) :=
    fun p hp => by
      rw [hf, mirror]
      simp only
      rw [max_eq_right (show 0 ≤ pageAngle ρ (B.inclusion p) from
        Complex.arg_nonneg_iff.2 (by rwa [Complex.neg_im, neg_nonneg]))]
  have hc : Continuous fun p => if (ρ (B.inclusion p)).re ≤ 0 then f p else g p := by
    refine continuous_if_le (Complex.continuous_re.comp B.continuous_angle) continuous_const
      (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_
    · rw [hf]
      refine h.isPageTurn.1.continuousAt.comp_continuousWithinAt (ContinuousWithinAt.prodMk ?_
        hι.continuousWithinAt)
      refine (continuousAt_const.mul (continuousAt_const.max ?_)).continuousWithinAt
      exact (Complex.continuousAt_arg (hsl _ (by rw [norm_neg, B.norm_angle])
        (by simpa using hp))).comp (f := fun p => -ρ (B.inclusion p))
          B.continuous_angle.neg.continuousAt
    · rw [hg]
      refine h.isPageTurn.1.continuousAt.comp_continuousWithinAt (ContinuousWithinAt.prodMk ?_
        hι.continuousWithinAt)
      refine (continuousAt_const.sub ?_).continuousWithinAt
      exact (Complex.continuousAt_arg (hsl _ (B.norm_angle p) hp)).comp
        (f := fun p => ρ (B.inclusion p)) B.continuous_angle.continuousAt
    · obtain ⟨a, ha, hga⟩ := hgt p hp.ge
      have h1 : (ρ (B.inclusion p)).im = 1 ∨ (ρ (B.inclusion p)).im = -1 := by
        have h2 := Complex.sq_norm (ρ (B.inclusion p))
        rw [B.norm_angle, Complex.normSq_apply, hp] at h2
        exact mul_self_eq_one_iff.1 (by linarith)
      rcases h1 with h1 | h1
      · have h2 : ρ (B.inclusion p) = Complex.I := Complex.ext hp h1
        rw [hf0 p hp.le (by rw [h1]; exact zero_le_one), hga, ha, h2]
      · have h2 : ρ (B.inclusion p) = -Complex.I :=
          Complex.ext (by simpa using hp) (by simpa using h1)
        have h3 : Complex.exp ((-2 * pageAngle ρ (B.inclusion p) : ℝ) * Complex.I) = -1 := by
          rw [pageAngle, h2, neg_neg, Complex.arg_I, neg_mul, mul_div_cancel₀ _ two_ne_zero,
            Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [hf1 p (by rw [h1]; norm_num), hga, mirror, ha, h.turn_tube _ _ _ (B.norm_angle p).le,
          ← ha, Circle.coe_exp, h3, h2, neg_mul, one_mul, neg_neg]
  have key : B.inclusion '' ({p | (ρ (B.inclusion p)).re ≤ 0 ∧ 0 ≤ (ρ (B.inclusion p)).im} \ Z) =
      (fun p => if (ρ (B.inclusion p)).re ≤ 0 then f p else g p) '' Zᶜ := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, ⟨hp, hpZ⟩, rfl⟩
      exact ⟨p, hpZ, (if_pos hp.1).trans (hf0 p hp.1 hp.2)⟩
    · rintro _ ⟨p, hpZ, rfl⟩
      simp only
      split_ifs with hp
      · rcases le_total 0 (ρ (B.inclusion p)).im with h0 | h0
        · exact ⟨p, ⟨⟨hp, h0⟩, hpZ⟩, (hf0 p hp h0).symm⟩
        · obtain ⟨q, hq, hqp⟩ := B.exists_eq_mirror hp
          have h1 : ρ (B.inclusion q) = conj (ρ (B.inclusion p)) := by rw [hq, B.angle_mirror]
          refine ⟨q, ⟨⟨?_, ?_⟩, fun hqZ => hpZ (hm.mirror_mem q hqZ p hqp.symm)⟩,
            hq.trans (hf1 p h0).symm⟩
          · rwa [h1, Complex.conj_re]
          · rwa [h1, Complex.conj_im, neg_nonneg]
      · rw [not_le] at hp
        obtain ⟨a, ha, hga⟩ := hgt p hp.le
        obtain ⟨q, hq⟩ := B.exists_inclusion_eq_tube a Complex.norm_I (by simp)
        have h1 : ρ (B.inclusion q) = Complex.I := by
          rw [hq, h.angle_tube _ _ Complex.I_ne_zero, Complex.norm_I, Complex.ofReal_one, div_one]
        refine ⟨q, ⟨⟨?_, ?_⟩, fun hqZ => hpZ (hm.meridian_mem a
          ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩
          ⟨_, mem_sphere_zero_iff_norm.2 (B.norm_angle p)⟩ q p Complex.I_re.ge hp.le hq ha hqZ)⟩,
          hq.trans hga.symm⟩
        · rw [h1, Complex.I_re]
        · rw [h1, Complex.I_im]
          exact zero_le_one
  rw [← B.isEmbedding_inclusion.isInducing.isPreconnected_image, key]
  exact hZ.image _ hc.continuousOn

/-- A point of the surface over the page. -/
theorem angle_eq_neg_one_iff {p : B.Surface} (hp : (ρ (B.inclusion p)).re ≤ 0) :
    ρ (B.inclusion p) = -1 ↔ (ρ (B.inclusion p)).im = 0 := by
  refine ⟨fun h => by rw [h]; simp, fun h => Complex.ext ?_ (by rw [h]; simp)⟩
  have h1 := Complex.sq_norm (ρ (B.inclusion p))
  rw [B.norm_angle, Complex.normSq_apply, h] at h1
  rcases mul_self_eq_one_iff.1 (show (ρ (B.inclusion p)).re * (ρ (B.inclusion p)).re = 1 by
    linarith) with h2 | h2
  · linarith
  · rw [h2]
    simp

/-- **A band about the last lower circle**: one side lies below the page, the other over it. -/
theorem exists_lastBand : ∃ (N : ℝ × ℝ → B.Surface) (κ : ℝ), IsBand N ∧ κ ≠ 0 ∧
    (∀ p, ρ (B.inclusion p) = -1 → ∃ s, N (s, 0) = p) ∧
    ∀ p : ℝ × ℝ, |p.2| < 1 → (ρ (B.inclusion (N p))).re ≤ 0 ∧
      (0 < (ρ (B.inclusion (N p))).im ↔ 0 < κ * p.2) := by
  have := X.t2Space
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have h := B.isPageTunnels
  have hι := B.isEmbedding_inclusion.continuous
  obtain ⟨c, hc⟩ : ∃ c, c = B.lower (Fin.last B.number) := ⟨_, rfl⟩
  have hcs : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := hc ▸
    (B.isUpperBands.isRadialBands.isRadial_lower (Fin.last _)).isSmoothEmbedding (Fin.last _)
  have hcm : ∀ p, p ∈ range c ↔ ρ (B.inclusion p) = -1 := hc ▸ B.isUpperBands.mem_last_iff
  have hK : IsClosed {p : B.Surface | 0 ≤ (ρ (B.inclusion p)).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp B.continuous_angle)
  obtain ⟨N, hN, hN0, hNK, hNc⟩ := exists_isBand_of_circles (α := fun _ : Unit => c)
    (fun _ => hcs) (fun i j hij => absurd (Subsingleton.elim i j) hij) hK fun _ =>
      disjoint_left.2 fun p hp hpK => by
        rw [mem_ofPred_eq, (hcm p).1 hp] at hpK
        norm_num at hpK
  replace hN := hN ()
  replace hN0 := hN0 ()
  replace hNK := hNK ()
  replace hNc := hNc () ()
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ, f = fun p => (ρ (B.inclusion (N () p))).im := ⟨_, rfl⟩
  have hfc : Continuous f := hf ▸ Complex.continuous_im.comp
    (B.continuous_angle.comp hN.contMDiff.continuous)
  have hre : ∀ p : ℝ × ℝ, |p.2| < 1 → (ρ (B.inclusion (N () p))).re ≤ 0 := fun p hp =>
    (not_le.1 (hNK p hp)).le
  have hf0 : ∀ p : ℝ × ℝ, |p.2| < 1 → (f p = 0 ↔ p.2 = 0) := fun p hp => by
    rw [hf, ← B.angle_eq_neg_one_iff (hre p hp), ← hcm, hNc p hp]
    simp
  -- the mirror image of a point near the circle
  obtain ⟨t, ht, p', hp', he⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ p' : ℝ × ℝ, |p'.2| < 1 ∧
      f p' = -f (0, t) := by
    obtain ⟨U, hU, hUO⟩ := B.isEmbedding_inclusion.isInducing.isOpen_iff.1
      (hN.isOpen_image (isOpen_univ.prod isOpen_Ioo) fun p (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) =>
        abs_lt.2 hp.2)
    have h1 : ρ (B.inclusion (N () (0, 0))) = -1 := (hcm _).1 ⟨_, (hN0 0).symm⟩
    have h2 : ContinuousAt (fun q => mirror ρ B.turn (B.inclusion q)) (N () (0, 0)) := by
      refine h.isPageTurn.1.continuousAt.comp (f := fun q : B.Surface =>
        (-2 * pageAngle ρ (B.inclusion q), B.inclusion q)) ((continuousAt_const.mul ?_).prodMk
          hι.continuousAt)
      exact (Complex.continuousAt_arg (by rw [h1, neg_neg]; exact Complex.one_mem_slitPlane)).comp
        (f := fun q => -ρ (B.inclusion q)) B.continuous_angle.neg.continuousAt
    have h3 : mirror ρ B.turn (B.inclusion (N () (0, 0))) ∈ U := by
      rw [mirror, pageAngle, h1, neg_neg, Complex.arg_one, mul_zero, h.isPageTurn.2.1,
        ← mem_preimage, hUO]
      exact mem_image_of_mem _ ⟨mem_univ _, by simp⟩
    have h4 : ContinuousAt (fun t : ℝ => N () (0, t)) 0 :=
      (hN.contMDiff.continuous.comp (Continuous.prodMk_right 0)).continuousAt
    have h5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), mirror ρ B.turn (B.inclusion (N () (0, t))) ∈ U :=
      mem_nhdsWithin_of_mem_nhds (h4.eventually (h2.eventually (hU.mem_nhds h3)))
    obtain ⟨t, ht, ht'⟩ := (h5.and (Ioo_mem_nhdsGT one_pos)).exists
    obtain ⟨q, hq, -⟩ := B.exists_eq_mirror (hre (0, t) (abs_lt.2 ⟨by linarith [ht'.1], ht'.2⟩))
    rw [← hq, ← mem_preimage, hUO] at ht
    obtain ⟨p', hp', rfl⟩ := ht
    refine ⟨t, ht', p', abs_lt.2 hp'.2, ?_⟩
    rw [hf]
    simp only
    rw [hq, B.angle_mirror, Complex.conj_im]
  -- the sides
  have hsg : ∀ a b : ℝ, Ioo a b ⊆ Ioo (-1) 1 → 0 ∉ Ioo a b → ∀ p q : ℝ × ℝ, p.2 ∈ Ioo a b →
      q.2 ∈ Ioo a b → 0 < f p → 0 < f q := fun a b hab h0 p q hp hq hfp => by
    by_contra! hfq
    obtain ⟨r, hr, hr0⟩ := (isPreconnected_univ.prod isPreconnected_Ioo).intermediate_value
      (show q ∈ univ ×ˢ Ioo a b from ⟨mem_univ _, hq⟩) (show p ∈ univ ×ˢ Ioo a b from
        ⟨mem_univ _, hp⟩) hfc.continuousOn ⟨hfq, hfp.le⟩
    exact h0 ((hf0 r (abs_lt.2 (hab hr.2))).1 hr0 ▸ hr.2)
  have hup : ∀ p q : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 → q.2 ∈ Ioo (0 : ℝ) 1 → 0 < f p → 0 < f q :=
    hsg 0 1 (Ioo_subset_Ioo_left (by norm_num)) fun h => lt_irrefl 0 h.1
  have hdown : ∀ p q : ℝ × ℝ, p.2 ∈ Ioo (-1 : ℝ) 0 → q.2 ∈ Ioo (-1 : ℝ) 0 → 0 < f p → 0 < f q :=
    hsg (-1) 0 (Ioo_subset_Ioo_right (by norm_num)) fun h => lt_irrefl 0 h.2
  have hκ : f (0, t) ≠ 0 := fun h0 =>
    ht.1.ne' ((hf0 (0, t) (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩)).1 h0)
  have hp'2 : p'.2 ∈ Ioo (-1 : ℝ) 0 := by
    refine ⟨(abs_lt.1 hp').1, ?_⟩
    by_contra! h0
    rcases h0.eq_or_lt with h0 | h0
    · rw [(hf0 p' hp').2 h0.symm] at he
      exact hκ (neg_eq_zero.1 he.symm)
    · have h1 := hup p' (0, t) ⟨h0, (abs_lt.1 hp').2⟩ ht
      have h2 := hup (0, t) p' ht ⟨h0, (abs_lt.1 hp').2⟩
      rcases hκ.lt_or_gt with h3 | h3
      · linarith [h1 (by linarith)]
      · linarith [h2 h3]
  refine ⟨N (), f (0, t), hN, hκ, fun p hp => ?_, fun p hp => ⟨hre p hp, ?_⟩⟩
  · obtain ⟨u, rfl⟩ := (hcm p).2 hp
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact ⟨s, hN0 s⟩
  · have hfp : (ρ (B.inclusion (N () p))).im = f p := by rw [hf]
    rw [hfp]
    rcases lt_trichotomy p.2 0 with h0 | h0 | h0
    · have h1 := hdown p p' ⟨(abs_lt.1 hp).1, h0⟩ hp'2
      have h2 := hdown p' p hp'2 ⟨(abs_lt.1 hp).1, h0⟩
      rw [he] at h1 h2
      exact ⟨fun h3 => mul_pos_of_neg_of_neg (neg_pos.1 (h1 h3)) h0,
        fun h3 => h2 (neg_pos.2 (neg_of_mul_pos_left h3 h0.le))⟩
    · rw [(hf0 p hp).2 h0, h0, mul_zero]
    · rw [mul_pos_iff_of_pos_right h0]
      exact ⟨hup _ _ ⟨h0, (abs_lt.1 hp).2⟩ ht, hup _ _ ht ⟨h0, (abs_lt.1 hp).2⟩⟩

/-- **The open half of the surface below the page** is connected off a symmetric set that does not
separate the surface. -/
theorem isPreconnected_openHalf_diff {Z : Set B.Surface} (hZc : IsClosed Z) (hZ : IsPreconnected Zᶜ)
    (hm : B.IsDoubledSet Z) :
    IsPreconnected ({p | (ρ (B.inclusion p)).re ≤ 0 ∧ 0 < (ρ (B.inclusion p)).im} \ Z) := by
  obtain ⟨N, κ, hN, hκ, hN0, hNs⟩ := B.exists_lastBand
  obtain ⟨E, hE⟩ : ∃ E, E = {p | (ρ (B.inclusion p)).re ≤ 0 ∧ 0 ≤ (ρ (B.inclusion p)).im} \ Z :=
    ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = {p | (ρ (B.inclusion p)).re ≤ 0 ∧ 0 < (ρ (B.inclusion p)).im} \ Z :=
    ⟨_, rfl⟩
  have hpre : IsPreconnected E := hE ▸ B.isPreconnected_half_diff hZ hm
  -- a point over the page
  have key : ∀ p ∈ E, p ∉ E' → ∃ A ⊆ E', IsPreconnected A ∧ p ∈ closure A ∧
      ∃ O ∈ 𝓝 p, O ∩ E' ⊆ A := fun p hp hp' => by
    rw [hE] at hp
    rw [hE'] at hp'
    have h1 : (ρ (B.inclusion p)).im = 0 := by
      by_contra h0
      exact hp' ⟨⟨hp.1.1, lt_of_le_of_ne hp.1.2 (Ne.symm h0)⟩, hp.2⟩
    obtain ⟨s, rfl⟩ := hN0 p ((B.angle_eq_neg_one_iff hp.1.1).2 h1)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (hN.contMDiff.continuous.continuousAt.eventually (hZc.isOpen_compl.mem_nhds hp.2))
    obtain ⟨w, hw, hwε, hw1⟩ : ∃ w, 0 < w ∧ w ≤ ε ∧ w ≤ 1 :=
      ⟨min ε 1, lt_min hε one_pos, min_le_left _ _, min_le_right _ _⟩
    obtain ⟨a, b, hab, h0⟩ : ∃ a b, (∀ t, t ∈ Ioo a b ↔ t ∈ Ioo (-w) w ∧ 0 < κ * t) ∧
        (0 : ℝ) ∈ closure (Ioo a b) := by
      rcases hκ.lt_or_gt with h | h
      · refine ⟨-w, 0, fun t => ?_, ?_⟩
        · exact ⟨fun ht => ⟨⟨ht.1, ht.2.trans hw⟩, mul_pos_of_neg_of_neg h ht.2⟩,
            fun ht => ⟨ht.1.1, neg_of_mul_pos_right ht.2 h.le⟩⟩
        · rw [closure_Ioo (neg_neg_of_pos hw).ne]
          exact right_mem_Icc.2 (neg_neg_of_pos hw).le
      · refine ⟨0, w, fun t => ?_, ?_⟩
        · rw [mul_pos_iff_of_pos_left h]
          exact ⟨fun ht => ⟨⟨(neg_neg_of_pos hw).trans ht.1, ht.2⟩, ht.1⟩,
            fun ht => ⟨ht.2, ht.1.2⟩⟩
        · rw [closure_Ioo hw.ne]
          exact left_mem_Icc.2 hw.le
    have hbox : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (s - w) (s + w) → q.2 ∈ Ioo (-w) w → N q ∉ Z :=
      fun q h1 h2 => hball q (by
        rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo, zero_sub, zero_add]
        exact ⟨Ioo_subset_Ioo (by linarith) (by linarith) h1,
          Ioo_subset_Ioo (by linarith) (by linarith) h2⟩)
    have h1w : ∀ t ∈ Ioo (-w) w, |t| < 1 := fun t ht => (abs_lt.2 ht).trans_le hw1
    have hs : s ∈ Ioo (s - w) (s + w) := ⟨sub_lt_self _ hw, lt_add_of_pos_right _ hw⟩
    refine ⟨N '' (Ioo (s - w) (s + w) ×ˢ Ioo a b), ?_, (isPreconnected_Ioo.prod
      isPreconnected_Ioo).image _ hN.contMDiff.continuous.continuousOn, ?_,
      N '' (Ioo (s - w) (s + w) ×ˢ Ioo (-w) w), (hN.isOpen_image (isOpen_Ioo.prod isOpen_Ioo)
        fun q hq => h1w _ hq.2).mem_nhds (mem_image_of_mem _ ⟨hs, neg_neg_of_pos hw, hw⟩), ?_⟩
    · rw [hE']
      rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      obtain ⟨h2, h3⟩ := (hab _).1 hq2
      exact ⟨⟨(hNs q (h1w _ h2)).1, (hNs q (h1w _ h2)).2.2 h3⟩, hbox q hq1 h2⟩
    · refine map_mem_closure (f := fun t : ℝ => N (s, t)) (hN.contMDiff.continuous.comp
        (Continuous.prodMk_right s)) h0 fun t ht => mem_image_of_mem _ ⟨hs, ht⟩
    · rw [hE']
      rintro _ ⟨⟨q, ⟨hq1, hq2⟩, rfl⟩, hq⟩
      exact mem_image_of_mem _ ⟨hq1, (hab _).2 ⟨hq2, (hNs q (h1w _ hq2)).2.1 hq.1.2⟩⟩
  rw [← hE', ← compl_compl E']
  refine isPreconnected_compl_of_subset_closure (W := Eᶜ) ?_ (by rwa [compl_compl]) ?_ ?_
  · rw [compl_subset_compl, hE, hE']
    exact sdiff_subset_sdiff_left fun p hp => ⟨hp.1, hp.2.le⟩
  · rw [compl_compl, compl_compl]
    intro p hp
    by_cases hp' : p ∈ E'
    · exact subset_closure hp'
    · obtain ⟨A, hA, -, hpA, -⟩ := key p hp hp'
      exact closure_mono hA hpA
  · intro p hp' hp
    obtain ⟨A, hA, hA', -, O, hO, hOA⟩ := key p (not_not.1 hp) hp'
    exact ⟨A, by rwa [compl_compl], hA', O, hO, by rwa [compl_compl]⟩

/-- **The bottom is connected** off a symmetric set that does not separate the surface. -/
theorem isPreconnected_bottom_diff {Z : Set B.Surface} (hZc : IsClosed Z) (hZ : IsPreconnected Zᶜ)
    (hm : B.IsDoubledSet Z) :
    IsPreconnected ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0} \ Z) := by
  have hπ := Real.pi_pos
  have hs := B.isUpperBands.angle_mem
  obtain ⟨E, hE⟩ : ∃ E, E = {p | (ρ (B.inclusion p)).re ≤ 0 ∧ 0 < (ρ (B.inclusion p)).im} \ Z :=
    ⟨_, rfl⟩
  have hpre : IsPreconnected E := hE ▸ B.isPreconnected_openHalf_diff hZc hZ hm
  obtain ⟨D, hD⟩ : ∃ D, D = {p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0} \ Z := ⟨_, rfl⟩
  have hED : E ⊆ D := by
    rw [hE, hD]
    refine sdiff_subset_sdiff_left fun p hp => ⟨?_, Complex.arg_neg_iff.2 (by simpa using hp.2)⟩
    have h1 : |pageAngle ρ (B.inclusion p)| ≤ π / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.2 (by rw [Complex.neg_re, neg_nonneg]; exact hp.1)
    linarith [(abs_le.1 h1).1, hs.1]
  have key : ∀ p ∈ D, ∃ J ⊆ D, p ∈ J ∧ IsPreconnected J ∧ (J ∩ E).Nonempty :=
    fun p hp => by
      by_cases hpE : p ∈ E
      · exact ⟨{p}, singleton_subset_iff.2 hp, rfl, isPreconnected_singleton, p, rfl, hpE⟩
      rw [hD] at hp ⊢
      have h1 : 0 < (ρ (B.inclusion p)).im := by
        simpa using Complex.arg_neg_iff.1 (show Complex.arg (-ρ (B.inclusion p)) < 0 from hp.1.2)
      have h2 : 0 < (ρ (B.inclusion p)).re := by
        by_contra! hn
        exact hpE (hE ▸ ⟨⟨hn, h1⟩, hp.2⟩)
      obtain ⟨a, ha⟩ := B.exists_eq_tube h2.le
      obtain ⟨θ, hθ⟩ : ∃ θ, θ = pageAngle ρ (B.inclusion p) := ⟨_, rfl⟩
      have hθb : θ ∈ Ioo (-B.angle) 0 := hθ ▸ hp.1
      have hρθ : ρ (B.inclusion p) = -(Circle.exp θ : ℂ) := by rw [hθ, ← B.angle_eq]
      have hθ2 : θ ≤ -(π / 2) := by
        by_contra! hn
        rw [hρθ, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h2
        linarith [Real.cos_pos_of_mem_Ioo ⟨hn, hθb.2.trans (half_pos hπ)⟩]
      have hre : ∀ s ∈ Icc θ (-(π / 2)), 0 ≤ (-(Circle.exp s : ℂ)).re := fun s hs' => by
        rw [Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, neg_nonneg, ← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs'.2])
          (by linarith [hs'.1, hθb.1, hs.2])
      have hpa : B.inclusion p = rimPoint B.tube (a, θ) := by rw [rimPoint, ← hρθ, ← ha]
      have hZJ : ∀ s ∈ Icc θ (-(π / 2)), ∀ q, B.inclusion q = rimPoint B.tube (a, s) → q ∉ Z :=
        fun s hs' q hq hqZ =>
          hp.2 (hm.meridian_mem a (-Circle.exp s) (-Circle.exp θ) q p (hre s hs')
            (hre θ (left_mem_Icc.2 hθ2)) hq hpa hqZ)
      have hl : ∀ s ∈ Icc θ (-(π / 2)), ∃ q, B.inclusion q = rimPoint B.tube (a, s) := fun s hs' =>
        B.exists_inclusion_eq_tube a (by simp) (hre s hs')
      refine ⟨{q | ∃ s ∈ Icc θ (-(π / 2)), B.inclusion q = rimPoint B.tube (a, s)}, ?_,
        ⟨θ, left_mem_Icc.2 hθ2, hpa⟩, ?_, ?_⟩
      · rintro q ⟨s, hs', hq⟩
        refine ⟨?_, hZJ s hs' q hq⟩
        rw [mem_ofPred_eq, hq, pageAngle_rimPoint B.isPageTunnels
          ⟨by linarith [hs'.1, hθb.1, hs.2], by linarith [hs'.2]⟩]
        exact ⟨hθb.1.trans_le hs'.1, by linarith [hs'.2]⟩
      · rw [← B.isEmbedding_inclusion.isInducing.isPreconnected_image]
        have h3 : B.inclusion '' {q | ∃ s ∈ Icc θ (-(π / 2)),
            B.inclusion q = rimPoint B.tube (a, s)} =
              (fun s => rimPoint B.tube (a, s)) '' Icc θ (-(π / 2)) := by
          refine subset_antisymm ?_ ?_
          · rintro _ ⟨q, ⟨s, hs', hq⟩, rfl⟩
            exact ⟨s, hs', hq.symm⟩
          · rintro _ ⟨s, hs', rfl⟩
            obtain ⟨q, hq⟩ := hl s hs'
            exact ⟨q, ⟨s, hs', hq⟩, hq⟩
        rw [h3]
        exact isPreconnected_Icc.image _
          (continuous_rimPoint.comp (Continuous.prodMk_right a)).continuousOn
      · obtain ⟨q, hq⟩ := hl _ (right_mem_Icc.2 hθ2)
        have h3 : ρ (B.inclusion q) = Complex.I := by
          rw [hq, B.angle_rimPoint, Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
            Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I,
            neg_neg]
        refine ⟨q, ⟨_, right_mem_Icc.2 hθ2, hq⟩, hE ▸ ⟨⟨?_, ?_⟩, hZJ _ (right_mem_Icc.2 hθ2) q hq⟩⟩
        · rw [h3, Complex.I_re]
        · rw [h3, Complex.I_im]
          exact one_pos
  rw [← hD]
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨J, hJ, hxJ, hJc, hJE⟩ := key x hx
  obtain ⟨J', hJ', hyJ, hJc', hJE'⟩ := key y hy
  refine ⟨J ∪ (E ∪ J'), union_subset hJ (union_subset hED hJ'), Or.inl hxJ, Or.inr (Or.inr hyJ),
    IsPreconnected.union' (hJE.mono (inter_subset_inter_right _ subset_union_left)) hJc
      (IsPreconnected.union' ?_ hpre hJc')⟩
  rwa [inter_comm]

end FurtherProofs.ContactClass.BookFrame

end
