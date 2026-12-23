import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.CriticalCount
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.RimArc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChainLevels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.LevelSlide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.PositionedAt
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.RegularTurn

/-!
# Moving the levels of a chain

A level of a chain, also one in position for a rim, may be moved a little: near it the levels are
as regular, meet the knot as often, have the same index and the same bigons. As almost every
level is transversal to a given rim and off its points on the sutures, the levels of a chain may
be taken so.

## Main results

* `Canon.Sutured.ncard_sphereImage_inter_level`
* `Canon.Sutured.IsPositionedAt.eventually`, `Canon.Sutured.IsLevelChain.eventually`
* `Canon.Sutured.IsLevelChain.exists_nudged`
-/

noncomputable section

open Set Metric Filter Function Topology MeasureTheory
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {P : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The points of the knot on a level, counted along its parameters. -/
theorem ncard_sphereImage_inter_level (K : Knot) (c : ℝ) :
    (K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard = levelCount K c := by
  have himage : sphereCurve K '' {t ∈ Ico (0 : ℝ) 1 | height K t = c} =
      K.1.sphereImage ∩ levelHeight ⁻¹' {c} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
      exact ⟨range_sphereCurve K ▸ mem_range_self t, ht⟩
    · rintro x ⟨hx, hxc⟩
      rw [← range_sphereCurve K] at hx
      obtain ⟨t, rfl⟩ := hx
      have hp : sphereCurve K (Int.fract t) = sphereCurve K t := by
        rw [Int.fract, ← mul_one (⌊t⌋ : ℝ), (periodic_sphereCurve K).sub_int_mul_eq]
      exact ⟨Int.fract t, ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
        (congrArg levelHeight hp).trans hxc⟩, hp⟩
  rw [levelCount, ← himage, InjOn.ncard_image]
  exact fun s hs t ht h => eq_of_sphereCurve_eq h
    (abs_lt.2 ⟨by linarith [hs.1.1, ht.1.2], by linarith [hs.1.2, ht.1.1]⟩)

/-- Within a window the levels near one meet the knot as often. -/
theorem Window.eventually_ncard_level (W : Window K) {r : ℝ} (hr : r ∈ Ioo W.low W.high) :
    ∀ᶠ c in 𝓝 r, (K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard =
      (K.1.sphereImage ∩ levelHeight ⁻¹' {r}).ncard := by
  have hgood : ∀ u ∈ Ioo W.low W.high, ∀ s, height K s - u = 0 →
      deriv (fun t => height K t - u) s ≠ 0 := fun u hu s hs h0 => by
    rw [deriv_sub_const] at h0
    have hper : Periodic (deriv (height K)) 1 := fun y => by
      rw [← deriv_comp_add_const, show (fun z => height K (z + 1)) = height K from
        funext (periodic_height K)]
    refine W.noCritical u (Ioo_subset_Icc_self hu) ⟨Int.fract s,
      ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩, ?_⟩
    · rw [Int.fract, ← mul_one (⌊s⌋ : ℝ), hper.sub_int_mul_eq]
      exact h0
    · rw [Int.fract, ← mul_one (⌊s⌋ : ℝ), (periodic_height K).sub_int_mul_eq]
      linarith
  have h := Kontsevich.eventually_ncard_zeros_eq (g := fun u t => height K t - u)
    (((contDiff_height K).comp contDiff_snd).sub contDiff_fst) (U := Ioo W.low W.high)
    (fun u _ t => by simp only [periodic_height K t]) hgood hr
  rw [isOpen_Ioo.nhdsWithin_eq hr] at h
  filter_upwards [h] with c hc
  simpa [ncard_sphereImage_inter_level, levelCount, sub_eq_zero] using hc

/-- Near a level transversal to edge and sutures all are, with the same index, and without bigons
of edge and sutures when it has none. -/
private theorem eventually_levelIndex {r : ℝ} (hφ : P.IsSheet φ)
    (h : P.IsTransverseLevel φ levelHeight r) :
    ∀ᶠ c in 𝓝 r, P.IsTransverseLevel φ levelHeight c ∧
      P.levelIndex levelHeight c = P.levelIndex levelHeight r ∧
      (¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ levelHeight ⁻¹' {r}) →
        ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled)
          (P.edge ∩ levelHeight ⁻¹' {c})) ∧
      (¬ HasBigon (P.edge \ P.filled) (P.rim φ \ {x | P.IsParallelToFilled φ x})
          (P.edge ∩ levelHeight ⁻¹' {r}) →
        ¬ HasBigon (P.edge \ P.filled) (P.rim φ \ {x | P.IsParallelToFilled φ x})
          (P.edge ∩ levelHeight ⁻¹' {c})) := by
  filter_upwards [h.eventually hφ contMDiff_levelHeight,
    h.eventually_transport hφ contMDiff_levelHeight] with c hc ⟨f, g, htr, hkeep⟩
  refine ⟨hc, htr.index_eq, ?_⟩
  have hes : P.edge ⊆ P.side := fun x hx => (show P.height x = 0 from hx).ge
  have hg : ∀ {x}, x ∈ P.side → g x ∈ P.side := fun hx => htr.mapsTo_inv hx
  have hge : ∀ {x}, x ∈ P.edge → g x ∈ P.edge := fun hx => (htr.symm.mem_edge _ (hes hx)).2 hx
  have hgl : ∀ {x}, x ∈ P.edge → levelHeight x = c → levelHeight (g x) = r :=
    fun hx hxc => (htr.symm.mem_level _ (hes hx)).2 hxc
  have hgU : MapsTo g (P.edge \ P.filled) (P.edge \ P.filled) := fun x hx =>
    ⟨hge hx.1, fun h' => hx.2 ((htr.symm.mem_filled _ hx.1).1 h')⟩
  have hU : P.edge \ P.filled ⊆ P.side := sdiff_subset.trans hes
  have hgc : ContinuousOn g (P.edge \ P.filled) := htr.continuousOn_inv.mono hU
  have hgi : InjOn g (P.edge \ P.filled) := (htr.rightInvOn.injOn).mono hU
  refine ⟨fun hno hb => hno (hb.image hgc hgi hgU (fun x hx => ?_) fun x hx => ?_),
    fun hno hb => hno (hb.image hgc hgi hgU (fun x hx => ?_) fun x hx => ?_)⟩
  · exact ⟨(htr.symm.mem_sutures _ hx.1.1).2 hx.2.1, (hgU hx.1).2⟩
  · exact ⟨hge hx.1.1, hgl hx.1.1 hx.2.2⟩
  · have hxs := hes hx.1.1
    obtain ⟨h1, h2⟩ := hkeep _ (hg hxs)
    rw [htr.rightInvOn hxs] at h1 h2
    exact ⟨h1.1 hx.2.1, fun h' => hx.2.2 (h2.2 h')⟩
  · exact ⟨hge hx.1.1, hgl hx.1.1 hx.2.2⟩

/-- Near a level in position all levels are. -/
theorem IsPositionedAt.eventually {r : ℝ} (hφ : P.IsSheet φ)
    (hreg : P.IsRegularLevel levelHeight r)
    (hst : ∀ x, P.height x = 0 → P.sign x = 0 → levelHeight x = r → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, levelHeight y)) x))
    (hpos : IsPositionedAt P φ r) :
    ∀ᶠ c in 𝓝 r, IsPositionedAt P φ c := by
  filter_upwards [eventually_levelIndex hφ ⟨hreg, hst, hpos.rim, hpos.off_triple⟩]
    with c ⟨hc, _, hs, hr⟩
  exact ⟨hc.rim, hc.off_triple, hs hpos.sutures, hr hpos.no_bigon⟩

/-- Near a level of a chain all levels are as good. -/
theorem IsLevelChain.eventually {n : ℕ} {t : ℕ → ℝ} (h : IsLevelChain W P n t) {i : ℕ}
    (hi : i ≤ n) :
    ∀ᶠ c in 𝓝 (t i), P.IsRegularLevel levelHeight c ∧
      (∀ x, P.height x = 0 → P.sign x = 0 → levelHeight x = c → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, levelHeight y)) x)) ∧
      P.levelIndex levelHeight c ≤
        2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard : ℤ) - 4 ∧
      (¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled)
          (P.edge ∩ levelHeight ⁻¹' {t i}) →
        ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ levelHeight ⁻¹' {c})) := by
  -- the empty sheet
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hφ : P.IsSheet fun _ => -1 := ⟨contMDiff_const, fun x _ => by simp,
    fun x _ h => absurd h h1, fun x _ h => absurd h h1, fun x _ _ h => absurd h h1,
    fun x _ => h1⟩
  have hI : t i ∈ Ioo W.low W.high :=
    ⟨W.low_lt_bottom.trans (h.mem_Ioo hi).1, (h.mem_Ioo hi).2.trans W.top_lt_high⟩
  filter_upwards [eventually_levelIndex hφ ⟨h.regular i hi, h.sutures_transverse i hi,
      fun x _ h' => absurd h' h1, fun x _ _ h' => absurd h' h1⟩,
    W.eventually_ncard_level hI] with c ⟨hc, hind, hs, _⟩ hn
  exact ⟨hc.level, hc.sutures, by rw [hind, hn]; exact h.index_le i hi, hs⟩

/-- Almost every level is transversal to a rim and off its points on the sutures. -/
private theorem ae_transverse_rim (hφ : P.IsSheet φ) :
    ∀ᵐ c : ℝ, (∀ x, P.height x = 0 → φ x = 1 → levelHeight x = c → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, levelHeight y)) x)) ∧
      ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → levelHeight x ≠ c := by
  have hh := P.isCompactSide.contMDiff
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hd : ∀ {f : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  have h₁ := volume_image_nonsubmersive_eq_zero (hh.prodMk_space hI) isOpen_univ
    contMDiff_levelHeight.contMDiffOn
  have h₂ := volume_image_nonsubmersive_eq_zero (hh.prodMk_space (P.contMDiff_sign.prodMk_space hI))
    isOpen_univ contMDiff_levelHeight.contMDiffOn
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁, measure_eq_zero_iff_ae_notMem.1 h₂]
    with c hc₁ hc₂
  refine ⟨fun x hx h1 hxc => ?_, fun x hx hs h1 hxc => ?_⟩
  · by_contra hns
    refine hc₁ ⟨x, ⟨mem_univ x, by simp [hx, h1], hφ.transverse x hx h1, fun hs => hns ?_⟩, hxc⟩
    rintro ⟨a, b, e⟩
    obtain ⟨w, hw⟩ := hs ((a, b), e)
    have hw' := (mfderiv_pair_apply ((hd hh x).prodMk_space (hd hI x))
      (hd contMDiff_levelHeight x) w).symm.trans hw
    have hw₁ := (mfderiv_pair_apply (hd hh x) (hd hI x) w).symm.trans (congrArg Prod.fst hw')
    refine ⟨w, (mfderiv_pair_apply (hd hh x) ((hd hI x).prodMk_space (hd contMDiff_levelHeight x))
      w).trans (Prod.ext (congrArg Prod.fst hw₁ :) ?_)⟩
    exact (mfderiv_pair_apply (hd hI x) (hd contMDiff_levelHeight x) w).trans
      (Prod.ext (congrArg Prod.snd hw₁ :) (congrArg Prod.snd hw' :))
  · refine hc₂ ⟨x, ⟨mem_univ x, by simp [hx, hs, h1], hφ.transverse_sutures x hx hs h1,
      fun hsur => ?_⟩, hxc⟩
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ × ℝ) × ℝ := mfderiv (𝓡 3)
      𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) (fun y => ((P.height y, P.sign y, (φ y).im), levelHeight y)) x
    have := LinearMap.finrank_le_finrank_of_surjective (f := D.toLinearMap) hsur
    simp at this

/-- Levels of a chain may be moved, as little as one likes, so as to be transversal to a rim. -/
theorem IsLevelChain.exists_nudged {n : ℕ} {t : ℕ → ℝ} (h : IsLevelChain W P n t)
    (hφ : P.IsSheet φ)
    (hs : ∀ i ≤ n, ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled)
      (P.edge ∩ levelHeight ⁻¹' {t i})) :
    ∃ t' : ℕ → ℝ, IsLevelChain W P n t' ∧ ∀ i ≤ n,
      (∀ x, P.height x = 0 → φ x = 1 → levelHeight x = t' i → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, levelHeight y)) x)) ∧
      (∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → levelHeight x ≠ t' i) ∧
      ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled)
        (P.edge ∩ levelHeight ⁻¹' {t' i}) := by
  have hwiden : ∀ {σ a b : ℝ}, IsMonotoneSlab levelHeight P.height σ a b → a ≤ b → W.low ≤ a →
      b ≤ W.high → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        IsMonotoneSlab levelHeight P.height σ (a - δ) (b + δ) := fun {σ a b} hm hab ha hb => by
    obtain ⟨δ, hδ, hw⟩ := hm.exists_widen contMDiff_levelHeight P.isCompactSide.contMDiff
      (fun x hx => PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero (by
        have := W.neg_one_lt_low
        have := W.high_lt_one
        refine ne_of_lt ?_
        show levelHeight x ^ 2 < 1
        nlinarith [hx.1, hx.2])) hab
    filter_upwards [Ioc_mem_nhdsGT hδ] with δ' hδ'
    exact hw.mono (Icc_subset_Icc (by linarith [hδ'.2]) (by linarith [hδ'.2]))
  have hlow : W.low ≤ t 0 := (h.mem_Icc (Nat.zero_le n)).1
  have hhigh : t n ≤ W.high := (h.mem_Icc le_rfl).2
  choose! σ hσ hslab using h.slab
  obtain ⟨δ, ⟨⟨⟨⟨⟨hlo, hhi⟩, hmid⟩, hgap⟩, hbot⟩, htop⟩, hδ⟩ :=
    (((((((hwiden h.slab_low hlow le_rfl ((h.mem_Icc (Nat.zero_le n)).2)).and
      (hwiden h.slab_high hhigh (h.mem_Icc le_rfl).1 le_rfl)).and
      ((Filter.eventually_all_finset (Finset.range n)).2 fun i hi =>
        hwiden (hslab i (Finset.mem_range.1 hi)) (h.lt_succ i (Finset.mem_range.1 hi)).le
          (h.mem_Icc (Finset.mem_range.1 hi).le).1 (h.mem_Icc (Finset.mem_range.1 hi)).2)).and
      ((Filter.eventually_all_finset (Finset.range n)).2 fun i hi =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (half_pos
          (sub_pos.2 (h.lt_succ i (Finset.mem_range.1 hi))))))).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (sub_pos.2 h.bottom_lt)))).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (sub_pos.2 h.lt_top)))).and
      self_mem_nhdsWithin).exists
  replace hδ : (0 : ℝ) < δ := hδ
  have hpick : ∀ i, ∃ c, i ≤ n → |c - t i| < δ ∧
      ((∀ x, P.height x = 0 → φ x = 1 → levelHeight x = c → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, levelHeight y)) x)) ∧
      ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → levelHeight x ≠ c) ∧
      P.IsRegularLevel levelHeight c ∧
      (∀ x, P.height x = 0 → P.sign x = 0 → levelHeight x = c → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, levelHeight y)) x)) ∧
      P.levelIndex levelHeight c ≤
        2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard : ℤ) - 4 ∧
      ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ levelHeight ⁻¹' {c}) := by
    intro i
    by_cases hi : i ≤ n
    swap
    · exact ⟨0, fun h' => absurd h' hi⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.eventually hi)
    obtain ⟨c, hc, hae⟩ : ∃ c, c ∈ Metric.ball (t i) (min δ ε) ∧
        ((∀ x, P.height x = 0 → φ x = 1 → levelHeight x = c → Surjective
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, levelHeight y)) x)) ∧
        ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → levelHeight x ≠ c) := by
      by_contra! hno
      refine (Metric.measure_ball_pos volume (t i) (lt_min hδ hε)).ne'
        (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [ae_transverse_rim hφ] with c hc hcb
      obtain ⟨x, h1, h2, h3, h4⟩ := hno c hcb hc.1
      exact hc.2 x h1 h2 h3 h4
    rw [Metric.mem_ball, Real.dist_eq] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hball (show dist c (t i) < ε from by
      rw [Real.dist_eq]; exact hc.trans_le (min_le_right _ _))
    exact ⟨c, fun _ => ⟨hc.trans_le (min_le_left _ _), hae, h1, h2, h3, h4 (hs i hi)⟩⟩
  choose t' ht' using hpick
  have hnear : ∀ {i}, i ≤ n → t i - δ < t' i ∧ t' i < t i + δ := fun {i} hi => by
    have := abs_lt.1 (ht' i hi).1
    exact ⟨by linarith, by linarith⟩
  refine ⟨t', ⟨by linarith [(hnear (Nat.zero_le n)).1], by linarith [(hnear (le_refl n)).2],
    fun i hi => ?_, fun i hi => (ht' i hi).2.2.1, fun i hi => (ht' i hi).2.2.2.1,
    fun i hi => (ht' i hi).2.2.2.2.1, fun i hi => ⟨σ i, hσ i hi, ?_⟩, ?_, ?_⟩,
    fun i hi => ⟨(ht' i hi).2.1.1, (ht' i hi).2.1.2, (ht' i hi).2.2.2.2.2⟩⟩
  · linarith [(hnear hi.le).2, (hnear hi).1, hgap i (Finset.mem_range.2 hi)]
  · exact (hmid i (Finset.mem_range.2 hi)).mono
      (Icc_subset_Icc (hnear hi.le).1.le (hnear hi).2.le)
  · exact hlo.mono (Icc_subset_Icc (by linarith) (hnear (Nat.zero_le n)).2.le)
  · exact hhi.mono (Icc_subset_Icc (hnear le_rfl).1.le (by linarith))

end Canon.Sutured

end
