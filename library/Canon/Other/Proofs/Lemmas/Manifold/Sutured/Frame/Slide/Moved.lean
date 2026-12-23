import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.NullOffBands
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PushAcross
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Angle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Lines

/-!
# The frame moved by slides

In disjoint slide charts the translations carry the mouths beyond the top arcs. The frame carried
along has the slid cores off the sheet, stays transversal to it, keeps the free discs as sets
and gains on each ray one crossing with each suture that it is carried across. Along a line
`re z = c` the sheet and the sutures do not change while the moved discs cross it, as the moved
rays lean left everywhere.

## Main results

* `Canon.Sutured.Frame.exists_slid`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- **The frame after the slides**, and what it keeps. `G` is the translation in each chart and
`ψ` the change of the angle of `φ` along it. -/
theorem Frame.exists_slid {F : Frame O P} {φ : N → ℂ} (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
    (hoff : ∀ x ∈ discSet P F.core F.disc, x ∈ P.sutures → φ x ≠ 1)
    {ι : Type} [Fintype ι] {i : ι → Fin F.card} (hi : Injective i)
    {Λ : ι → ℝ} {A : ι → ℂ ≃L[ℝ] ℂ} {M Lv C : ι → Finset ℝ} {top r : ι → ℝ}
    {g : ι → ℝ × ℝ → ℝ} {a L : ι → ℝ → ℝ} {f : ι → OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : ∀ b, F.IsSlideChart φ (i b) (Λ b) (A b) (M b) (Lv b) (top b) (r b) (C b) (g b) (a b)
      (L b) (f b))
    (hd : Pairwise fun b b' => Disjoint (f b '' slideBox (Λ b)) (f b' '' slideBox (Λ b'))) :
    ∃ (F₂ : Frame O P) (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (σ : Fin F₂.card ≃ Fin F.card) (ψ : N → ℝ),
      Frame.KeepsHeight P P G ∧
      (∀ k x, F₂.core k x = F.core (σ k) (G.symm x)) ∧ (∀ k, F₂.label k = F.label (σ k)) ∧
      discSet P F₂.core F₂.disc = G '' discSet P F.core F.disc ∧
      (∀ x, (∀ b, x ∉ f b '' slideBox (Λ b)) → G x = x) ∧
      (∀ b, ∀ p ∈ slideBox (Λ b), G (f b p) ∈ f b '' slideBox (Λ b) ∧
        (2 ≤ |p.1.im| ∨ 3 / 4 ≤ p.2 → G (f b p) = f b p) ∧
        (0 ≤ p.2 → -(Λ b / 2) ≤ p.1.re → p.1.re ≤ 1 / 4 → -1 ≤ p.1.im → G (f b p) =
          f b (p.1 + ((L b p.2 * Real.smoothTransition (2 - p.1.im) : ℝ) : ℂ), p.2))) ∧
      ContinuousOn ψ P.side ∧ (∀ x ∈ P.side, G x = x → ψ x = 0) ∧
      (∀ x ∈ P.side, Complex.exp (ψ x * Complex.I) * φ x = φ (G x)) ∧
      (∀ b, ∀ p ∈ slideBox (Λ b), 0 ≤ p.2 → ∃ j, σ j = i b ∧
        (0 ≤ F₂.core j (f b p) ↔ ‖A b (p.1 - L b p.2)‖ ≤ 1) ∧
        (F₂.core j (f b p) = 0 ↔ ‖A b (p.1 - L b p.2)‖ = 1) ∧
        (∀ k ≠ j, F₂.core k (f b p) < 0) ∧
        (f b p ∈ discSet P F₂.core F₂.disc ↔ 1 ≤ ‖A b (p.1 - L b p.2)‖ ∧ 0 < p.1.im ∧
          ∃ m ∈ M b, p.1.re = -m * p.1.im + L b p.2 * Real.smoothTransition (2 - p.1.im))) ∧
      (∀ b j x, σ j = i b → P.height x = 0 → 0 ≤ F₂.core j x → x ∈ f b '' slideBox (Λ b)) ∧
      (∀ b k x, σ k = i b → 0 ≤ P.height x → 0 ≤ F₂.core k x → φ x ≠ 1) ∧
      (∀ x ∈ discSet P F₂.core F₂.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((φ y).im, (F₂.disc y).im)) x)) ∧
      (∀ x ∈ discSet P F₂.core F₂.disc, P.height x = 0 → φ x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, (φ y).im, (F₂.disc y).im)) x)) ∧
      (∀ x ∈ discSet P F₂.core F₂.disc, x ∈ P.sutures → φ x ≠ 1) ∧
      (∀ x, F₂.disc x = F.disc (G.symm x)) ∧ F₂.freeDiscs = F.freeDiscs ∧
      F₂.collarIndex = F.collarIndex + ∑ b, (C b).card * (M b).card ∧
      F₂.leading = (Finset.univ.val.map F.label, F₂.collarIndex, F.total,
        F.total - F.posDiscs.ncard, 2 * F.total - F.posRegions.ncard) ∧
      (F₂.IsNullOffBands φ → F.IsNullOffBands φ) := by
  classical
  set S := discSet P F.core F.disc
  choose gd K hK hKbox hfix hT2 hgtop hgform hread using fun b => (he b).exists_translation
  have hKs : ∀ b, K b ⊆ slideBox (Λ b) := fun b p hp =>
    ⟨(hKbox b hp).1.le, (hKbox b hp).2.1.le, (hKbox b hp).2.2.le⟩
  have hsgn : ∀ b, ∀ p ∈ (f b).source,
      (0 < P.height (f b p) ↔ 0 < p.2) ∧ (P.height (f b p) = 0 ↔ p.2 = 0) := fun b p hp =>
    ⟨(he b).isLevelChart.pos_iff p hp, (he b).isLevelChart.eq_zero_iff p hp⟩
  obtain ⟨G, hG, hGe, hGfix⟩ := exists_diffeomorph_keeping_sides_boxes (L := Prod.snd) f
    (fun b => (he b).isLevelChart.contMDiffOn) (fun b => (he b).isLevelChart.contMDiffOn_symm)
    hsgn gd hK hKs (fun b => (he b).box_subset) hfix
    (fun b p _ => by rw [hT2 b p]; exact ⟨Iff.rfl, Iff.rfl⟩) hd
  have hinv : ∀ x, G (G.symm x) = x := G.apply_symm_apply
  have hGs : KeepsHeight P P G.symm := fun x =>
    ⟨by simpa only [hinv] using (hG (G.symm x)).1.symm,
      by simpa only [hinv] using (hG (G.symm x)).2.symm⟩
  have hnn : ∀ b, ∀ p ∈ slideBox (Λ b), (0 ≤ P.height (f b p) ↔ 0 ≤ p.2) :=
    fun b p hp => (he b).nonneg_iff hp
  obtain ⟨ψ, hψc, hψfix, hψe⟩ := exists_angleChange hφ (fun b => zero_le_one.trans (he b).one_le)
    (fun b => (he b).box_subset) hd hnn (G := G) (T := fun b => gd b)
    (fun b => (gd b).continuous) hT2 hKbox hGe hGfix
  -- the inverse in the boxes
  have hq : ∀ b, ∀ p ∈ slideBox (Λ b), (gd b).symm p ∈ slideBox (Λ b) ∧
      G.symm (f b p) = f b ((gd b).symm p) := fun b p hp => by
    set q := (gd b).symm p
    have hgq : gd b q = p := (gd b).apply_symm_apply p
    have hqbox : q ∈ slideBox (Λ b) := by
      by_cases hqK : q ∈ K b
      · exact hKs b hqK
      · rwa [← hfix b q hqK, hgq]
    exact ⟨hqbox, (congrArg G.symm ((hGe b q hqbox).2.trans (congrArg (f b) hgq))).symm.trans
      (G.symm_apply_apply _)⟩
  have hout : ∀ x, (∀ b, x ∉ f b '' slideBox (Λ b)) → G x = x ∧ G.symm x = x := fun x hx =>
    have h := hGfix x fun b h' => hx b (image_mono (hKs b) h')
    ⟨h, (congrArg G.symm h.symm).trans (G.symm_apply_apply x)⟩
  have hnear : ∀ x, (∀ b, x ∉ f b '' K b) → ∀ᶠ y in 𝓝 x, G.symm y = y := fun x hx => by
    have hcl : IsClosed (⋃ b, f b '' K b) := isClosed_iUnion_of_finite fun b =>
      ((hK b).image_of_continuousOn
        ((f b).continuousOn.mono ((hKs b).trans (he b).box_subset))).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds (by simpa using hx)] with y hy
    exact (congrArg G.symm (hGfix y (by simpa using hy)).symm).trans (G.symm_apply_apply y)
  have hfree : ∀ D ∈ F.freeDiscs, ∀ x ∈ D, ∀ b, x ∉ f b '' slideBox (Λ b) := by
    rintro D ⟨hD, hns⟩ x hx b ⟨q, hqb, rfl⟩
    exact hns (F.eq_of_mem_discs hD hx ▸ (he b).mem_squares hqb (F.subset_discSet hD hx))
  have hfD : ∀ D ∈ F.freeDiscs, G.symm ⁻¹' D = D := fun D hD => by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have := (hout _ (hfree D hD _ hx)).1
      rw [hinv] at this
      exact this.symm ▸ hx
    · show G.symm x ∈ D
      rw [(hout x (hfree D hD x hx)).2]
      exact hx
  -- the moved frame in a box
  have hcore : ∀ b, ∀ p ∈ slideBox (Λ b), 0 ≤ p.2 →
      (0 ≤ F.core (i b) (G.symm (f b p)) ↔ ‖A b (p.1 - L b p.2)‖ ≤ 1) ∧
      (F.core (i b) (G.symm (f b p)) = 0 ↔ ‖A b (p.1 - L b p.2)‖ = 1) ∧
      (∀ k ≠ i b, F.core k (G.symm (f b p)) < 0) ∧
      (G.symm (f b p) ∈ S ↔ 1 ≤ ‖A b (p.1 - L b p.2)‖ ∧ 0 < p.1.im ∧
        ∃ m ∈ M b, p.1.re = -m * p.1.im + L b p.2 * smoothTransition (2 - p.1.im)) := by
    intro b p hp hp0
    rw [(hq b p hp).2]
    exact hread b p hp hp0
  have hmouth : ∀ k x, P.height x = 0 → 0 ≤ F.core k (G.symm x) → P.sign x ≠ 0 := by
    intro k x hx0 hk hs
    by_cases hx : ∃ b, x ∈ f b '' slideBox (Λ b)
    · obtain ⟨b, p, hp, rfl⟩ := hx
      have hp0 := (hsgn b p ((he b).box_subset hp)).2.1 hx0
      obtain ⟨h1, -, h3, -⟩ := hcore b p hp hp0.ge
      obtain rfl : k = i b := by_contra fun hne => (h3 k hne).not_ge hk
      have hc := (he b).one_lt_norm_of_mem (((he b).suture_iff p hp hp0).1 hs) (z := p.1) rfl
      rw [← hp0] at hc
      exact hc.not_ge (h1.1 hk)
    · push Not at hx
      exact F.mouth_off_sutures k x hx0 ((hout x hx).2 ▸ hk) hs
  -- lines on which sheet and sutures are constant
  have hopen : ∀ b, ∀ p ∈ K b, ∀ᶠ q in 𝓝 p, q ∈ slideBox (Λ b) := fun b p hp => by
    obtain ⟨h1, h2, h3⟩ := hKbox b hp
    filter_upwards [(Complex.continuous_re.comp continuous_fst).abs.continuousAt.eventually_lt
      continuousAt_const (show |p.1.re| < Λ b from h1),
      (Complex.continuous_im.comp continuous_fst).abs.continuousAt.eventually_lt
        continuousAt_const (show |p.1.im| < 3 from h2),
      continuous_snd.abs.continuousAt.eventually_lt continuousAt_const (show |p.2| < 1 from h3)]
      with q q1 q2 q3
    exact ⟨q1.le, q2.le, q3.le⟩
  have hline : ∀ b, ∀ p ∈ K b, ∀ᶠ s in 𝓝 (0 : ℝ), p + s • ((Complex.I, 0) : ℂ × ℝ) ∈
      slideBox (Λ b) := fun b p hp =>
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 p (by simp)).eventually
      (hopen b p hp)
  have hls : ∀ (p : ℂ × ℝ) (s : ℝ), (p + s • ((Complex.I, 0) : ℂ × ℝ)).1.re = p.1.re ∧
      (p + s • ((Complex.I, 0) : ℂ × ℝ)).2 = p.2 := fun p s => by simp
  set V : N → ℝ := fun y => (F.disc (G.symm y)).im
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ V :=
    (Complex.imCLM.contMDiff.comp F.contMDiff).comp G.symm.contMDiff
  have hdir : ∀ b, ∀ p ∈ K b, G.symm (f b p) ∈ S → 1 < ‖A b (p.1 - L b p.2)‖ →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) V (f b p)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f b) p ((Complex.I, 0) : ℂ × ℝ)) ≠ 0 := by
    intro b p hp hS h1
    have hp0 : 0 ≤ p.2 := (hnn b p (hKs b hp)).1 ((hGs.nonneg_iff _).1 hS.1.1)
    obtain ⟨-, ht, m, hm, hre⟩ := ((hcore b p (hKs b hp) hp0).2.2.2).1 hS
    refine mfderiv_line_ne_zero (he b).isLevelChart ((he b).box_subset (hKs b hp)) hV
      (mfderiv_comp_diffeo_ne_zero (Complex.imCLM.contMDiff.comp F.contMDiff) G.symm
        (F.regular _ hS)) (he b).contDiff_profile ((he b).slopes m hm).1
      ((he b).profile_mem _).1.1 hp0 hre ?_
    filter_upwards [hopen b p hp,
      (show Continuous fun q : ℂ × ℝ => ‖A b (q.1 - L b q.2)‖ from
        ((A b).continuous.comp (continuous_fst.sub (Complex.continuous_ofReal.comp
          ((he b).contDiff_profile.continuous.comp continuous_snd)))).norm).continuousAt
            |>.eventually_const_lt h1,
      (Complex.continuous_im.comp continuous_fst).continuousAt.eventually_const_lt
        (show 0 < p.1.im from ht)] with q hqb hq1 hqt hq0 hqre
    have := ((hcore b q hqb hq0).2.2.2).2 ⟨hq1.le, hqt, m, hm, hqre⟩
    simp [V, show F.disc (G.symm (f b q)) = 1 from this.2]
  have hsut : ∀ b, ∀ p ∈ K b, p.2 = 0 → p.1.re ∈ C b →
      ∀ᶠ s in 𝓝 (0 : ℝ), P.height (f b (p + s • ((Complex.I, 0) : ℂ × ℝ))) = 0 ∧
        P.sign (f b (p + s • ((Complex.I, 0) : ℂ × ℝ))) = 0 := fun b p hp hp0 hc => by
    filter_upwards [hline b p hp] with s hs
    obtain ⟨h1, h2⟩ := hls p s
    exact ⟨(hsgn b _ ((he b).box_subset hs)).2.2 (h2.trans hp0),
      ((he b).suture_iff _ hs (h2.trans hp0)).2 (h1.symm ▸ hc)⟩
  have hsheet : ∀ b, ∀ p ∈ K b, 0 ≤ p.2 → φ (f b p) = 1 →
      ∀ᶠ s in 𝓝 (0 : ℝ), (φ (f b (p + s • ((Complex.I, 0) : ℂ × ℝ)))).im = 0 :=
    fun b p hp hp0 h1 => by
    filter_upwards [hline b p hp] with s hs
    obtain ⟨h2, h3⟩ := hls p s
    rw [((he b).sheet_iff _ hs (h3.symm ▸ hp0)).2
      (by rw [h2, h3]; exact ((he b).sheet_iff p (hKs b hp) hp0).1 h1), Complex.one_im]
  have hhs := P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign
  have htrans : ∀ x, G.symm x ∈ S → P.height x = 0 → P.sign x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, V y)) x) := by
    intro x hxS hx0 hxs
    by_cases hx : ∃ b, x ∈ f b '' K b
    · obtain ⟨b, p, hp, rfl⟩ := hx
      have hp0 := (hsgn b p ((he b).box_subset (hKs b hp))).2.1 hx0
      have hc := ((he b).suture_iff p (hKs b hp) hp0).1 hxs
      refine surjective_mfderiv_clm_comp
        (G := fun y => ((P.height y, P.sign y), V y))
        (((hhs.prodMk_space hV) _).mdifferentiableAt (by simp))
        (L := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)))
        (fun w => ⟨((w.1, w.2.1), w.2.2), rfl⟩) ?_
      refine surjective_prodMk_of_apply_eq_zero ((hhs _).mdifferentiableAt (by simp))
        ((hV _).mdifferentiableAt (by simp)) (P.transverse _ hx0 (by simp [hxs]))
        (mfderiv_line_eq_zero (he b).isLevelChart ((he b).box_subset (hKs b hp)) hhs
          ((hsut b p hp hp0 hc).mono fun s hs => Prod.ext hs.1 hs.2))
        (hdir b p hp hxS (by rw [hp0]; exact (he b).one_lt_norm_of_mem hc rfl))
    · push Not at hx
      have hev := hnear x hx
      rw [EventuallyEq.mfderiv_eq (hev.mono fun y hy => by simp only [V, hy] :
        (fun y => (P.height y, P.sign y, V y)) =ᶠ[𝓝 x]
          fun y => (P.height y, P.sign y, (F.disc y).im))]
      exact F.transverse_sutures x (hev.self_of_nhds ▸ hxS) hx0 hxs
  have htwo : ∀ D ∈ F.freeDiscs, 2 ≤ (G.symm ⁻¹' D ∩ P.sutures).ncard := fun D hD => by
    rw [hfD D hD]
    obtain ⟨⟨x, hx, rfl⟩, hns⟩ := hD
    exact F.two_le_crossings x hx fun j => disjoint_left.2 fun y hy hy0 =>
      hns ⟨mem_image_of_mem _ hx, j, y, hy, hy0⟩
  set F₂ := F.pullback P G.symm hGs hmouth htrans htwo
  have hS₂ : ∀ x, x ∈ discSet P F₂.core F₂.disc ↔ G.symm x ∈ S := fun x =>
    and_congr_left' (and_congr_left' (hGs.nonneg_iff x).symm)
  -- the slid cores are off the sheet
  have hcores₂ : ∀ c k x, k = i c → 0 ≤ P.height x → 0 ≤ F.core k (G.symm x) → φ x ≠ 1 := by
    intro c k x hkc hx0 hk h1
    by_cases hx : ∃ b, x ∈ f b '' slideBox (Λ b)
    · obtain ⟨b, p, hp, rfl⟩ := hx
      have hp0 := (hnn b p hp).1 hx0
      obtain ⟨hk1, -, hk3, -⟩ := hcore b p hp hp0
      obtain rfl : k = i b := by_contra fun hne => (hk3 k hne).not_ge hk
      have h2 := ((he b).core_small _ (hk1.1 hk)).1
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      exact ((he b).clear p.2 ⟨hp0, (abs_le.1 hp.2.2).2⟩ p.1.re (by linarith)).1
        (((he b).sheet_iff p hp hp0).1 h1)
    · push Not at hx
      subst hkc
      rw [(hout x hx).2] at hk
      exact hx c ((he c).sections_subset x hx0 hk h1)
  have hgt : ∀ b, ∀ p ∈ slideBox (Λ b), G.symm (f b p) ∈ S → φ (f b p) = 1 →
      1 < ‖A b (p.1 - L b p.2)‖ := fun b p hp hpS h1 => by
    have hp0 : 0 ≤ p.2 := (hnn b p hp).1 ((hGs.nonneg_iff _).1 hpS.1.1)
    refine not_le.1 fun hle => hcores₂ b (i b) _ rfl ((hnn b p hp).2 hp0) ?_ h1
    exact ((hcore b p hp hp0).1).2 hle
  have hoff₂ : ∀ x, G.symm x ∈ S → x ∈ P.sutures → φ x ≠ 1 := by
    intro x hxS ⟨hx0, hxs⟩ h1
    by_cases hx : ∃ b, x ∈ f b '' K b
    · obtain ⟨b, p, hp, rfl⟩ := hx
      have hsrc := (he b).box_subset (hKs b hp)
      have hp0 := (hsgn b p hsrc).2.1 hx0
      have hW := P.isCompactSide.contMDiff.prodMk_space
        (P.contMDiff_sign.prodMk_space hφ.contMDiff_im)
      have hv := mfderiv_line_eq_zero (he b).isLevelChart hsrc hW
        (((hsut b p hp hp0 (((he b).suture_iff p (hKs b hp) hp0).1 hxs)).and
          (hsheet b p hp hp0.ge h1)).mono fun s hs => Prod.ext hs.1.1 (Prod.ext hs.1.2 hs.2))
      let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y).im)) (f b p)
      have hinj : Injective T :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T.toLinearMap)
          (by simp)).2 (hφ.transverse_sutures _ hx0 hxs h1)
      have hde := bijective_mfderiv_chart (he b).isLevelChart hsrc
      have h0 := hde.injective ((hinj (hv.trans (map_zero T).symm)).trans
        (map_zero (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f b) p)).symm)
      exact Complex.I_ne_zero (congrArg Prod.fst h0)
    · push Not at hx
      have hev := (hnear x hx).self_of_nhds
      exact hoff x (hev ▸ hxS) ⟨hx0, hxs⟩ h1
  have him := hφ.contMDiff_im
  have hhim := P.isCompactSide.contMDiff.prodMk_space him
  have htr₂ : ∀ x, G.symm x ∈ S → φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, V y)) x) := by
    intro x hxS h1
    by_cases hx : ∃ b, x ∈ f b '' K b
    · obtain ⟨b, p, hp, rfl⟩ := hx
      have hp0 : 0 ≤ p.2 := (hnn b p (hKs b hp)).1 ((hGs.nonneg_iff _).1 hxS.1.1)
      refine surjective_prodMk_of_apply_eq_zero ((him _).mdifferentiableAt (by simp))
        ((hV _).mdifferentiableAt (by simp)) ?_
        (mfderiv_line_eq_zero (he b).isLevelChart ((he b).box_subset (hKs b hp)) him
          (hsheet b p hp hp0 h1))
        (hdir b p hp hxS (hgt b p (hKs b hp) hxS h1))
      let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) (f b p)
      intro w
      obtain ⟨v, hv⟩ : ∃ v, T v ≠ 0 := by
        by_contra! h
        exact hφ.regular _ ((hGs.nonneg_iff _).1 hxS.1.1) h1 (ContinuousLinearMap.ext h)
      let w' : ℝ := w
      exact ⟨(w' / T v) • v,
        show T _ = w' by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    · push Not at hx
      have hev := hnear x hx
      rw [EventuallyEq.mfderiv_eq (hev.mono fun y hy => by simp only [V, hy] :
        (fun y => ((φ y).im, V y)) =ᶠ[𝓝 x] fun y => ((φ y).im, (F.disc y).im))]
      exact htr x (hev.self_of_nhds ▸ hxS) h1
  have htre₂ : ∀ x, G.symm x ∈ S → P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, V y)) x) := by
    intro x hxS hx0 h1
    by_cases hx : ∃ b, x ∈ f b '' K b
    · obtain ⟨b, p, hp, rfl⟩ := hx
      have hsrc := (he b).box_subset (hKs b hp)
      have hp0 := (hsgn b p hsrc).2.1 hx0
      refine surjective_mfderiv_clm_comp
        (G := fun y => ((P.height y, (φ y).im), V y))
        (((hhim.prodMk_space hV) _).mdifferentiableAt (by simp))
        (L := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)))
        (fun w => ⟨((w.1, w.2.1), w.2.2), rfl⟩) ?_
      refine surjective_prodMk_of_apply_eq_zero ((hhim _).mdifferentiableAt (by simp))
        ((hV _).mdifferentiableAt (by simp)) (hφ.transverse _ hx0 h1)
        (mfderiv_line_eq_zero (he b).isLevelChart hsrc hhim ?_)
        (hdir b p hp hxS (hgt b p (hKs b hp) hxS h1))
      filter_upwards [hline b p hp, hsheet b p hp hp0.ge h1] with s hs hs'
      exact Prod.ext ((hsgn b _ ((he b).box_subset hs)).2.2 ((hls p s).2.trans hp0)) hs'
    · push Not at hx
      have hev := hnear x hx
      rw [EventuallyEq.mfderiv_eq (hev.mono fun y hy => by simp only [V, hy] :
        (fun y => (P.height y, (φ y).im, V y)) =ᶠ[𝓝 x]
          fun y => (P.height y, (φ y).im, (F.disc y).im))]
      exact htre x (hev.self_of_nhds ▸ hxS) hx0 h1
  -- the new crossings
  choose T hTbox hT0 hTeq hTuniq using fun q : Σ b, ↥(C b ×ˢ M b) =>
    (he q.1).exists_crossing (Finset.mem_product.1 q.2.2).1 (Finset.mem_product.1 q.2.2).2
  set new : (Σ b, ↥(C b ×ˢ M b)) → N := fun q =>
    f q.1 ((q.2.1.1 : ℂ) + (T q : ℂ) * Complex.I, (0 : ℝ))
  have hnewS : ∀ q, G.symm (new q) ∈ S ∧ new q ∈ P.sutures ∧
      G.symm (new q) ∈ f q.1 '' slideBox (Λ q.1) := fun q => by
    obtain ⟨hc, hm⟩ := Finset.mem_product.1 q.2.2
    obtain ⟨hb', hbe⟩ := hq q.1 _ (hTbox q)
    refine ⟨((hcore q.1 _ (hTbox q) le_rfl).2.2.2).2 ⟨((he q.1).one_lt_norm_of_mem hc (by simp)).le,
      by simpa using hT0 q, q.2.1.2, hm, by simpa using (hTeq q).symm⟩, ⟨?_, ?_⟩,
      hbe ▸ mem_image_of_mem _ hb'⟩
    · exact (hsgn q.1 _ ((he q.1).box_subset (hTbox q))).2.2 rfl
    · exact ((he q.1).suture_iff _ (hTbox q) rfl).2 (by simpa using hc)
  have hold : ∀ x ∈ S ∩ P.sutures, ∀ b, x ∉ f b '' slideBox (Λ b) := by
    rintro x ⟨hxS, hxs⟩ b ⟨q, hqb, rfl⟩
    have hq0 := (hsgn b q ((he b).box_subset hqb)).2.1 hxs.1
    obtain ⟨-, ht, m, hm, hre⟩ := ((he b).disc_iff q hqb hq0.ge).1 hxS
    have hc := ((he b).sutures_between _ (((he b).suture_iff q hqb hq0).1 hxs.2)).1
    nlinarith [((he b).slopes m hm).1, hre]
  have hsplit : G.symm ⁻¹' (⋃₀ F.squares) ∩ P.sutures =
      (⋃₀ F.squares ∩ P.sutures) ∪ range new := by
    have hsqS : ⋃₀ F.squares ⊆ S := sUnion_subset fun D hD => F.subset_discSet hD.1
    ext x
    constructor
    · rintro ⟨hxD, hxs⟩
      by_cases hx : ∃ b, x ∈ f b '' slideBox (Λ b)
      · obtain ⟨b, p, hp, rfl⟩ := hx
        have hp0 := (hsgn b p ((he b).box_subset hp)).2.1 hxs.1
        have hc := ((he b).suture_iff p hp hp0).1 hxs.2
        obtain ⟨-, ht, m, hm, hre⟩ := ((hcore b p hp hp0.ge).2.2.2).1 (hsqS hxD)
        set q : Σ b, ↥(C b ×ˢ M b) := ⟨b, (p.1.re, m), Finset.mem_product.2 ⟨hc, hm⟩⟩
        refine .inr ⟨q, congrArg (f b) ?_⟩
        have hTt : T q = p.1.im :=
          (hTuniq q p.1.im (show _ = p.1.re by rw [hre, hp0])).symm
        exact Prod.ext (Complex.ext (by simp [q]) (by simp [hTt])) hp0.symm
      · push Not at hx
        rw [mem_preimage, (hout x hx).2] at hxD
        exact .inl ⟨hxD, hxs⟩
    · rintro (⟨hxD, hxs⟩ | ⟨q, rfl⟩)
      · exact ⟨show G.symm x ∈ ⋃₀ F.squares by rwa [(hout x (hold x ⟨hsqS hxD, hxs⟩)).2], hxs⟩
      · obtain ⟨h1, h2, ⟨p, hp, hpe⟩⟩ := hnewS q
        refine ⟨⟨_, (he q.1).mem_squares hp (hpe ▸ h1), ?_⟩, h2⟩
        rw [hpe]
        exact mem_connectedComponentIn h1
  have hnewinj : Injective new := by
    rintro ⟨b, ⟨⟨c, m⟩, hcm⟩⟩ ⟨b', ⟨⟨c', m'⟩, hcm'⟩⟩ h
    obtain rfl : b = b' := by_contra fun hne => disjoint_left.1 (hd hne)
      (mem_image_of_mem _ (hTbox ⟨b, ⟨(c, m), hcm⟩⟩))
      ⟨_, hTbox ⟨b', ⟨(c', m'), hcm'⟩⟩, h.symm⟩
    have h' := congrArg Prod.fst ((f b).injOn ((he b).box_subset (hTbox ⟨b, ⟨(c, m), hcm⟩⟩))
      ((he b).box_subset (hTbox ⟨b, ⟨(c', m'), hcm'⟩⟩)) h)
    obtain rfl : c = c' := by simpa using congrArg Complex.re h'
    have ht : T ⟨b, ⟨(c, m), hcm⟩⟩ = T ⟨b, ⟨(c, m'), hcm'⟩⟩ := by
      simpa using congrArg Complex.im h'
    have h1 := hTeq ⟨b, ⟨(c, m), hcm⟩⟩
    have h2 := hTeq ⟨b, ⟨(c, m'), hcm'⟩⟩
    simp only [← ht] at h1 h2
    obtain rfl : m = m' := by
      have hpos := hT0 ⟨b, ⟨(c, m), hcm⟩⟩
      nlinarith
    rfl
  have hcount : F₂.collarIndex = F.collarIndex + ∑ b, (C b).card * (M b).card := by
    rw [collarIndex_eq_ncard F, collarIndex_eq_ncard F₂,
      show ⋃₀ F₂.squares = G.symm ⁻¹' ⋃₀ F.squares by
        rw [squares_pullback, sUnion_image, preimage_sUnion],
      hsplit, ncard_union_eq ?_ (F.finite_discSet_inter_sutures.subset
        (inter_subset_inter_left _ (sUnion_subset fun D hD => F.subset_discSet hD.1)))
        (finite_range new), ← image_univ, ncard_image_of_injective _ hnewinj, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    · simp
    · refine disjoint_left.2 fun x ⟨⟨D, hD, hxD⟩, hxs⟩ ⟨q, hq'⟩ =>
        hold x ⟨F.subset_discSet hD.1 hxD, hxs⟩ q.1 ?_
      exact hq' ▸ mem_image_of_mem _ (hTbox q)
  -- the rest of the leading entries
  have hfree₂ : F₂.freeDiscs = F.freeDiscs := by
    rw [freeDiscs_pullback]
    exact (image_congr hfD).trans (image_id' _)
  have hpos₂ : F₂.posDiscs = F.posDiscs := by
    rw [posDiscs, posDiscs, hfree₂]
  have htot : F₂.total = F.total := by
    rw [Frame.total, Frame.total, hfree₂]
  have hposR : F₂.posRegions = (fun R => G.symm ⁻¹' R) '' F.posRegions := by
    have hnb : ∀ R D : Set N, D ∈ F.posDiscs →
        ((closure (G.symm ⁻¹' R) ∩ D).Nonempty ↔ (closure R ∩ D).Nonempty) := fun R D hD => by
      conv_lhs => rw [← hfD D hD.1]
      rw [← G.symm.coe_toHomeomorph, ← G.symm.toHomeomorph.preimage_closure, ← preimage_inter]
      exact ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun h => h.preimage G.symm.toHomeomorph.surjective⟩
    rw [posRegions, regions_pullback, hpos₂]
    refine Set.ext fun R => ⟨?_, ?_⟩
    · rintro ⟨⟨E, hE, rfl⟩, D, hD, hne⟩
      exact ⟨E, ⟨hE, D, hD, (hnb E D hD).1 hne⟩, rfl⟩
    · rintro ⟨E, ⟨hE, D, hD, hne⟩, rfl⟩
      exact ⟨⟨E, hE, rfl⟩, D, hD, (hnb E D hD).2 hne⟩
  refine ⟨F₂, G, Equiv.refl _, ψ, hG, fun k x => rfl, fun k => rfl, ?_, fun x hx => (hout x hx).1,
    fun b p hp => ⟨(hGe b p hp).2 ▸ mem_image_of_mem _ (hGe b p hp).1,
      fun h => by rw [(hGe b p hp).2, hgtop b p h],
      fun h0 h1 h2 h3 => by rw [(hGe b p hp).2, hgform b p h0 h1 h2 h3]⟩,
    hψc, fun x _ => hψfix x, hψe, fun b p hp hp0 => ?_, fun b j x hj hx0 hk => ?_, hcores₂,
    fun x hx => htr₂ x ((hS₂ x).1 hx), fun x hx => htre₂ x ((hS₂ x).1 hx),
    fun x hx => hoff₂ x ((hS₂ x).1 hx), fun _ => rfl, hfree₂, hcount, ?_,
    fun ⟨θ', hθ', hθ'e⟩ => ?_⟩
  · ext x
    exact (hS₂ x).trans ⟨fun h => ⟨_, h, hinv x⟩,
      fun ⟨y, hy, hyx⟩ => by rwa [← hyx, G.symm_apply_apply]⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hcore b p hp hp0
    exact ⟨i b, rfl, h1, h2, h3, (hS₂ _).trans h4⟩
  · obtain rfl : j = i b := hj
    by_cases hx : ∃ b', x ∈ f b' '' slideBox (Λ b')
    · obtain ⟨b', p, hp, rfl⟩ := hx
      have hp0 := (hsgn b' p ((he b').box_subset hp)).2.1 hx0
      obtain rfl : b = b' := hi (by_contra fun hne =>
        ((hcore b' p hp hp0.ge).2.2.1 (i b) hne).not_ge hk)
      exact mem_image_of_mem _ hp
    · push Not at hx
      exact absurd ((he b).mouth_subset x hx0
        (by rw [← (hout x hx).2]; exact hk)) (hx b)
  · show (Finset.univ.val.map F₂.label, F₂.collarIndex, F₂.total, F₂.total - F₂.posDiscs.ncard,
      2 * F₂.total - F₂.posRegions.ncard) = _
    have hinj : Injective fun R : Set N => G.symm ⁻¹' R := G.symm.surjective.preimage_injective
    rw [htot, hpos₂, hposR, ncard_image_of_injective _ hinj]
    rfl
  · rw [hfree₂, hpos₂] at hθ' hθ'e
    set Z := ⋃₀ (F.freeDiscs \ F.posDiscs)
    have hZ : ∀ x, G x ∈ Z → x ∈ Z := by
      rintro x ⟨D, hD, hxD⟩
      rw [← hfD D hD.1, mem_preimage, G.symm_apply_apply] at hxD
      exact ⟨D, hD, hxD⟩
    have hmaps : MapsTo G (P.side \ Z) (P.side \ Z) := fun x hx =>
      ⟨((KeepsHeight.nonneg_iff (show KeepsHeight P P G from hG)) x).2 hx.1,
        fun h => hx.2 (hZ x h)⟩
    refine ⟨fun x => θ' (G x) - ψ x, (hθ'.comp G.continuous.continuousOn hmaps).sub
      (hψc.mono sdiff_subset), fun x hx => ?_⟩
    have hexp := hθ'e _ (hmaps hx)
    rw [← hψe x hx.1] at hexp
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp, mul_div_cancel_left₀]
    exact Complex.exp_ne_zero _

end Canon.Sutured

end
