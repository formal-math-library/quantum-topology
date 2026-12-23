import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Circles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Lines
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LowProfile
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SheetShift

/-!
# Slides across no suture

In a slide box without sutures the translation is split. Its low part moves the frame, only where
the height still climbs along the moved core and is below all cross-sections; its high part, zero
near and below the edge, moves the sheet only. The cross-sections in the box are gone and the
others are as before.

## Main results

* `Canon.Sutured.Frame.IsSlideBox.exists_swap_fewer`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.IsSlideBox

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {Λ : ℝ}
  {A : ℂ ≃L[ℝ] ℂ} {M Lv : Finset ℝ} {top r : ℝ} {C : Finset ℝ} {g : ℝ × ℝ → ℝ} {a L : ℝ → ℝ}
  {f : OpenPartialHomeomorph (ℂ × ℝ) N}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The height climbs along the profile on the moved core, so that the finger stays a product. -/
private theorem product_of_climb (he : F.IsSlideBox φ i Λ A M Lv top r C g a L f) {k : N → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    {L₀ : ℝ → ℝ} (hL₀ : ContDiff ℝ ∞ L₀) {p : ℂ × ℝ} (hp : p ∈ slideBox Λ)
    (hclimb : 0 < fderiv ℝ (P.height ∘ f) p (((deriv L₀ p.2 : ℝ) : ℂ), 1)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (f p) ≠ 0 ∧
      (k (f p) = 0 → (∀ᶠ u in 𝓝[≥] p.2, k (f (p.1 + ((L₀ u - L₀ p.2 : ℝ) : ℂ), u)) = 0) →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, k y)) (f p))) := by
  have hh := P.isCompactSide.contMDiff
  have hsrc := he.box_subset hp
  let D₀ : ℂ × ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (f p)).comp
    (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p)
  have hd : HasFDerivAt (P.height ∘ f) D₀ p := hasFDerivAt_comp_chart he.isLevelChart hsrc hh
  rw [hd.fderiv] at hclimb
  set v := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p ((((deriv L₀ p.2 : ℝ) : ℂ), 1) : ℂ × ℝ)
  have hv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (f p) v ≠ 0 := hclimb.ne'
  refine ⟨fun h => hv (by rw [h]; rfl), fun h0 hline => ?_⟩
  have hkv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (f p) v = 0 := by
    have hw : HasDerivAt (fun u => (p.1 + ((L₀ u - L₀ p.2 : ℝ) : ℂ), u))
        ((((deriv L₀ p.2 : ℝ) : ℂ), 1) : ℂ × ℝ) p.2 :=
      ((((hL₀.differentiable (by simp) p.2).hasDerivAt.sub_const _).ofReal_comp).const_add
        p.1).prodMk (hasDerivAt_id' p.2)
    let D : ℂ × ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (f p)).comp
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p)
    have hD : HasFDerivAt (k ∘ f) D p := hasFDerivAt_comp_chart he.isLevelChart hsrc hk
    show D ((((deriv L₀ p.2 : ℝ) : ℂ), 1) : ℂ × ℝ) = 0
    exact (uniqueDiffWithinAt_Ici p.2).eq_deriv _
      (hD.comp_hasDerivAt_of_eq p.2 hw (by simp)).hasDerivWithinAt
      ((hasDerivWithinAt_const p.2 (Ici p.2) (0 : ℝ)).congr_of_eventuallyEq hline (by simpa))
  refine surjective_mfderiv_clm_comp (G := fun y => (k y, P.height y))
    (((hk.prodMk_space hh) _).mdifferentiableAt (by simp))
    (L := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (fun w => ⟨(w.2, w.1), rfl⟩) ?_
  refine surjective_prodMk_of_apply_eq_zero ((hk _).mdifferentiableAt (by simp))
    ((hh _).mdifferentiableAt (by simp)) (fun w => ?_) hkv hv
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (f p)
  obtain ⟨u, hu⟩ : ∃ u, D u ≠ 0 := by
    by_contra! h
    exact hreg _ h0 (ContinuousLinearMap.ext h)
  let w' : ℝ := w
  exact ⟨(w' / D u) • u,
    show D _ = w' by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A core that changes only in a closed set, where the sheet is off it and its finger is still a
product, is sectioned by those sections that reach out of the set. -/
private theorem IsSectioned.of_changed {B : Set N} {F₃ : Frame O P}
    {φ₁ : N → ℂ} {k : Fin F.card} {j : Fin F₃.card} {η : ℝ} {T : Finset ℝ} (hη : 0 < η)
    (hhk : ∀ x, P.height x ∈ Icc 0 η → F.core k x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core k y)) x))
    (hdh : ∀ x, P.height x ∈ Icc 0 η → 0 ≤ F.core k x →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0)
    (hT : (T : Set ℝ) ⊆ Ioo 0 η)
    (hiff : ∀ x, 0 ≤ P.height x → 0 ≤ F.core k x → (φ x = 1 ↔ P.height x ∈ T))
    (hclimb : ∀ x, 0 ≤ P.height x → 0 ≤ F.core k x → φ x = 1 → ∃ a : ℝ, a ≠ 0 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x = a • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x)
    (hout : ∀ x ∉ B, F₃.core j =ᶠ[𝓝 x] F.core k ∧ φ₁ =ᶠ[𝓝 x] φ)
    (hin : ∀ x ∈ B, 0 ≤ P.height x → 0 ≤ F₃.core j x → φ₁ x ≠ 1 ∧
      (P.height x ∈ T → ∀ y ∉ B, P.height y = P.height x → F.core k y < 0) ∧
      (P.height x ≤ η → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0 ∧ (F₃.core j x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F₃.core j y)) x)))) :
    F₃.IsSectioned φ₁ j ∧ P.height '' {x | 0 ≤ P.height x ∧ 0 ≤ F₃.core j x ∧ φ₁ x = 1} ⊆
      P.height '' ({x | 0 ≤ P.height x ∧ 0 ≤ F.core k x ∧ φ x = 1} \ B) := by
  classical
  refine ⟨⟨η, hη, fun x hx h0 => ?_, fun x hx h0 => ?_,
    T.filter fun t => ∃ y ∉ B, P.height y = t ∧ 0 ≤ F.core k y,
    (Finset.coe_subset.2 (Finset.filter_subset _ T)).trans hT, fun x h0 hk => ?_,
    fun x h0 hk h1 => ?_⟩, ?_⟩
  · by_cases hxB : x ∈ B
    · exact ((hin x hxB hx.1 h0.ge).2.2 hx.2).2 h0
    · rw [(EventuallyEq.rfl.prodMk (hout x hxB).1 :
        (fun y => (P.height y, F₃.core j y)) =ᶠ[𝓝 x] fun y => (P.height y, F.core k y)).mfderiv_eq]
      exact hhk x hx ((hout x hxB).1.eq_of_nhds ▸ h0)
  · by_cases hxB : x ∈ B
    · exact ((hin x hxB hx.1 h0).2.2 hx.2).1
    · exact hdh x hx ((hout x hxB).1.eq_of_nhds ▸ h0)
  · by_cases hxB : x ∈ B
    · refine iff_of_false (hin x hxB h0 hk).1 fun h => ?_
      obtain ⟨hxT, y, hy, hyh, hyk⟩ := Finset.mem_filter.1 h
      exact ((hin x hxB h0 hk).2.1 hxT y hy hyh).not_ge hyk
    · obtain ⟨hc, hs⟩ := hout x hxB
      rw [hc.eq_of_nhds] at hk
      rw [hs.eq_of_nhds, hiff x h0 hk, Finset.mem_filter]
      exact ⟨fun h => ⟨h, x, hxB, rfl, hk⟩, And.left⟩
  · have hxB : x ∉ B := fun hxB => (hin x hxB h0 hk).1 h1
    obtain ⟨hc, hs⟩ := hout x hxB
    rw [hc.eq_of_nhds] at hk
    rw [hs.eq_of_nhds] at h1
    have hs' : (fun y => (φ₁ y).im) =ᶠ[𝓝 x] fun y => (φ y).im := hs.fun_comp Complex.im
    rw [hs'.mfderiv_eq]
    exact hclimb x h0 hk h1
  · rintro _ ⟨x, ⟨h0, hk, h1⟩, rfl⟩
    have hxB : x ∉ B := fun hxB => (hin x hxB h0 hk).1 h1
    obtain ⟨hc, hs⟩ := hout x hxB
    exact mem_image_of_mem _ ⟨⟨h0, hc.eq_of_nhds ▸ hk, hs.eq_of_nhds ▸ h1⟩, hxB⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A cross-section that meets the box of a slide lies in it. -/
private theorem section_subset [IsManifold (𝓡 3) ∞ N]
    (he : F.IsSlideBox φ i Λ A M Lv top r C g a L f) {η t : ℝ} (hη : 0 < η)
    (hhk : ∀ x, P.height x ∈ Icc 0 η → F.core i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i y)) x))
    (hdh : ∀ x, P.height x ∈ Icc 0 η → 0 ≤ F.core i x →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0) (ht : t ∈ Icc 0 η)
    (hφt : ∀ y, P.height y = t → 0 ≤ F.core i y → φ y = 1) {x : N} (hxh : P.height x = t)
    (hxi : 0 ≤ F.core i x) (hx : x ∈ f '' slideBox Λ) :
    {y | P.height y = t ∧ 0 ≤ F.core i y} ⊆ f '' slideBox Λ := by
  set V : Set (ℂ × ℝ) := {p | |p.1.re| < Λ ∧ |p.1.im| < 3 ∧ |p.2| < 1}
  have hVs : V ⊆ slideBox Λ := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hV : IsOpen V := (isOpen_lt (Complex.continuous_re.comp continuous_fst).abs
    continuous_const).inter ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs
      continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const))
  have hin : ∀ y, P.height y = t → 0 ≤ F.core i y → y ∈ f '' slideBox Λ → y ∈ f '' V := by
    rintro _ hyt hyi ⟨w, hw, rfl⟩
    have hw0 := (he.nonneg_iff hw).1 (hyt ▸ ht.1)
    obtain ⟨h1, h2⟩ := he.core_small _ ((he.core_iff w hw hw0).1.1 hyi)
    have hΛ := he.one_le
    have h3 := (he.levels w.2 ⟨hw0, (abs_le.1 hw.2.2).2⟩ w.1.re
      ⟨(abs_le.1 hw.1).1, by linarith [(abs_lt.1 h1).2]⟩).1
        ((he.sheet_iff w hw hw0).1 (hφt _ hyt hyi))
    obtain ⟨h4, h5, h6⟩ := he.top_mem.2 _ h3
    exact mem_image_of_mem f (show w ∈ V from
      ⟨by linarith, by linarith, by rw [abs_of_pos h4]; linarith⟩)
  have hK : IsClosed (f '' slideBox Λ) :=
    ((isCompact_slideBox Λ).image_of_continuousOn (f.continuousOn.mono he.box_subset)).isClosed
  exact ((isPreconnected_section hη hhk hdh ht).subset_left_of_subset_union
    (f.isOpen_image_of_subset_source hV (hVs.trans he.box_subset)) hK.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono hVs))
    (fun y hy => (em (y ∈ f '' slideBox Λ)).imp (hin y hy.1 hy.2) id)
    (show ({y | P.height y = t ∧ 0 ≤ F.core i y} ∩ f '' V).Nonempty from
      ⟨x, ⟨hxh, hxi⟩, hin x hxh hxi hx⟩)).trans (image_mono hVs)

/-- A slide across no suture removes a cross-section: its low part moves the frame, where the
height climbs along the moved core, and its high part the sheet. -/
theorem exists_swap_fewer (he : F.IsSlideBox φ i Λ A M Lv top r ∅ g a L f) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hsec : ∀ j, F.IsSectioned φ j) :
    ∃ (φ₁ : N → ℂ) (F₃ : Frame O P), P.IsSwapOf φ φ₁ ∧ F₃.measure = F.measure ∧
      (∀ j, F₃.IsSectioned φ₁ j) ∧ F₃.sectionCount φ₁ < F.sectionCount φ := by
  classical
  set B := f '' slideBox Λ with hBdef
  have hBc : IsClosed B :=
    ((isCompact_slideBox Λ).image_of_continuousOn (f.continuousOn.mono he.box_subset)).isClosed
  obtain ⟨η, hη, hhk, hdh, T, hT, hiff, hclimb⟩ := hsec i
  set m : ℝ := (insert (1 / 4) T).min' (Finset.insert_nonempty _ _) with hmdef
  have hm0 : 0 < m := (Finset.lt_min'_iff _ _).2 fun t ht => by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · norm_num
    · exact (hT ht).1
  have hm4 : m ≤ 1 / 4 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hmT : ∀ t ∈ T, m ≤ t := fun t ht => Finset.min'_le _ _ (Finset.mem_insert_of_mem ht)
  obtain ⟨ε, δ, s, hδ, hδε, hεm, -, hs, hsI, hlow⟩ := exists_lowProfile f.open_source
    (H := P.height ∘ f) (K := Icc (-Λ) Λ ×ℂ Icc (-3) 3)
    ((P.isCompactSide.contMDiff.comp_contMDiffOn he.isLevelChart.contMDiffOn).contDiffOn)
    (fun p hp => ⟨he.isLevelChart.pos_iff p hp, he.isLevelChart.eq_zero_iff p hp⟩)
    (fun p hp hp0 hD => by
      let D : ℂ × ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (f p)).comp
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p)
      have hd : HasFDerivAt (P.height ∘ f) D p :=
        hasFDerivAt_comp_chart he.isLevelChart hp P.isCompactSide.contMDiff
      rw [hd.fderiv] at hD
      refine P.isCompactSide.regular (f p) ((he.isLevelChart.eq_zero_iff p hp).2 hp0)
        (ContinuousLinearMap.ext fun u => ?_)
      obtain ⟨v, rfl⟩ := (bijective_mfderiv_chart he.isLevelChart hp).surjective u
      exact DFunLike.congr_fun hD v)
    (isCompact_Icc.reProdIm isCompact_Icc)
    (fun p hp => he.box_subset ⟨abs_le.2 hp.1.1, abs_le.2 hp.1.2, abs_le.2
      ⟨by linarith [hp.2.1], hp.2.2⟩⟩)
    he.contDiff_profile hm0
  have hL₀ : ContDiff ℝ ∞ fun x => s x * L x := hs.mul he.contDiff_profile
  have hLI : ∀ x, s x * L x ∈ Icc 0 (Λ - 1) ∧ (1 - s x) * L x ∈ Icc 0 (Λ - 1) := fun x => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hsI x
    obtain ⟨⟨h3, h4⟩, -⟩ := he.profile_mem x
    exact ⟨⟨mul_nonneg h1 h3, by nlinarith⟩,
      ⟨mul_nonneg (sub_nonneg.2 h2) h3, by nlinarith⟩⟩
  obtain ⟨φ₁, hswap, hφout, hφin⟩ := he.exists_shiftedSheet hφ hm
    (L₁ := fun x => (1 - s x) * L x) ((contDiff_const.sub hs).mul he.contDiff_profile)
    (fun x => (hLI x).2) (fun x hx => by simp [(he.profile_mem x).2 hx]) hδ
    (fun x hx => by simp [(hsI x).2.1 hx])
  obtain ⟨F₃, h, hmeas, hcout, hcin, hgerm⟩ := he.exists_shiftedFrame hL₀ (fun x => (hLI x).1)
    fun x hx => by simp [(he.profile_mem x).2 hx]
  -- the moved core in the box
  have hread : ∀ j, Fin.cast h j = i → ∀ p ∈ slideBox Λ, 0 ≤ p.2 → 0 ≤ F₃.core j (f p) →
      |p.1.re - s p.2 * L p.2| < 1 / 4 ∧ |p.1.im| < 1 := fun j hj p hp hp0 hk => by
    simpa using he.core_small _ (((hcin j p hp hp0).2 hj).1.1 hk)
  have hsecs : ∀ j, F₃.IsSectioned φ₁ j ∧
      P.height '' {x | 0 ≤ P.height x ∧ 0 ≤ F₃.core j x ∧ φ₁ x = 1} ⊆ P.height ''
        ({x | 0 ≤ P.height x ∧ 0 ≤ F.core (Fin.cast h j) x ∧ φ x = 1} \ B) := fun j => by
    obtain ⟨η', hη', hhk', hdh', T', hT', hiff', hclimb'⟩ := hsec (Fin.cast h j)
    by_cases hj : Fin.cast h j = i
    swap
    · refine IsSectioned.of_changed hη' hhk' hdh' hT' hiff' hclimb'
        (fun x hx => ⟨hcout j x hx, hφout x hx⟩) ?_
      rintro _ ⟨p, hp, rfl⟩ hx0 hk
      exact absurd hk ((hcin j p hp ((he.nonneg_iff hp).1 hx0)).1 hj).not_ge
    rw [hj]
    refine IsSectioned.of_changed hη hhk hdh hT hiff hclimb
      (fun x hx => ⟨hj ▸ hcout j x hx, hφout x hx⟩) ?_
    rintro _ ⟨p, hp, rfl⟩ hx0 hk
    have hp0 := (he.nonneg_iff hp).1 hx0
    have hp1 : p.2 ≤ 1 := (abs_le.1 hp.2.2).2
    obtain ⟨hre, him⟩ := hread j hj p hp hp0 hk
    obtain ⟨hL0, hL1⟩ := (he.profile_mem p.2).1
    obtain ⟨hl0, -⟩ := (hLI p.2).1
    obtain ⟨hre1, hre2⟩ := abs_lt.1 hre
    obtain ⟨him1, him2⟩ := abs_lt.1 him
    have hΛ := he.one_le
    refine ⟨fun h1 => ?_, fun hxT y hy hyh => not_le.1 fun hyk => hy ?_, fun hxη => ?_⟩
    · -- it is clear of the sheet
      have hst : smoothTransition (2 - p.1.im) = 1 :=
        smoothTransition.one_of_one_le (by linarith)
      rw [hφin p hp hp0 (by linarith) (by rw [hst]; nlinarith) him1.le, hst, mul_one] at h1
      refine (he.clear p.2 ⟨hp0, hp1⟩ (p.1.re + (1 - s p.2) * L p.2)
        (abs_le.2 ⟨by linarith, by linarith⟩)).1 ?_
      simpa using (he.sheet_iff (p.1 + (((1 - s p.2) * L p.2 : ℝ) : ℂ), p.2)
        ⟨abs_le.2 ⟨by simp; nlinarith, by simp; nlinarith⟩, by simpa using hp.2.1, hp.2.2⟩
        hp0).1 h1
    · -- a cross-section of the core is in the box or misses it
      have hε : ε < p.2 := not_le.1 fun hle =>
        (hlow p.1 ⟨abs_le.1 hp.1, abs_le.1 hp.2.1⟩ p.2 ⟨hp0, hle⟩).1.not_ge (hmT _ hxT)
      have hk' : 0 ≤ F.core i (f p) := by
        rw [← hj, ← (hgerm j p hp ((eventually_gt_nhds hε).mono fun u hu => by
          simp [(hsI u).2.2 hu.le])).eq_of_nhds]
        exact hk
      exact section_subset he hη hhk hdh (Ioo_subset_Icc_self (hT hxT))
        (fun z hz hzi => (hiff z (hz ▸ hx0) hzi).2 (hz ▸ hxT)) rfl hk' (mem_image_of_mem f hp)
        ⟨hyh, hyk⟩
    rcases le_or_gt p.2 ε with hle | hlt
    · -- low the height climbs along it
      obtain ⟨hne, hsurj⟩ := product_of_climb he (F₃.isStage j).isCompactSide.contMDiff
        (F₃.isStage j).isCompactSide.regular hL₀ hp
        (hlow p.1 ⟨abs_le.1 hp.1, abs_le.1 hp.2.1⟩ p.2 ⟨hp0, hle⟩).2
      refine ⟨hne, fun h0 => hsurj h0 ?_⟩
      have hw : ContinuousAt (fun u : ℝ =>
          (p.1 + ((s u * L u - s p.2 * L p.2 : ℝ) : ℂ), u)) p.2 :=
        (continuous_const.add (Complex.continuous_ofReal.comp
          (hL₀.continuous.sub continuous_const))).prodMk continuous_id |>.continuousAt
      have hbox : ∀ᶠ u in 𝓝 p.2, |p.1.re + (s u * L u - s p.2 * L p.2)| < Λ ∧ |u| < 1 :=
        ((continuous_const.add (hL₀.continuous.sub continuous_const)).abs.continuousAt.eventually_lt
          continuousAt_const
          (by simp; exact abs_lt.2 ⟨by linarith, by linarith [(hLI p.2).1.2]⟩)).and
        (continuous_abs.continuousAt.eventually_lt continuousAt_const
          (by rw [abs_of_nonneg hp0]; linarith))
      filter_upwards [nhdsWithin_le_nhds hbox, self_mem_nhdsWithin] with u hu hu0
      have hb : (p.1 + ((s u * L u - s p.2 * L p.2 : ℝ) : ℂ), u) ∈ slideBox Λ :=
        ⟨by simpa using hu.1.le, by simpa using hp.2.1, hu.2.le⟩
      refine (((hcin j _ hb (hp0.trans hu0)).2 hj).2).2 ?_
      rw [← ((hcin j p hp hp0).2 hj).2.1 h0]
      congr 2
      push_cast
      ring
    · -- high it is the old one
      have hev : F₃.core j =ᶠ[𝓝 (f p)] F.core i := hj ▸ hgerm j p hp
        ((eventually_gt_nhds hlt).mono fun u hu => by simp [(hsI u).2.2 hu.le])
      refine ⟨hdh _ ⟨hx0, hxη⟩ (hev.eq_of_nhds ▸ hk), fun h0 => ?_⟩
      rw [(EventuallyEq.rfl.prodMk hev : (fun y => (P.height y, F₃.core j y)) =ᶠ[𝓝 (f p)]
        fun y => (P.height y, F.core i y)).mfderiv_eq]
      exact hhk _ ⟨hx0, hxη⟩ (hev.eq_of_nhds ▸ h0)
  refine ⟨φ₁, F₃, hswap, hmeas, fun j => (hsecs j).1, ?_⟩
  -- the section at the top is gone
  set S : Fin F.card → Set N := fun k => {x | 0 ≤ P.height x ∧ 0 ≤ F.core k x ∧ φ x = 1}
  have hfin : ∀ k, (P.height '' S k).Finite := fun k => by
    obtain ⟨_, -, -, -, T', -, hiff', -⟩ := hsec k
    exact T'.finite_toSet.subset (by rintro _ ⟨x, ⟨h0, hi, h1⟩, rfl⟩; exact (hiff' x h0 hi).1 h1)
  have hsum : F.sectionCount φ = ∑ j, (P.height '' S (Fin.cast h j)).ncard :=
    ((finCongr h).sum_comp fun k => (P.height '' S k).ncard).symm
  rw [hsum]
  refine Finset.sum_lt_sum (fun j _ => ncard_le_ncard ((hsecs j).2.trans (image_mono sdiff_subset))
    (hfin _)) ⟨Fin.cast h.symm i, Finset.mem_univ _, ncard_lt_ncard ?_ (hfin _)⟩
  refine (hsecs _).2.trans_ssubset ((ssubset_iff_of_subset (image_mono sdiff_subset)).2 ?_)
  obtain ⟨htop0, -, htop1⟩ := he.top_mem.2 top he.top_mem.1
  have hΛ := he.one_le
  have hp : ((0 : ℂ), top) ∈ slideBox Λ :=
    ⟨by simp; linarith, by simp, by rw [abs_of_pos htop0]; linarith⟩
  have hnn := (he.nonneg_iff hp).2 htop0.le
  have hi := (he.core_iff _ hp htop0.le).1.2 (by simp)
  have h1 := (he.sheet_iff _ hp htop0.le).2
    ((he.levels top ⟨htop0.le, by linarith⟩ 0 ⟨by linarith, zero_le_one⟩).2 he.top_mem.1)
  refine ⟨P.height (f (0, top)), mem_image_of_mem _ ⟨hnn, by simpa using hi, h1⟩, ?_⟩
  rintro ⟨y, ⟨⟨-, hy, hy1⟩, hyB⟩, hyh⟩
  have hT' := (hiff _ hnn hi).1 h1
  refine hyB (section_subset he hη hhk hdh (Ioo_subset_Icc_self (hT hT'))
    (fun z hz hzi => (hiff z (hz ▸ hnn) hzi).2 (hz ▸ hT')) rfl hi (mem_image_of_mem f hp)
    ⟨hyh, ?_⟩)
  simpa using hy

end Canon.Sutured.Frame.IsSlideBox

end
