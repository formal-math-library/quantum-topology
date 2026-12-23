import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.CollarPush
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RimmedDiscs
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# Thickened discs with rims in a given collar

The level `H = 0` of a side in a 3-manifold is an annulus with collar `ι`, and its core
is null in the side. Then the side contains a thickened disc which, near its rim, is a band about
the core moved inside the collar by motions of the annulus that depend on the height alone.

## Main results

* `Canon.Smoothing.exists_edgeDisc`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The direction of a nonzero point is on the unit circle. -/
private theorem norm_direction {z : ℂ} (hz : z ≠ 0) : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 :=
  norm_smul_inv_norm hz

/-- The cone over a family of maps of the circle is continuous on the solid cylinder. -/
private theorem continuousOn_cone {Θ : ℂ → ℝ → ℂ} {J : Set ℝ}
    (hΘ : ContinuousOn (fun q : ℂ × ℝ => Θ q.1 q.2) (sphere 0 1 ×ˢ J))
    (hunit : ∀ q ∈ sphere (0 : ℂ) 1 ×ˢ J, ‖Θ q.1 q.2‖ = 1) :
    ContinuousOn (fun q : ℂ × ℝ => ‖q.1‖ • Θ ((‖q.1‖⁻¹ : ℝ) • q.1) q.2) (univ ×ˢ J) := by
  rintro ⟨w, s⟩ ⟨-, hs⟩
  have hin : ∀ q : ℂ × ℝ, q.1 ≠ 0 → q.2 ∈ J →
      ((‖q.1‖⁻¹ : ℝ) • q.1, q.2) ∈ sphere (0 : ℂ) 1 ×ˢ J := fun q hq hqJ =>
    ⟨mem_sphere_zero_iff_norm.2 (norm_direction hq), hqJ⟩
  rcases eq_or_ne w 0 with rfl | hw
  · show Tendsto _ _ (𝓝 (‖(0 : ℂ)‖ • _))
    rw [norm_zero, zero_smul]
    refine squeeze_zero_norm' (a := fun q : ℂ × ℝ => ‖q.1‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rcases eq_or_ne q.1 0 with h | h
      · simp [h]
      · rw [norm_smul, norm_norm, hunit _ (hin q h hq.2), mul_one]
    · simpa using (continuous_fst.norm.tendsto ((0 : ℂ), s)).mono_left nhdsWithin_le_nhds
  · refine continuousWithinAt_fst.norm.smul ?_
    refine Tendsto.comp (g := fun q : ℂ × ℝ => Θ q.1 q.2)
      (f := fun q : ℂ × ℝ => ((‖q.1‖⁻¹ : ℝ) • q.1, q.2))
      ((hΘ _ (hin (w, s) hw hs)).tendsto) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuousWithinAt_fst.norm.inv₀ (norm_ne_zero_iff.2 hw)).smul
        continuousWithinAt_fst).prodMk continuousWithinAt_snd
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds
          (show ((w, s) : ℂ × ℝ).1 ≠ 0 from hw)), self_mem_nhdsWithin] with q hq hq'
      exact hin q hq hq'.2

/-- A bijection of a type that fixes the complement of `K` keeps every set containing `K`. -/
private theorem mem_of_fix {α : Type*} {f : α → α} (hf : Injective f) {K A : Set α} (hKA : K ⊆ A)
    (hfix : ∀ z ∉ K, f z = z) {z : α} (hz : z ∈ A) : f z ∈ A := by
  by_contra h
  exact h ((hf (hfix _ fun h' => h (hKA h'))).symm ▸ hz)

/-- A null core of an annulus collar gives a thickened disc in the side, whose rim band is the
standard band moved by motions `T r` of the annulus at height `r` up to `η`, trivial up to `η / 2`,
which lies above the height `η` elsewhere, and which is relatively open in the side. -/
theorem exists_edgeDisc {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) {W : Set N}
    (hW : IsOpen W) {H : N → ℝ} (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W) {ι : ℂ × ℝ → N}
    (hinj : InjOn ι ({z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1))
    (hd : ∀ p ∈ {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι p)
    (hιW : MapsTo ι ({z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1) W)
    (hιH : ∀ p ∈ {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1 : ℝ) 1, H (ι p) = p.2)
    (hlevel : ∀ y ∈ W, H y = 0 → ∃ z : ℂ, ‖z‖ ∈ Ioo a b ∧ ι (z, 0) = y)
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y})
    (hFι : ∀ z ∈ sphere (0 : ℂ) 1, F z = ι (z, 0)) :
    ∃ (T : ℝ → ℂ ≃ₜ ℂ) (K : Set ℂ) (η δ : ℝ) (e : ℂ × ℝ → N),
      0 < η ∧ η < 1 / 2 ∧ 0 < δ ∧ δ < 1 ∧ a < 1 - δ ∧ 1 + δ < b ∧
      Continuous (fun p : ℝ × ℂ => T p.1 p.2) ∧
      Continuous (fun p : ℝ × ℂ => (T p.1).symm p.2) ∧
      IsCompact K ∧ (∀ z ∈ K, ‖z‖ ∈ Ioo a b) ∧ (∀ r, ∀ z ∉ K, T r z = z) ∧
      (∀ r ≤ η / 2, ∀ z, T r z = z) ∧
      (∀ r, η ≤ r → T r = T η) ∧
      ContinuousOn e (closedBall 0 1 ×ˢ Icc (-1) 1) ∧ InjOn e (closedBall 0 1 ×ˢ Icc (-1) 1) ∧
      MapsTo e (closedBall 0 1 ×ˢ Icc (-1) 1) {y | y ∈ W ∧ 0 ≤ H y} ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, H (e p) = 0 ↔ ‖p.1‖ = 1) ∧
      (∀ θ : ℂ, ‖θ‖ = 1 → ∀ r ∈ Icc 0 η, ∀ s ∈ Icc (-1 : ℝ) 1,
        e ((1 - r) • θ, s) = ι (T r ((1 + δ * s) • θ), r)) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖p.1‖ < 1 - η → η < H (e p)) ∧
      ∃ O, IsOpen O ∧
        O ∩ {y | y ∈ W ∧ 0 ≤ H y} = e '' (closedBall 0 1 ×ˢ Ioo (-1) 1) := by
  classical
  set A : Set ℂ := {z : ℂ | ‖z‖ ∈ Ioo a b}
  have hA : IsOpen A := isOpen_Ioo.preimage continuous_norm
  have : Nonempty N := ⟨F 0⟩
  obtain ⟨ch, hsrc, hch⟩ := exists_collarChart (hA.prod isOpen_Ioo) hinj hd
  obtain rfl : (ch : ℂ × ℝ → N) = ι := funext hch
  have hchW : ch.target ⊆ W := fun y hy =>
    ch.right_inv hy ▸ hιW (hsrc ▸ ch.map_target hy)
  obtain ⟨T₀, K, c, δ₀, d, hc, hδ₀, hδ₀1, hT, hTi, hK, hKA, hTK, hT0, hdc, hdi, hdp, hdθ⟩ :=
    exists_rimmedDiscs ha ha1 hb hW hH ch hsrc (hsrc ▸ hd) hchW (hsrc ▸ hιH) hlevel
      hF hFW hFι
  -- a thinner family
  set δ := min δ₀ (min ((1 - a) / 2) ((b - 1) / 2))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by linarith) (by linarith))
  have hδle : δ ≤ δ₀ ∧ δ ≤ (1 - a) / 2 ∧ δ ≤ (b - 1) / 2 := by simp [δ]
  set D := closedBall (0 : ℂ) 1 ×ˢ Icc (-(|c| * δ)) (|c| * δ)
  have hDsub : D ⊆ closedBall (0 : ℂ) 1 ×ˢ Icc (-(|c| * δ₀)) (|c| * δ₀) :=
    prod_mono_right (Icc_subset_Icc (neg_le_neg (mul_le_mul_of_nonneg_left hδle.1 (abs_nonneg _)))
      (mul_le_mul_of_nonneg_left hδle.1 (abs_nonneg _)))
  have hcs : ∀ s : ℝ, |s| ≤ δ → c * s ∈ Icc (-(|c| * δ)) (|c| * δ) := fun s hs =>
    abs_le.1 ((abs_mul c s).trans_le (mul_le_mul_of_nonneg_left hs (abs_nonneg _)))
  have hband : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ s : ℝ, |s| ≤ δ → (1 + s) • θ ∈ A := fun θ hθ s hs => by
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    show _ ∈ Ioo a b
    rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (by linarith [hδle.2.1])]
    exact ⟨by linarith [hδle.2.1], by linarith [hδle.2.2]⟩
  -- the rim points of the parallel discs
  have hp : ∀ q : ℂ × ℝ, ∃ p : ℂ, ‖q.1‖ = 1 → |q.2| ≤ δ →
      ‖p‖ = 1 ∧ d (p, c * q.2) = ch (T₀ 1 ((1 + q.2) • q.1), 0) := fun q => by
    by_cases h : ‖q.1‖ = 1 ∧ |q.2| ≤ δ
    · obtain ⟨-, p, hp⟩ := hdθ q.1 h.1 q.2 (h.2.trans hδle.1)
      exact ⟨p, fun _ _ => hp⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Θ hΘ using hp
  set B := sphere (0 : ℂ) 1 ×ˢ Icc (-δ) δ
  have hΘB : ∀ q ∈ B, ‖Θ q‖ = 1 ∧ d (Θ q, c * q.2) = ch (T₀ 1 ((1 + q.2) • q.1), 0) :=
    fun q hq => hΘ q (mem_sphere_zero_iff_norm.1 hq.1) (abs_le.2 hq.2)
  have hwA : ∀ q ∈ B, T₀ 1 ((1 + q.2) • q.1) ∈ A := fun q hq =>
    (hdθ q.1 (mem_sphere_zero_iff_norm.1 hq.1) q.2 ((abs_le.2 hq.2).trans hδle.1)).1
  have hmem : ∀ z ∈ A, ∀ r ∈ Icc (0 : ℝ) (1 / 2), (z, r) ∈ ch.source := fun z hz r hr =>
    hsrc.symm ▸ ⟨hz, by linarith [hr.1], by linarith [hr.2]⟩
  have hΘc : ContinuousOn Θ B := by
    have hDc : IsCompact D := (isCompact_closedBall _ _).prod isCompact_Icc
    have := isCompact_iff_compactSpace.1 hDc
    have hemb : IsEmbedding (D.domRestrict d) :=
      ((hdc.mono hDsub).domRestrict.isClosedEmbedding
        (injOn_iff_injective.1 (hdi.mono hDsub))).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict]
    have hmemD : ∀ q : B, (Θ q, c * q.1.2) ∈ D := fun q =>
      ⟨mem_closedBall_zero_iff.2 (hΘB q q.2).1.le, hcs _ (abs_le.2 q.2.2)⟩
    have hmid : Continuous fun q : B => (⟨_, hmemD q⟩ : D) :=
      hemb.continuous_iff.2 <| by
        refine (ch.continuousOn.comp_continuous
          (f := fun q : B => (T₀ 1 ((1 + q.1.2) • q.1.1), (0 : ℝ)))
          (((T₀ 1).continuous.comp (by fun_prop)).prodMk continuous_const) fun q =>
            hmem _ (hwA q q.2) 0 ⟨le_rfl, by norm_num⟩).congr fun q => ((hΘB q q.2).2).symm
    exact continuous_fst.comp (continuous_subtype_val.comp hmid)
  -- the push along the collar
  set C := d '' D
  have hCc : IsCompact C := ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    (hdc.mono hDsub)
  have hCS : ∀ y ∈ C, y ∈ W ∧ 0 ≤ H y := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hdp q (hDsub hq)).1, (hdp q (hDsub hq)).2.1⟩
  have hC0 : IsCompact (C ∩ H ⁻¹' {0}) := hCc.of_isClosed_subset
    ((hH.continuousOn.mono fun y hy => (hCS y hy).1).preimage_isClosed_of_isClosed hCc.isClosed
      isClosed_singleton) inter_subset_left
  have hC0t : ∀ y ∈ C ∩ H ⁻¹' {0}, ∃ z ∈ A, ch (z, (0 : ℝ)) = y := fun y hy =>
    hlevel y (hCS y hy.1).1 hy.2
  set K₁ := (fun y => (ch.symm y).1) '' (C ∩ H ⁻¹' {0}) ∪
    (fun q : ℂ × ℝ => T₀ 1 ((1 + q.2) • q.1)) '' B
  have hK₁ : IsCompact K₁ := by
    refine (hC0.image_of_continuousOn ((ch.continuousOn_symm.mono fun y hy => ?_).fst)).union
      (((isCompact_sphere _ _).prod isCompact_Icc).image
        ((T₀ 1).continuous.comp (by fun_prop)))
    obtain ⟨z, hz, rfl⟩ := hC0t y hy
    exact ch.map_source (hmem z hz 0 ⟨le_rfl, by norm_num⟩)
  have hK₁A : K₁ ⊆ A := by
    rintro _ (⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨z, hz, rfl⟩ := hC0t y hy
      simpa [ch.left_inv (hmem z hz 0 ⟨le_rfl, by norm_num⟩)] using hz
    · exact hwA q hq
  obtain ⟨η, σ, hη, -, hη2, hσc, hσi, hσS, hσ0, hσC⟩ := exists_collar_push hA ch hsrc hchW
    hH.continuousOn (hsrc ▸ hιH) hK₁ hK₁A hCc hCS
    (fun y hy h0 => by
      obtain ⟨z, hz, rfl⟩ := hC0t y ⟨hy, h0⟩
      exact ⟨z, .inl ⟨_, ⟨hy, h0⟩, by simp [ch.left_inv (hmem z hz 0 ⟨le_rfl, by norm_num⟩)]⟩, rfl⟩)
    one_pos
  -- the motions
  set T : ℝ → ℂ ≃ₜ ℂ := fun r => T₀ (max 0 (min 1 (2 * r / η - 1)))
  have hTη : ∀ r, η ≤ r → T r = T₀ 1 := fun r hr => by
    have h2 : 2 ≤ 2 * r / η := by rw [le_div_iff₀ hη]; linarith
    simp only [T, min_eq_left (show (1 : ℝ) ≤ 2 * r / η - 1 by linarith), max_eq_right zero_le_one]
  have hTc : Continuous fun p : ℝ × ℂ => T p.1 p.2 := hT.comp
    ((continuous_const.max (continuous_const.min
      (((continuous_const.mul continuous_fst).div_const _).sub continuous_const))).prodMk
      continuous_snd)
  have hTic : Continuous fun p : ℝ × ℂ => (T p.1).symm p.2 := hTi.comp
    ((continuous_const.max (continuous_const.min
      (((continuous_const.mul continuous_fst).div_const _).sub continuous_const))).prodMk
      continuous_snd)
  have hTA : ∀ r, ∀ z ∈ A, T r z ∈ A := fun r z hz =>
    mem_of_fix (T r).injective hKA (hTK _) hz
  -- the two parts of the disc
  set outer : ℂ × ℝ → N := fun p =>
    ch (T (1 - ‖p.1‖) ((1 + δ * p.2) • ((‖p.1‖⁻¹ : ℝ) • p.1)), 1 - ‖p.1‖)
  set cone : ℂ × ℝ → ℂ := fun q => ‖q.1‖ • Θ ((‖q.1‖⁻¹ : ℝ) • q.1, q.2)
  set inner : ℂ × ℝ → N := fun p =>
    σ (d (cone (((1 - η)⁻¹ : ℝ) • p.1, δ * p.2), c * (δ * p.2)))
  set e : ℂ × ℝ → N := fun p => if 1 - η ≤ ‖p.1‖ then outer p else inner p
  have hη1 : 0 < 1 - η := by linarith
  have hδs : ∀ s ∈ Icc (-1 : ℝ) 1, |δ * s| ≤ δ := fun s hs => by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_le.2 hs)
  have hw : ∀ p : ℂ × ℝ, ‖((1 - η)⁻¹ : ℝ) • p.1‖ = ‖p.1‖ / (1 - η) := fun p => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη1.le), inv_mul_eq_div]
  have hcone : ∀ q : ℂ × ℝ, q.1 ≠ 0 → |q.2| ≤ δ → ((‖q.1‖⁻¹ : ℝ) • q.1, q.2) ∈ B ∧
      ‖cone q‖ = ‖q.1‖ := fun q hq hq2 => by
    have hB : ((‖q.1‖⁻¹ : ℝ) • q.1, q.2) ∈ B :=
      ⟨mem_sphere_zero_iff_norm.2 (norm_direction hq), abs_le.1 hq2⟩
    exact ⟨hB, by rw [norm_smul, norm_norm, (hΘB _ hB).1, mul_one]⟩
  have hcnorm : ∀ q : ℂ × ℝ, |q.2| ≤ δ → ‖cone q‖ = ‖q.1‖ := fun q hq => by
    rcases eq_or_ne q.1 0 with h | h
    · simp [cone, h]
    · exact (hcone q h hq).2
  have hinD : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖p.1‖ ≤ 1 - η →
      (cone (((1 - η)⁻¹ : ℝ) • p.1, δ * p.2), c * (δ * p.2)) ∈ D := fun p hp hp1 => by
    refine ⟨?_, hcs _ (hδs _ hp.2)⟩
    rw [mem_closedBall_zero_iff, hcnorm _ (hδs _ hp.2), hw, div_le_one hη1]
    exact hp1
  have hinner : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖p.1‖ ≤ 1 - η →
      inner p ∈ {y | y ∈ W ∧ 0 ≤ H y} ∧ η ≤ H (inner p) ∧
        (H (inner p) = η → ‖p.1‖ = 1 - η) := fun p hp hp1 => by
    have hD := hinD p hp hp1
    obtain ⟨h1, h2⟩ := hσC _ (mem_image_of_mem d hD)
    refine ⟨hσS (hCS _ (mem_image_of_mem d hD)), h1, fun h => ?_⟩
    have h3 := (hdp _ (hDsub hD)).2.2.1 (h2 h)
    rw [hcnorm _ (hδs _ hp.2), hw, div_eq_one_iff_eq hη1.ne'] at h3
    exact h3
  have houter : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, 1 - η ≤ ‖p.1‖ →
      (T (1 - ‖p.1‖) ((1 + δ * p.2) • ((‖p.1‖⁻¹ : ℝ) • p.1)), 1 - ‖p.1‖) ∈ ch.source ∧
        H (outer p) = 1 - ‖p.1‖ ∧ 1 - ‖p.1‖ ∈ Icc 0 η ∧ outer p ∈ W := fun p hp hp1 => by
    have hn : p.1 ≠ 0 := fun h => by rw [h, norm_zero] at hp1; linarith
    have h1 := mem_closedBall_zero_iff.1 hp.1
    have hs : (T (1 - ‖p.1‖) ((1 + δ * p.2) • ((‖p.1‖⁻¹ : ℝ) • p.1)), 1 - ‖p.1‖) ∈ ch.source :=
      hmem _ (hTA _ _ (hband _ (norm_direction hn) _ (hδs _ hp.2))) _
        ⟨by linarith, by linarith⟩
    exact ⟨hs, hιH _ (hsrc ▸ hs), ⟨by linarith, by linarith⟩, hchW (ch.map_source hs)⟩
  have hmeet : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖p.1‖ = 1 - η →
      inner p = outer p := fun p hp hp1 => by
    have hw1 : ‖((1 - η)⁻¹ : ℝ) • p.1‖ = 1 := by rw [hw, hp1, div_self hη1.ne']
    have hB : (((1 - η)⁻¹ : ℝ) • p.1, δ * p.2) ∈ B :=
      ⟨mem_sphere_zero_iff_norm.2 hw1, abs_le.1 (hδs _ hp.2)⟩
    simp only [inner, outer, cone]
    rw [hw1, inv_one, one_smul, one_smul, (hΘB _ hB).2, hp1,
      hσ0 (T₀ 1 ((1 + δ * p.2) • ((1 - η)⁻¹ : ℝ) • p.1)) (.inr ⟨_, hB, rfl⟩),
      show 1 - (1 - η) = η by ring, hTη η le_rfl]
  have heO : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, 1 - η ≤ ‖p.1‖ → e p = outer p :=
    fun p _ hp => if_pos hp
  have heI : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖p.1‖ ≤ 1 - η → e p = inner p :=
    fun p hp hp1 => by
      by_cases h : 1 - η ≤ ‖p.1‖
      · exact (if_pos h).trans (hmeet p hp (le_antisymm hp1 h)).symm
      · exact if_neg h
  have hec : ContinuousOn e (closedBall 0 1 ×ˢ Icc (-1) 1) := by
    have hcl : IsClosed (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      isClosed_closedBall.prod isClosed_Icc
    set P₁ := closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ∩ {p | 1 - η ≤ ‖p.1‖}
    set P₂ := closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ∩ {p | ‖p.1‖ ≤ 1 - η}
    have h1 : ContinuousOn outer P₁ := by
      refine ch.continuousOn.comp (ContinuousOn.prodMk ?_ (by fun_prop)) fun p hp =>
        (houter p hp.1 hp.2).1
      refine hTc.comp_continuousOn (f := fun p : ℂ × ℝ =>
        (1 - ‖p.1‖, (1 + δ * p.2) • ((‖p.1‖⁻¹ : ℝ) • p.1))) (fun p hp => ?_)
      have hn : ‖p.1‖ ≠ 0 := fun h => by
        have h' : 1 - η ≤ ‖p.1‖ := hp.2
        linarith
      exact (continuousWithinAt_const.sub continuousWithinAt_fst.norm).prodMk
        ((continuousWithinAt_const.add (continuousWithinAt_const.mul continuousWithinAt_snd)).smul
          ((continuousWithinAt_fst.norm.inv₀ hn).smul continuousWithinAt_fst))
    have h2 : ContinuousOn inner P₂ := by
      refine hσc.comp (hdc.comp (ContinuousOn.prodMk ?_ (by fun_prop)) fun p hp =>
        hDsub (hinD p hp.1 hp.2)) fun p hp => hCS _ (mem_image_of_mem d (hinD p hp.1 hp.2))
      exact (continuousOn_cone (Θ := fun z s => Θ (z, s)) hΘc fun q hq => (hΘB q hq).1).comp
        (f := fun p : ℂ × ℝ => (((1 - η)⁻¹ : ℝ) • p.1, δ * p.2)) (by fun_prop)
        fun p hp => ⟨mem_univ _, abs_le.1 (hδs _ hp.1.2)⟩
    refine ((h1.congr fun p hp => heO p hp.1 hp.2).union_of_isClosed
      (h2.congr fun p hp => heI p hp.1 hp.2)
      (hcl.inter (isClosed_le continuous_const (by fun_prop)))
      (hcl.inter (isClosed_le (by fun_prop) continuous_const))).mono fun p hp => ?_
    exact (le_total (1 - η) ‖p.1‖).imp (⟨hp, ·⟩) (⟨hp, ·⟩)
  have habove : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖p.1‖ < 1 - η → η < H (e p) :=
    fun p hp hp1 => by
      rw [heI p hp hp1.le]
      exact (hinner p hp hp1.le).2.1.lt_of_ne fun h => hp1.ne ((hinner p hp hp1.le).2.2 h.symm)
  have hei : InjOn e (closedBall 0 1 ×ˢ Icc (-1) 1) := by
    intro p hp q hq h
    have hcases : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, 1 - η ≤ ‖p.1‖ → H (e p) ≤ η :=
      fun p hp hp1 => by
        rw [heO p hp hp1, (houter p hp hp1).2.1]
        exact (houter p hp hp1).2.2.1.2
    rcases le_or_gt (1 - η) ‖p.1‖ with hp1 | hp1 <;> rcases le_or_gt (1 - η) ‖q.1‖ with hq1 | hq1
    · rw [heO p hp hp1, heO q hq hq1] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (ch.injOn (houter p hp hp1).1 (houter q hq hq1).1 h)
      have hn : ‖p.1‖ = ‖q.1‖ := by linarith
      have hp0 : p.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hp1; linarith
      rw [← hn] at h1
      have h3 := (T _).injective h1
      have hpos : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < 1 + δ * s := fun s hs => by
        linarith [(abs_le.1 (hδs s hs)).1, hδle.2.1]
      have h4 := congrArg norm h3
      simp only [norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg (hpos _ hp.2).le,
        Real.norm_of_nonneg (hpos _ hq.2).le] at h4
      rw [← hn, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0), mul_one, mul_one] at h4
      have h5 : p.2 = q.2 := mul_left_cancel₀ hδ.ne' (by linarith)
      rw [h5] at h3
      refine Prod.ext ?_ h5
      exact smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 hp0))
        (smul_right_injective ℂ (hpos _ hq.2).ne' h3)
    · exact absurd (h ▸ habove q hq hq1) (hcases p hp hp1).not_gt
    · exact absurd (h.symm ▸ habove p hp hp1) (hcases q hq hq1).not_gt
    · rw [heI p hp hp1.le, heI q hq hq1.le] at h
      have hDp := hinD p hp hp1.le
      have hDq := hinD q hq hq1.le
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hdi (hDsub hDp) (hDsub hDq)
        (hσi (hCS _ (mem_image_of_mem d hDp)) (hCS _ (mem_image_of_mem d hDq)) h))
      have h5 : p.2 = q.2 := mul_left_cancel₀ hδ.ne' (mul_left_cancel₀ hc h2)
      refine Prod.ext (smul_right_injective ℂ (inv_ne_zero hη1.ne') ?_) h5
      rw [← h5] at h1
      show ((1 - η)⁻¹ : ℝ) • p.1 = ((1 - η)⁻¹ : ℝ) • q.1
      set u := ((1 - η)⁻¹ : ℝ) • p.1
      set v := ((1 - η)⁻¹ : ℝ) • q.1
      have hs := hδs _ hp.2
      have hn : ‖u‖ = ‖v‖ := by rw [← hcnorm (u, δ * p.2) hs, h1, hcnorm (v, δ * p.2) hs]
      rcases eq_or_ne u 0 with h0 | h0
      · rw [h0, norm_zero] at hn
        rw [h0, norm_eq_zero.1 hn.symm]
      have h0' : v ≠ 0 := fun h => h0 (norm_eq_zero.1 (by rw [hn, h, norm_zero]))
      simp only [cone, ← hn] at h1
      have h6 := smul_right_injective ℂ (norm_ne_zero_iff.2 h0) h1
      have hBu : ((‖u‖⁻¹ : ℝ) • u, δ * p.2) ∈ B := (hcone (u, δ * p.2) h0 hs).1
      have hBv : ((‖u‖⁻¹ : ℝ) • v, δ * p.2) ∈ B := hn ▸ (hcone (v, δ * p.2) h0' hs).1
      have h7 := (hΘB _ hBv).2
      rw [← h6, (hΘB _ hBu).2] at h7
      have h8 := (T₀ 1).injective (Prod.mk.inj (ch.injOn
        (hmem _ (hwA _ hBu) 0 ⟨le_rfl, by norm_num⟩) (hmem _ (hwA _ hBv) 0 ⟨le_rfl, by norm_num⟩)
        h7)).1
      exact smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 h0))
        (smul_right_injective ℂ (by linarith [(abs_le.1 hs).1, hδle.2.1] : 1 + δ * p.2 ≠ 0) h8)
  have hmaps : MapsTo e (closedBall 0 1 ×ˢ Icc (-1) 1) {y | y ∈ W ∧ 0 ≤ H y} := fun p hp => by
    rcases le_or_gt (1 - η) ‖p.1‖ with h | h
    · rw [heO p hp h]
      exact ⟨(houter p hp h).2.2.2, (houter p hp h).2.1.symm ▸ (houter p hp h).2.2.1.1⟩
    · rw [heI p hp h.le]
      exact (hinner p hp h.le).1
  have hrim : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, H (e p) = 0 ↔ ‖p.1‖ = 1 :=
    fun p hp => by
      rcases le_or_gt (1 - η) ‖p.1‖ with h | h
      · rw [heO p hp h, (houter p hp h).2.1, sub_eq_zero, eq_comm]
      · exact iff_of_false (hη.trans (habove p hp h)).ne' (by linarith)
  have hform : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ r ∈ Icc 0 η, ∀ s ∈ Icc (-1 : ℝ) 1,
      e ((1 - r) • θ, s) = ch (T r ((1 + δ * s) • θ), r) := fun θ hθ r hr s hs => by
    have hn : ‖(1 - r) • θ‖ = 1 - r := by
      rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (by linarith [hr.2])]
    rw [heO _ ⟨mem_closedBall_zero_iff.2 (by rw [hn]; linarith [hr.1]), hs⟩
      (by rw [hn]; linarith [hr.2])]
    simp only [outer, hn, sub_sub_cancel]
    rw [smul_smul (1 - r)⁻¹, inv_mul_cancel₀ (by linarith [hr.2]), one_smul]
  refine ⟨T, K, η, δ, e, hη, hη2, hδ, hδle.1.trans_lt hδ₀1, by linarith [hδle.2.1],
    by linarith [hδle.2.2], hTc, hTic, hK, hKA, fun r => hTK _,
    fun r hr z => by
      have h2 : 2 * r / η ≤ 1 := by rw [div_le_one hη]; linarith
      show T₀ _ z = z
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact hT0 z, fun r hr => (hTη r hr).trans (hTη η le_rfl).symm, hec, hei,
    hmaps, hrim, hform, habove, ?_⟩
  -- relative openness
  have hO₁ : IsOpen (ch '' (ch.source ∩ {p | p.2 < η ∧
      ‖(T p.2).symm p.1‖ ∈ Ioo (1 - δ) (1 + δ)})) :=
    ch.isOpen_image_of_subset_source (ch.open_source.inter
      ((isOpen_lt continuous_snd continuous_const).inter (isOpen_Ioo.preimage
        (hTic.comp (continuous_snd.prodMk continuous_fst)).norm))) inter_subset_left
  have hsub : ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ closedBall 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hO₂ : IsOpen (e '' (ball 0 1 ×ˢ Ioo (-1) 1)) := by
    exact isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp [Complex.finrank_real_complex])
      (isOpen_ball.prod isOpen_Ioo) (hec.mono hsub) (hei.mono hsub)
  refine ⟨_, hO₁.union hO₂, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨⟨w, r⟩, ⟨hs, hr, hu⟩, rfl⟩ | hy, hyS⟩
    · have hr0 : 0 ≤ r := (hιH _ (hsrc ▸ hs) : _ = r) ▸ hyS.2
      set u := (T r).symm w
      have hu1 : ‖u‖ ∈ Ioo (1 - δ) (1 + δ) := hu
      have hu0 : u ≠ 0 := fun h => by
        rw [h, norm_zero] at hu1
        linarith [hu1.1, hδle.2.1]
      have hs' : (‖u‖ - 1) / δ ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by rw [lt_div_iff₀ hδ]; linarith [hu1.1], by rw [div_lt_one hδ]; linarith [hu1.2]⟩
      refine ⟨((1 - r) • ((‖u‖⁻¹ : ℝ) • u), (‖u‖ - 1) / δ), ⟨?_, hs'⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_direction hu0, mul_one,
          Real.norm_of_nonneg (by linarith [(show r < η from hr)])]
        linarith
      · rw [hform _ (norm_direction hu0) r ⟨hr0, (show r < η from hr).le⟩ _
          (Ioo_subset_Icc_self hs'), mul_div_cancel₀ _ hδ.ne', add_sub_cancel, smul_smul ‖u‖,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hu0), one_smul, (T r).apply_symm_apply]
    · exact image_mono (prod_mono_left ball_subset_closedBall) hy
  · rintro ⟨p, hp, rfl⟩
    have hp' : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
    refine ⟨?_, hmaps hp'⟩
    rcases (mem_closedBall_zero_iff.1 hp.1).eq_or_lt with h1 | h1
    · have hh : 1 - η ≤ ‖p.1‖ := by linarith
      obtain ⟨hs, -, -, -⟩ := houter p hp' hh
      refine .inl ⟨_, ⟨hs, ?_, ?_⟩, (heO p hp' hh).symm⟩
      · show 1 - ‖p.1‖ < η
        linarith
      · show ‖(T (1 - ‖p.1‖)).symm (T (1 - ‖p.1‖) _)‖ ∈ _
        rw [(T _).symm_apply_apply, norm_smul, norm_direction (fun h => by simp [h] at h1),
          mul_one, Real.norm_of_nonneg (by linarith [(abs_le.1 (hδs _ hp'.2)).1, hδle.2.1])]
        constructor
        · linarith [mul_lt_mul_of_pos_left hp.2.1 hδ]
        · linarith [mul_lt_mul_of_pos_left hp.2.2 hδ]
    · exact .inr (mem_image_of_mem e ⟨mem_ball_zero_iff.2 h1, hp.2⟩)

end Canon.Smoothing

end
