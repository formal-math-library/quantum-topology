/-
The bands of the two turn-backs of two strands.
-/
import Canon.Lemmas.Skein.TwoStrand.Orbit
import Canon.Lemmas.Skein.TwoStrand.OrbitCores

/-!
# The bands of the two turn-backs

A framed link whose bands run through a chart as the straight pair of two strands, both strips
face up, has a companion in which the straight pair is replaced by the two turn-backs
(`Skein.TwoStrand.capPair`).  This file constructs a family of bands of the companion in which
every lengthwise piece of an old band outside the chart persists, face up, and whose cores are
the cores of the old bands outside the chart and the centre lines `Skein.TwoStrand.capCores` of
the two turn-backs inside (`Skein.TwoStrand.exists_capLink_cores`).

The turn-backs are obtained from the orbit picture: the old bands are moved to the orbit picture
(`Skein.TwoStrand.IsPairWindow.exists_crossings`), its two crossings are smoothed with their
bands, and the loop which the two smoothings cut off is dropped.  The cores are followed through
the three steps: the cores of the orbit bands are the centre lines of the orbit picture
(`Skein.TwoStrand.IsPairWindow.core_iff`), a smoothing replaces the cores in its box by the
centre lines of the smoothing, and the centre lines which are left after the loop is dropped
are those of the turn-backs (`Skein.TwoStrand.mem_capCores_iff_mem_capPair`).
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace TwoStrand

open KauffmanSphere

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
  {b : Fin n → ℝ × ℝ → U} {φ : EuclideanSpace ℝ (Fin 3) → U} {ι : Fin 2 → Fin n}
  {t₀ c e : Fin 2 → ℝ}

/-- **The centre lines of the turn-backs in the smoothed orbit picture.**  A point lies on the
centre lines of the two turn-backs if and only if it lies in the turn-backs and on the centre
lines of the orbit picture with both crossings smoothed so that the strands turn back: on the
centre lines of the orbit picture outside the boxes of the two crossings, or on the centre lines
of one of the two smoothings. -/
theorem mem_capCores_iff_mem_capPair {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ capCores ↔ q ∈ capPair ∧
      ((q ∈ orbitCores ∧ q ∉ crossChart (-1) 1 '' crossBox ∧ q ∉ crossChart 1 1 '' crossBox) ∨
        q ∈ crossChart (-1) 1 '' (inftyArcs ∩ crossBox) ∨
        q ∈ crossChart 1 1 '' (inftyArcs ∩ crossBox)) := by
  have hiff : q ∈ capCores ∪ loopCore ↔
      ((q ∈ orbitCores ∧ q ∉ crossChart (-1) 1 '' crossBox ∧ q ∉ crossChart 1 1 '' crossBox) ∨
        q ∈ crossChart (-1) 1 '' (inftyArcs ∩ crossBox) ∨
        q ∈ crossChart 1 1 '' (inftyArcs ∩ crossBox)) := by
    rw [← refill_orbitCores]
    simp only [mem_union, mem_sdiff, not_or, or_assoc]
  rw [← hiff]
  constructor
  · exact fun hq => ⟨capCores_subset_capPair hq, Or.inl hq⟩
  · rintro ⟨hq, hq' | hq'⟩
    · exact hq'
    · exact absurd (diamondLoop_subset_cube (loopCore_subset_diamondLoop hq'))
        (disjoint_left.1 disjoint_capPair_unitCube hq)

/-- The centre lines of the orbit picture lie in the standard ball. -/
theorem orbitCores_subset_standardBall : orbitCores ⊆ standardBall := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key : ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ ({0} : Set ℝ),
      orbitStrip 1 (-1) ς q ∈ standardBall := by
    rintro ς hς ⟨u, s⟩ ⟨hu, hs⟩
    obtain rfl : s = 0 := hs
    exact pairSet_subset_standardBall (Or.inl rfl) (Or.inr rfl)
      (orbitStrip_mem_pairSet 1 (-1) hς (by simpa using hu) h0)
  rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact key 1 (Or.inl rfl) q hq
  · exact key (-1) (Or.inr rfl) q hq

/-- **The bands of the two turn-backs in a coordinate ball.**  Let a family of bands of `U` be
the straight pair in an oriented coordinate ball, both straight strips lying face up.  Then the
old bands outside the ball and the two turn-backs inside are swept out by a family of bands in
which every lengthwise piece of an old band outside the ball is a lengthwise piece of a band,
run through in a way which keeps the side of the band, and whose cores are the cores of the old
bands outside the ball and the centre lines of the two turn-backs inside. -/
theorem IsPairWindow.exists_capBands
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hb : IsBandFamily (𝓡 3) b) (h : IsPairWindow (fun ς => strip ς (1 / 16)) b φ ι t₀ c e)
    (hface : ∀ j, 0 < c j * e j) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U), IsBandFamily (𝓡 3) b' ∧
      bandSet b' = refill b φ capPair ∧
      (∀ i α β, α ≤ β →
        (∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b i (s, t) ∉ φ '' standardBall) →
        ∃ i' a w e', w ≠ 0 ∧ |e'| = 1 ∧ 0 < w * e' ∧
          ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e' * t) = b i (s, t)) ∧
      ∀ x : U, (∃ i s, b' i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' capCores := by
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hne : ¬ ((-1 : ℝ) = 1) := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0' : |(0 : ℝ)| ≤ 1 := by rw [abs_zero]; exact zero_le_one
  -- the orbit picture with its two crossings
  obtain ⟨bO, hbO, hsetO, hwinO, hoffO, hc⟩ := h.exists_crossings hφ hb hface hp hm
  have hoffO' : ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ φ '' standardBall → bO i (s, t) = b i (s, t) :=
    fun i s t ht hout => hoffO i s t ht fun ⟨p, hp, hpx⟩ => hout ⟨p, hp.1, hpx⟩
  -- both crossings smoothed: the turn-backs and a loop
  obtain ⟨K, n₁, b₁, hb₁, hK, hset₁, hcore₁, hwin₁⟩ := exists_double_smoothing_bands_opens_cores U
    hbO (L := ⟨bandSet bO, n, bO, hbO, rfl⟩) rfl hc.ball₁ hc.ball₂ hc.disjoint hc.over₁ hc.under₁
    hc.face₁ hc.inter₁ hc.over₂ hc.under₂ hc.face₂ hc.inter₂ (T₁ := inftySmoothing)
    (C₁ := inftyArcs) (T₂ := inftySmoothing) (C₂ := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
    (Or.inr ⟨rfl, rfl⟩)
  have hset₁' : bandSet b₁ = refill b φ capPair ∪ φ '' diamondLoop := by
    have h1 := refill_smoothings hφ.2.2 hp hm hsetO 1 1
    simp only [if_true, if_neg hne] at h1
    rw [← hK, hset₁, refill_union, ← smoothPair_one_one]
    exact h1
  have hcube : {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 1} ⊆ standardBall :=
    fun p hp k => (hp k).le.trans (by norm_num)
  have hdisj : Disjoint (refill b φ capPair) (φ '' {p | ∀ k, |p k| < 1}) := by
    rw [disjoint_iff_inter_eq_empty, refill_inter hφ.2.2 capPair_subset_standardBall hcube,
      disjoint_capPair_unitCube.inter_eq, image_empty]
  -- the loop dropped
  obtain ⟨m, σ, hb₂, hset₂, hσ⟩ := hb₁.exists_diff_diamondLoop hφ hset₁' hdisj
  refine ⟨m, fun k => b₁ (σ k), hb₂, hset₂, fun i α β hαβ hout => ?_, fun x => ?_⟩
  · have hout' : ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, bO i (s, t) = b i (s, t) :=
      fun s hs t ht => hoffO' i s t (abs_le.2 ht) (hout s hs t ht)
    obtain ⟨i', a, w, e', hw, he', hwe, hwin⟩ := hwin₁ i α β hαβ fun s hs => by
      rw [hout' s hs 0 h0]
      constructor
      · rintro ⟨p, hp, hpx⟩
        exact hout s hs 0 h0 ⟨_, crossChart_mem_standardBall (by norm_num) (Or.inl rfl)
          (crossBox_subset_standardBall hp), hpx⟩
      · rintro ⟨p, hp, hpx⟩
        exact hout s hs 0 h0 ⟨_, crossChart_mem_standardBall (by norm_num) (Or.inl (neg_neg 1))
          (crossBox_subset_standardBall hp), hpx⟩
    have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
    have hmem : b₁ i' (a + w * α, e' * 0) ∈ refill b φ capPair := by
      rw [hwin α hα 0 h0, hout' α hα 0 h0]
      exact Or.inl ⟨⟨i, α, 0, by simp, rfl⟩, hout α hα 0 h0⟩
    obtain ⟨k, hk⟩ := hσ i' _ _ (by simp) hmem
    refine ⟨k, a, w, e', hw, he', hwe, fun s hs t ht => ?_⟩
    show b₁ (σ k) (a + w * s, e' * t) = b i (s, t)
    rw [hk, hwin s hs t ht, hout' s hs t ht]
  · -- the cores of the orbit bands: the old cores outside the ball and the centre lines
    have hcoreO : ∀ y : U, (∃ i s, bO i (s, 0) = y) ↔
        ((∃ i s, b i (s, 0) = y) ∧ y ∉ φ '' standardBall) ∨ y ∈ φ '' orbitCores := by
      intro y
      rw [h.core_iff hb hbO hwinO hoffO' y]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨j, u, hu, rfl⟩
        fin_cases j
        · exact ⟨_, Or.inl ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, rfl⟩
        · exact ⟨_, Or.inr ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩ | ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩, rfl⟩
        · obtain rfl : s = 0 := hs
          exact ⟨0, u, hu, rfl⟩
        · obtain rfl : s = 0 := hs
          exact ⟨1, u, hu, rfl⟩
    -- the cores after the two smoothings, in the coordinates of the ball
    have hbox₁ : crossChart (-1) 1 '' crossBox ⊆ standardBall := by
      rintro _ ⟨p, hp', rfl⟩
      exact crossChart_mem_standardBall (by norm_num) (Or.inl rfl)
        (crossBox_subset_standardBall hp')
    have hbox₂ : crossChart 1 1 '' crossBox ⊆ standardBall := by
      rintro _ ⟨p, hp', rfl⟩
      exact crossChart_mem_standardBall (by norm_num) (Or.inl rfl)
        (crossBox_subset_standardBall hp')
    have himg₁ : ∀ T : Set (EuclideanSpace ℝ (Fin 3)),
        (fun p => φ (crossChart (-1) 1 p)) '' T = φ '' (crossChart (-1) 1 '' T) :=
      fun T => (image_image _ _ _).symm
    have himg₂ : ∀ T : Set (EuclideanSpace ℝ (Fin 3)),
        (fun p => φ (crossChart 1 (- -1) p)) '' T = φ '' (crossChart 1 1 '' T) := fun T => by
      rw [neg_neg]
      exact (image_image _ _ _).symm
    simp only [himg₁, himg₂] at hcore₁
    -- a point of the ball whose image lies in the new picture lies in the turn-backs
    have hcap : ∀ q ∈ standardBall, φ q ∈ refill b φ capPair → q ∈ capPair := by
      rintro q hq (⟨-, hout⟩ | ⟨q', hq', hqq⟩)
      · exact absurd ⟨q, hq, rfl⟩ hout
      · rw [← hφ.2.2 (capPair_subset_standardBall hq') hq hqq]
        exact hq'
    -- the kept bands are the bands of `b₁` which lie in the new picture
    have hkept : ∀ y : U, (∃ k s, b₁ (σ k) (s, 0) = y) ↔
        (∃ i s, b₁ i (s, 0) = y) ∧ y ∈ refill b φ capPair := by
      intro y
      constructor
      · rintro ⟨k, s, rfl⟩
        refine ⟨⟨σ k, s, rfl⟩, ?_⟩
        rw [← hset₂]
        exact ⟨k, s, 0, h0', rfl⟩
      · rintro ⟨⟨i, s, rfl⟩, hy⟩
        obtain ⟨k, hk⟩ := hσ i s 0 h0' hy
        exact ⟨k, s, by rw [hk]⟩
    show (∃ k s, b₁ (σ k) (s, 0) = x) ↔ _
    rw [hkept x, hcore₁ x, hcoreO x]
    constructor
    · rintro ⟨(⟨hl | ⟨q, hq, rfl⟩, hn₁, hn₂⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), hx⟩
      · exact Or.inl hl
      · exact Or.inr ⟨q, mem_capCores_iff_mem_capPair.2
          ⟨hcap q (orbitCores_subset_standardBall hq) hx,
            Or.inl ⟨hq, fun hq' => hn₁ ⟨q, hq', rfl⟩, fun hq' => hn₂ ⟨q, hq', rfl⟩⟩⟩, rfl⟩
      · exact Or.inr ⟨q, mem_capCores_iff_mem_capPair.2
          ⟨hcap q (hbox₁ (image_mono inter_subset_right hq)) hx, Or.inr (Or.inl hq)⟩, rfl⟩
      · exact Or.inr ⟨q, mem_capCores_iff_mem_capPair.2
          ⟨hcap q (hbox₂ (image_mono inter_subset_right hq)) hx, Or.inr (Or.inr hq)⟩, rfl⟩
    · rintro (⟨hxb, hout⟩ | ⟨q, hq, rfl⟩)
      · obtain ⟨i, s, hx⟩ := hxb
        exact ⟨Or.inl ⟨Or.inl ⟨⟨i, s, hx⟩, hout⟩, fun hx' => hout (image_mono hbox₁ hx'),
          fun hx' => hout (image_mono hbox₂ hx')⟩, Or.inl ⟨⟨i, s, 0, h0', hx⟩, hout⟩⟩
      · obtain ⟨hqc, hq'⟩ := mem_capCores_iff_mem_capPair.1 hq
        have hqb : q ∈ standardBall := capPair_subset_standardBall hqc
        refine ⟨?_, Or.inr ⟨q, hqc, rfl⟩⟩
        rcases hq' with ⟨ho, hn₁, hn₂⟩ | hq' | hq'
        · refine Or.inl ⟨Or.inr ⟨q, ho, rfl⟩, ?_, ?_⟩
          · rintro ⟨q', hq', hqq⟩
            rw [hφ.2.2 (hbox₁ hq') hqb hqq] at hq'
            exact hn₁ hq'
          · rintro ⟨q', hq', hqq⟩
            rw [hφ.2.2 (hbox₂ hq') hqb hqq] at hq'
            exact hn₂ hq'
        · exact Or.inr (Or.inl ⟨q, hq', rfl⟩)
        · exact Or.inr (Or.inr ⟨q, hq', rfl⟩)

/-- **The bands of the two turn-backs, with their cores.**  Let `χ` be a chart of the open
subset `U` of `ℝ³` on an open set `Z` containing the standard ball: smooth, injective, of
positive Jacobian determinant.  Let the framed link `Ls` of `U`, swept out by the family of
bands `b`, meet the image of the standard ball in the image of the straight pair, the two
straight strips being lengthwise pieces of bands of `b` lying face up.  Then there is a framed
link which coincides with `Ls` outside the image of the standard ball and meets it in the image
of the two turn-backs, swept out by a family of bands in which every lengthwise piece of a band
of `b` outside the image of the standard ball is a lengthwise piece of a band, run through in a
way which keeps the side of the band, and whose cores are the cores of `b` outside the image of
the standard ball and the image of the centre lines of the two turn-backs. -/
theorem exists_capLink_cores (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) (hball : standardBall ⊆ Z)
    {Ls : FramedLink (𝓡 3) U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b)
    (hLs : (Ls : Set U) = bandSet b) {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0)
    (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0) (he₂ : |e₂| = 1) (hup₁ : 0 < c₁ * e₁) (hup₂ : 0 < c₂ * e₂)
    (hwin₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) = χ (strip 1 (1 / 16) (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) = χ (strip (-1) (1 / 16) (t, s)))
    (hins : Subtype.val '' (Ls : Set U) ∩ χ '' standardBall = χ '' straightPair 1 (1 / 16) 3) :
    ∃ (Le : FramedLink (𝓡 3) U) (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U), IsBandFamily (𝓡 3) b' ∧
      (Le : Set U) = bandSet b' ∧
      Subtype.val '' (Le : Set U) =
        (Subtype.val '' (Ls : Set U) \ χ '' standardBall) ∪ χ '' capPair ∧
      (∀ i α β, α ≤ β →
        (∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1,
          (b i (s, t) : EuclideanSpace ℝ (Fin 3)) ∉ χ '' standardBall) →
        ∃ i' a w e, w ≠ 0 ∧ |e| = 1 ∧ 0 < w * e ∧
          ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t)) ∧
      ∀ x : U, (∃ i s, b' i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ (x : EuclideanSpace ℝ (Fin 3)) ∉ χ '' standardBall) ∨
          (x : EuclideanSpace ℝ (Fin 3)) ∈ χ '' capCores := by
  obtain ⟨φ, hφ, hφχ, hsp⟩ := exists_isPairWindow_straightPair_opens U hZ hχ hχU hχdet hχi hball
    hc₁ he₁ hc₂ he₂ hwin₁ hwin₂ (by rw [← hLs]; exact hins)
  obtain ⟨n', b', hb', hset', hper, hcore⟩ := hsp.exists_capBands hφ hb fun j => by
    fin_cases j
    · exact hup₁
    · exact hup₂
  -- the images of a part of the ball under the chart and under the coordinate ball
  have himg : ∀ {T : Set (EuclideanSpace ℝ (Fin 3))}, T ⊆ standardBall → ∀ x : U,
      x ∈ φ '' T ↔ (x : EuclideanSpace ℝ (Fin 3)) ∈ χ '' T := by
    intro T hT x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hφχ p (hT hp)).symm⟩
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, hp, Subtype.ext (by rw [hφχ p (hT hp), hpx])⟩
  refine ⟨⟨bandSet b', n', b', hb', rfl⟩, n', b', hb', rfl, ?_, fun i α β hαβ hout =>
    hper i α β hαβ fun s hs t ht => ?_, fun x => ?_⟩
  · show Subtype.val '' bandSet b' = _
    rw [hset', image_val_refill hφχ capPair_subset_standardBall, hLs]
  · rw [himg subset_rfl]
    exact hout s hs t ht
  · rw [hcore x, himg subset_rfl,
      himg (capCores_subset_capPair.trans capPair_subset_standardBall)]

end TwoStrand

end Skein
