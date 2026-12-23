/-
The framed links which are a pair of bands about the axis in a chart of the standard ball.
-/
import Canon.Lemmas.Skein.TwoStrand.BraidModel
import Canon.Lemmas.Skein.StripMoveChart
import Canon.Lemmas.Skein.ChartOfDet

/-!
# The pairs of bands about the axis as framed links

Let a family of bands of an open subset `U` of `ℝ³` run through a chart of the standard ball as
the straight pair, its two strips being lengthwise windows of bands.  For every choice of the
angles `φ` by which the cross-sections are turned, the strip move of
`Canon.Lemmas.Skein.StripMoveChart` carries the bands to a family of bands which is the pair
`Skein.TwoStrand.rigidPair φ` in the chart, with the two bands of the pair as lengthwise windows
in the old parameters, and which sweeps out the same set outside the chart
(`Skein.TwoStrand.exists_bands_rigidPair`).
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwoStrand

open StripTube

/-- **The pairs of bands about the axis as families of bands.**  Let `χ` be a chart of the open
subset `U` of `ℝ³` on an open set `Z` containing the standard ball, and let the bands `b` of `U`
meet the image of the standard ball in the straight pair, the strip `k` of the pair being a
lengthwise window of the band `ι k`.  Let `φ k` be smooth angles which are multiples of a full
turn outside the standard ball.  Then there is a family of bands `b'` of `U` which sweeps out the
same set as `b` outside the image of the standard ball, meets it in the pair of bands about the
axis with cross-sections turned by `φ`, and has the band `k` of the pair as a lengthwise window
of its band `ι k`, in the parameters of the old window. -/
theorem exists_bands_rigidPair (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) (hball : standardBall ⊆ Z)
    {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b)
    {ι : Fin 2 → Fin n} {t₀ c e : Fin 2 → ℝ}
    (hwin : ∀ k, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b (ι k) (t₀ k + c k * t, e k * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (strip (sgn k) (1 / 16) (t, s)))
    (hin : Subtype.val '' bandSet b ∩ χ '' standardBall = χ '' straightPair 1 (1 / 16) 3)
    {φ : Fin 2 → ℝ → ℝ} (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    (hφe : ∀ k y, 3 < |y| → exp (φ k y * I) = 1) :
    ∃ b' : Fin n → ℝ × ℝ → U, IsBandFamily (𝓡 3) b' ∧
      (∀ k, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        (b' (ι k) (t₀ k + c k * t, e k * s) : EuclideanSpace ℝ (Fin 3)) =
          χ (rigidPair φ k (t, s))) ∧
      Subtype.val '' bandSet b' ∩ χ '' standardBall = χ '' pic (rigidPair φ) ∧
      Subtype.val '' bandSet b' \ χ '' standardBall =
        Subtype.val '' bandSet b \ χ '' standardBall := by
  classical
  have h0ball : (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by simp
  obtain ⟨c₀, c', hcχ, hc, -⟩ :=
    IsChartOn.exists_of_contDiffOn_opens U hZ ⟨0, hball h0ball⟩ hχ hχU hχdet hχi
  have hmove := isStripMove_centre hφe
  have hcyl : cyl (Icc (-3 : ℝ) 3) 2 ⊆ Z := cyl_subset_standardBall.trans hball
  have hinj : Injective (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) := Subtype.val_injective
  set Y : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p ∈ Z ∧ p ∉ standardBall ∧ χ p ∈ Subtype.val '' bandSet b} with hYdef
  -- the picture of the bands in the chart
  have hX : bandSet b ∩ c₀ '' Z = c₀ '' (Y ∪ (⋃ i, StripTube.strip (centre₀ i) (halfWidth i)) ∩
      slab (Icc (-3 : ℝ) 3)) := by
    rw [iUnion_strip₀_inter_slab]
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      by_cases hpB : p ∈ standardBall
      · have h1 : χ p ∈ Subtype.val '' bandSet b ∩ χ '' standardBall :=
          ⟨⟨c₀ p, hx, hcχ p hp⟩, p, hpB, rfl⟩
        rw [hin] at h1
        obtain ⟨p', hp', hpp'⟩ := h1
        have h2 : p' = p := hχi (hball (straightPair_subset_standardBall hp')) hp hpp'
        subst h2
        exact ⟨p', Or.inr hp', rfl⟩
      · exact ⟨p, Or.inl ⟨hp, hpB, c₀ p, hx, hcχ p hp⟩, rfl⟩
    · rintro ⟨p, (⟨hp, -, x, hx, hxp⟩ | hp), rfl⟩
      · have h2 : x = c₀ p := hinj (hxp.trans (hcχ p hp).symm)
        subst h2
        exact ⟨hx, p, hp, rfl⟩
      · have hpB := straightPair_subset_standardBall hp
        have h1 : χ p ∈ Subtype.val '' bandSet b ∩ χ '' standardBall := by
          rw [hin]
          exact ⟨p, hp, rfl⟩
        obtain ⟨x, hx, hxp⟩ := h1.1
        have h2 : x = c₀ p := hinj (hxp.trans (hcχ p (hball hpB)).symm)
        subst h2
        exact ⟨hx, p, hball hpB, rfl⟩
  have hYZ : Y ⊆ Z := fun p hp => hp.1
  -- the rest of the bands in the chart is far from the axis
  have hYfar : ∀ p ∈ Y, p 0 ∈ Icc (-3 : ℝ) 3 → 3 < ‖cx p‖ := by
    intro p hp h0
    by_contra hle
    rw [not_lt] at hle
    refine hp.2.1 fun i => ?_
    have hre : |p 1| ≤ ‖cx p‖ := Complex.abs_re_le_norm (cx p)
    have him : |p 2| ≤ ‖cx p‖ := Complex.abs_im_le_norm (cx p)
    fin_cases i
    · exact abs_le.2 h0
    · show |p 1| ≤ 3
      linarith
    · show |p 2| ≤ 3
      linarith
  have hY1 : ∀ p ∈ Y, p 0 ∈ Icc (-3 : ℝ) 3 → ∀ i, (1 : ℝ) < ‖cx p - centre₀ i (p 0)‖ := by
    intro p hp h0 i
    have h1 := hYfar p hp h0
    have h2 := norm_sub_norm_le (cx p) (centre₀ i (p 0))
    rw [norm_centre₀] at h2
    linarith
  have hY2 : ∀ p ∈ Y, p 0 ∈ Icc (-3 : ℝ) 3 →
      ∀ i, p ∉ IsStripMove.moved halfWidth centre φ i := by
    intro p hp h0 i hpi
    have h1 : p ∈ (⋃ k, IsStripMove.moved halfWidth centre φ k) ∩ slab (Icc (-3 : ℝ) 3) :=
      ⟨mem_iUnion.2 ⟨i, hpi⟩, h0⟩
    rw [iUnion_moved_inter_slab] at h1
    exact hp.2.1 (pic_rigidPair_subset φ h1)
  obtain ⟨hb', hset⟩ := hmove.isBandFamily_chartMap hc hcyl contDiff_centre₀ contDiff_centre hφ
    hb hX hYZ hY1 hY2
  rw [iUnion_moved_inter_slab] at hset
  refine ⟨_, hb', fun k t ht s hs => ?_, ?_, ?_⟩
  · -- the windows
    have hq : ((t, s) : ℝ × ℝ) ∈ rect := ⟨ht, hs⟩
    have hm₀ : pt t (centre₀ k t + s * halfWidth k t) ∈ Z := by
      rw [pt_centre₀]
      refine hball (straightPair_subset_standardBall ?_)
      rw [← pic_strip]
      exact mem_pic.2 ⟨k, (t, s), hq, rfl⟩
    have hm : pt t (centre k t + s * (exp (φ k t * I) * halfWidth k t)) ∈ Z := by
      rw [pt_centre]
      exact hball (rigidPair_mem_standardBall φ k hq)
    have h1 : b (ι k) (t₀ k + c k * t, e k * s) =
        c₀ (pt t (centre₀ k t + s * halfWidth k t)) :=
      hinj (by rw [hwin k t ht s hs, hcχ _ hm₀, pt_centre₀])
    show ((chartMap c₀ c' Z (stripMap (1 / 2) 1 centre₀ centre φ)
      (b (ι k) (t₀ k + c k * t, e k * s)) : U) : EuclideanSpace ℝ (Fin 3)) = _
    rw [h1, hmove.chartMap_strip hc hcyl k ht (abs_le.2 hs), hcχ _ hm, pt_centre]
  · -- inside the chart of the standard ball
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, p, hp, hpx⟩
      rw [hset] at hx
      rcases hx with ⟨-, hxZ⟩ | ⟨p', (hp' | hp'), rfl⟩
      · exact absurd ⟨p, hball hp, hinj ((hcχ p (hball hp)).trans hpx)⟩ hxZ
      · have h2 : p = p' := hχi (hball hp) hp'.1 (hpx.trans (hcχ p' hp'.1))
        exact absurd (h2 ▸ hp) hp'.2.1
      · exact ⟨p', hp', (hcχ p' (hball (pic_rigidPair_subset φ hp'))).symm⟩
    · rintro ⟨p, hp, rfl⟩
      have hpB := pic_rigidPair_subset φ hp
      refine ⟨⟨c₀ p, ?_, hcχ p (hball hpB)⟩, p, hpB, rfl⟩
      rw [hset]
      exact Or.inr ⟨p, Or.inr hp, rfl⟩
  · -- outside
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      rw [hset] at hx
      rcases hx with ⟨hxb, -⟩ | ⟨p', (hp' | hp'), rfl⟩
      · exact ⟨⟨x, hxb, rfl⟩, hy⟩
      · obtain ⟨x', hx', hx'p⟩ := hp'.2.2
        exact ⟨⟨x', hx', by rw [hx'p, hcχ p' hp'.1]⟩, hy⟩
      · have hpB := pic_rigidPair_subset φ hp'
        exact absurd ⟨p', hpB, (hcχ p' (hball hpB)).symm⟩ hy
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨⟨x, ?_, rfl⟩, hy⟩
      rw [hset]
      by_cases hxZ : x ∈ c₀ '' Z
      · obtain ⟨p, hp, rfl⟩ := hxZ
        have hpB : p ∉ standardBall := fun h => hy ⟨p, h, (hcχ p hp).symm⟩
        exact Or.inr ⟨p, Or.inl ⟨hp, hpB, c₀ p, hx, hcχ p hp⟩, rfl⟩
      · exact Or.inl ⟨hx, hxZ⟩

end Skein.TwoStrand
