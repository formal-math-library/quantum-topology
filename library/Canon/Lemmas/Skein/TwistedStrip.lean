/-
A strip system whose second strip is closed up by a band of the smoothing with a half twist
carries no framed link.
-/
import Canon.Lemmas.Skein.StripSystem
import Canon.Lemmas.Skein.SmoothingPieces
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Topology.TwistedNecklace

/-!
# A twisted strip is not part of a framed link

Take a strip system around a coordinate cube and draw the standard `0`-smoothing inside the cube.
If the two ends of the second strip are the two ends of one band of the smoothing, and the
transverse coordinates of the strip and of the band agree at one end and are opposite at the
other, then the strip and the band form a Möbius band.  This Möbius band is closed, connected and
disjoint from the rest of the picture, so it would be a whole band of any band family sweeping
out the picture; but a band is an embedded annulus, and a Möbius band made of two rectangles is
not one (`Necklace.not_twisted`).

## Main result

* `Skein.IsStripSystem.not_twisted`: the union of the bands, the strips and the `0`-smoothing is
  then not swept out by any band family.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- Reflecting the first coordinate of the rectangle `[0, 1] × [-1, 1]` does not change the image
of the rectangle under a map. -/
theorem twistedStrip_image_flip {X : Type*} (f : ℝ × ℝ → X) :
    (fun p : ℝ × ℝ => f (1 - p.1, p.2)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      f '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨(1 - p.1, p.2), ⟨⟨by linarith [hp1.2], by linarith [hp1.1]⟩, hp2⟩, rfl⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨(1 - p.1, p.2), ⟨⟨by linarith [hp1.2], by linarith [hp1.1]⟩, hp2⟩, ?_⟩
    simp

/-- **A twisted strip is not part of a framed link.**  Consider a strip system around the cube
whose first strip runs from the north side of the cube (`x ↦ underStrip (3, x)`) to its west side
(`y ↦ overStrip (-3, y)`), and whose second strip runs from the east side (`y ↦ overStrip (3, y)`)
to the south side (`x ↦ underStrip (-3, x)`), all four sides with the transverse coordinate of
the strip as coordinate.  Then the union of the bands, the strips and the image of the standard
`0`-smoothing is not swept out by any band family: the second strip and the band of the smoothing
from the south side to the east side form a Möbius band, which is a connected component of this
union, whereas the components of a set swept out by a band family are annuli. -/
theorem IsStripSystem.not_twisted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] {m : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {bZ : Fin m → ℝ × ℝ → M} {S : Fin 2 → ℝ × ℝ → M}
    {a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsStripSystem I φ bZ S a c)
    (ha0 : ∀ t, a 0 t = underStrip (3, t)) (hc0 : ∀ t, c 0 t = overStrip (-3, t))
    (ha1 : ∀ t, a 1 t = overStrip (3, t)) (hc1 : ∀ t, c 1 t = underStrip (-3, t))
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → M} (hb' : IsBandFamily I b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' (zeroSmoothing ∩ standardBall)) :
    False := by
  have hφc : Continuous φ := h.contMDiff.continuous
  have e1 : |(1 : ℝ)| = 1 := abs_one
  have em : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have e3 : (3 : ℝ) * -1 = -3 := by norm_num
  have hR : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hRc : IsConnected (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (isConnected_Icc (by norm_num)).prod (isConnected_Icc (by norm_num))
  -- inside the cube, each strip lies on one band of the smoothing
  have hs1 : ∀ x ∈ S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), x ∈ φ '' standardBall →
      x ∈ φ '' smoothingArc 1 (-1) := by
    rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ hx
    rcases h.eq_of_mem_ball 1 u hu t ht hx with rfl | rfl
    · rw [h.start 1 t ht, ha1]
      have hmem := overStrip_mem_smoothingArc e1 em ht
      rw [mul_one] at hmem
      exact mem_image_of_mem _ hmem
    · rw [h.stop 1 t ht, hc1]
      have hmem := underStrip_mem_smoothingArc e1 em ht
      rw [e3] at hmem
      exact mem_image_of_mem _ hmem
  have hs0 : ∀ x ∈ S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), x ∈ φ '' standardBall →
      x ∈ φ '' smoothingArc (-1) 1 := by
    rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ hx
    rcases h.eq_of_mem_ball 0 u hu t ht hx with rfl | rfl
    · rw [h.start 0 t ht, ha0]
      have hmem := underStrip_mem_smoothingArc em e1 ht
      rw [mul_one] at hmem
      exact mem_image_of_mem _ hmem
    · rw [h.stop 0 t ht, hc0]
      have hmem := overStrip_mem_smoothingArc em e1 ht
      rw [e3] at hmem
      exact mem_image_of_mem _ hmem
  have hdB : Disjoint (φ '' smoothingArc 1 (-1)) (φ '' smoothingArc (-1) 1) := by
    have hd := disjoint_image_smoothingArc h.injOn 1 (-1)
    rwa [neg_neg] at hd
  have hsubB : ∀ α β : ℝ, φ '' smoothingArc α β ⊆ φ '' standardBall := fun α β =>
    image_mono (smoothingArc_subset_standardBall α β)
  -- the Möbius band `K` and the rest `K'` of the picture
  obtain ⟨K, hK⟩ : ∃ K, K = S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ φ '' smoothingArc 1 (-1) :=
    ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = bandSet bZ ∪ S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      φ '' smoothingArc (-1) 1 := ⟨_, rfl⟩
  have hUK : bandSet b' = K ∪ K' := by
    rw [hU, zeroSmoothing_inter_standardBall, image_union, hK, hK']
    ext x
    simp only [mem_union]
    tauto
  have hKcl : IsClosed K := by
    rw [hK]
    exact (hR.image_of_continuousOn (h.continuousOn 1)).isClosed.union
      (isClosed_image_smoothingArc hφc e1 em)
  have hK'cl : IsClosed K' := by
    rw [hK', bandSet_eq_iUnion]
    exact ((isClosed_iUnion_of_finite fun i => (h.isBandFamily.isCompact_band i).isClosed).union
      (hR.image_of_continuousOn (h.continuousOn 0)).isClosed).union
      (isClosed_image_smoothingArc hφc em e1)
  have hdisj : Disjoint K K' := by
    rw [hK, hK', Set.disjoint_left]
    rintro x (hx | hx) ((hy | hy) | hy)
    · exact Set.disjoint_left.mp (h.disjoint_bandSet 1) hx hy
    · exact Set.disjoint_left.mp h.disjoint_strip hy hx
    · exact Set.disjoint_left.mp hdB (hs1 x hx (hsubB _ _ hy)) hy
    · exact Set.disjoint_left.mp h.disjoint_ball hy (hsubB _ _ hx)
    · exact Set.disjoint_left.mp hdB hx (hs0 x hy (hsubB _ _ hx))
    · exact Set.disjoint_left.mp hdB hx hy
  have hKconn : IsConnected K := by
    rw [hK]
    have h11 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
    have hmem : S 1 (1, 0) ∈ S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := mem_image_of_mem _ h11
    refine IsConnected.union ⟨S 1 (1, 0), hmem, hs1 _ hmem ?_⟩
      (hRc.image _ (h.continuousOn 1)) (isConnected_image_smoothingArc hφc e1 em)
    rw [h.stop 1 0 h11.2, hc1]
    exact mem_image_of_mem _ (underStrip_mem_standardBall
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
  -- the Möbius band is one band of the family
  obtain ⟨j, hj⟩ := FinitePieces.exists_subset (fun i => (hb'.isCompact_band i).isClosed)
    hb'.pairwise_disjoint_band hKconn
    (by rw [← bandSet_eq_iUnion, hUK]; exact subset_union_left)
  have hjK : band b' j ⊆ K := by
    have hsub : band b' j ⊆ K ∪ K' := by
      rw [← hUK, bandSet_eq_iUnion]
      exact subset_iUnion _ j
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (hb'.isConnected_band j).isPreconnected K K' hKcl hK'cl hsub
      (by rw [hdisj.inter_eq, inter_empty]) with h' | h'
    · exact h'
    · obtain ⟨x, hx⟩ := hKconn.nonempty
      exact absurd (h' (hj hx)) (Set.disjoint_left.mp hdisj hx)
  have hKeq : K = range (hb'.annulus j) := by
    rw [hb'.range_annulus]
    exact subset_antisymm hj hjK
  -- and a Möbius band is not an annulus
  have hflip : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      ((1 - p.1, p.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hmemArc : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      arcPiece 1 (-1) (1 - p.1, p.2) ∈ smoothingArc 1 (-1) := fun p hp => by
    rw [← image_arcPiece e1 em]
    exact mem_image_of_mem _ (hflip p hp)
  refine Necklace.not_twisted (hb'.annulus j) (hb'.annulus_injective j) (S 1)
    (fun p => φ (arcPiece 1 (-1) (1 - p.1, p.2))) (h.continuousOn 1) ?_ (h.injOn_strip 1)
    ?_ ?_ ?_ ?_ ?_
  · exact (hφc.comp ((continuous_arcPiece 1 (-1)).comp (by fun_prop))).continuousOn
  · intro p hp q hq hpq
    have h1 := h.injOn (smoothingArc_subset_standardBall _ _ (hmemArc p hp))
      (smoothingArc_subset_standardBall _ _ (hmemArc q hq)) hpq
    have h2 := injOn_arcPiece e1 em (hflip p hp) (hflip q hq) h1
    rw [Prod.mk.injEq] at h2
    exact Prod.ext (by linarith [h2.1]) h2.2
  · intro t ht
    show S 1 (1, t) = φ (arcPiece 1 (-1) (1 - 0, t))
    rw [h.stop 1 t ht, hc1, sub_zero, arcPiece_one e1 em ht, e3, one_mul]
  · intro t ht
    show φ (arcPiece 1 (-1) (1 - 1, t)) = S 1 (0, -t)
    rw [sub_self, arcPiece_zero e1 em ht, h.start 1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      ha1, mul_one, neg_one_mul]
  · intro u hu t ht u' hu' t' ht' heq
    apply h.eq_of_mem_ball 1 u hu t ht
    rw [heq]
    exact mem_image_of_mem _ (smoothingArc_subset_standardBall _ _ (hmemArc (u', t') ⟨hu', ht'⟩))
  · rw [← hKeq, hK, twistedStrip_image_flip fun p => φ (arcPiece 1 (-1) p),
      ← image_arcPiece e1 em, image_image]

end Skein
