/-
Relative framed links under diffeomorphisms which carry a part of one region into another.
-/
import Canon.Lemmas.Skein.Relative.Inclusion
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.SlabBand
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Projections

/-!
# Pushing relative framed links from one region into another

Let `N` and `N'` be regions of a manifold `W` with framed points `ξ` on the boundary of `N'`, and
let `Φ` be a diffeomorphism of `W` which fixes the framed points and carries the part of `N` in
some open set `U` into `N'` (`Skein.IsRegionPush`).  Then `Φ` carries the relative framed links
of `N` that lie in `U` to relative framed links of `N'`, isotopies of bands in `U` to isotopies
of bands, and, when it preserves the orientation, skein triples and unions with trivial framed
knots in `U` to such.

The open set `U` is not part of the statements below: each object of `N` (a link, an isotopy of
bands, a skein triple, a union with a trivial knot) lies in a compact subset `C` of `N`, and the
statement holds for every `Φ` which pushes `C` into `N'`.

## Main definitions and results

* `Skein.IsRegionPush I N N' ξ C Φ`: the diffeomorphism `Φ` pushes the part `C` of `N` into `N'`.
* `Skein.IsRelLinkParam.regionPush`, `Skein.Directed.IsRelLink.regionPush`: relative framed links.
* `Skein.Directed.RelBandIsotopic.exists_regionPush`: isotopies of bands.
* `Skein.relBandIsotopic_image_of_family`: a moving push moves a link by an isotopy of bands.
* `Skein.Directed.IsRelSkeinTriple.exists_regionPush`,
  `Skein.Directed.IsRelTrivialUnion.exists_regionPush`: the skein relations.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

section Sets

variable {W X : Type*}

/-- The set swept out by the composites `g ∘ a j` of a family of rectangles is the image under
`g` of the set swept out by the rectangles. -/
theorem arcSet_comp_eq_image (g : W → X) {m : ℕ} (a : Fin m → ℝ × ℝ → W) :
    arcSet (fun j p => g (a j p)) = g '' arcSet a := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨a j (s, t), ⟨j, s, t, hs0, hs1, ht, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨j, s, t, hs0, hs1, ht, rfl⟩, rfl⟩
    exact ⟨j, s, t, hs0, hs1, ht, rfl⟩

/-- The set swept out by a family of rectangles is the union of the images of the rectangle
`[0, 1] × [-1, 1]`. -/
theorem arcSet_eq_iUnion_image {m : ℕ} (a : Fin m → ℝ × ℝ → W) :
    arcSet a = ⋃ j, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  simp only [arcSet, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_Icc, Prod.exists,
    abs_le]
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨j, s, t, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩
  · rintro ⟨j, s, t, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩
    exact ⟨j, s, t, hs0, hs1, ht, rfl⟩

/-- The image of the set swept out by bands and rectangles is swept out by their images. -/
theorem image_bandSet_union_arcSet {X : Type*} (Φ : W → X) {n m : ℕ}
    (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) :
    Φ '' (bandSet b ∪ arcSet a) =
      bandSet (fun i p => Φ (b i p)) ∪ arcSet (fun j p => Φ (a j p)) := by
  rw [image_union, bandSet_comp, arcSet_comp_eq_image]

end Sets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {N N' : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-! ### Pushes of a part of a region into another region -/

variable (I) in
/-- The map `Φ` of `W` *pushes the part `C` of the region `N` into the region `N'`*, keeping the
framed points `ξ`: it is smooth with a smooth inverse, it fixes the points of the framed points,
and it maps the points of `N` in some open set containing `C` into `N'`. -/
structure IsRegionPush (N N' : Set W) {k : ℕ} (ξ : Fin k → ℝ → W) (C : Set W) (Φ : W → W) :
    Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff I I ∞ Φ
  /-- The map has a smooth inverse. -/
  exists_inverse : ∃ Ψ : W → W, ContMDiff I I ∞ Ψ ∧ LeftInverse Ψ Φ ∧ RightInverse Ψ Φ
  /-- The map carries the part of `N` in an open set around `C` into `N'`. -/
  exists_open : ∃ U : Set W, IsOpen U ∧ C ⊆ U ∧ ∀ x ∈ N ∩ U, Φ x ∈ N'
  /-- The map fixes the framed points. -/
  fix : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Φ (ξ i t) = ξ i t

namespace IsRegionPush

variable {C C' : Set W} {Φ : W → W}

/-- A push of a part of a region pushes every smaller part. -/
theorem mono (h : IsRegionPush I N N' ξ C Φ) (hC : C' ⊆ C) : IsRegionPush I N N' ξ C' Φ := by
  obtain ⟨U, hU, hCU, hmaps⟩ := h.exists_open
  exact ⟨h.contMDiff, h.exists_inverse, ⟨U, hU, hC.trans hCU, hmaps⟩, h.fix⟩

/-- A push is injective. -/
theorem injective (h : IsRegionPush I N N' ξ C Φ) : Injective Φ := by
  obtain ⟨Ψ, -, hΨΦ, -⟩ := h.exists_inverse
  exact hΨΦ.injective

/-- A push carries the points of `C` in `N` into `N'`. -/
theorem mem_region (h : IsRegionPush I N N' ξ C Φ) {x : W} (hxC : x ∈ C) (hx : x ∈ N) :
    Φ x ∈ N' := by
  obtain ⟨U, -, hCU, hmaps⟩ := h.exists_open
  exact hmaps x ⟨hx, hCU hxC⟩

/-- A push carries the points of `C` in the interior of `N` into the interior of `N'`. -/
theorem mem_interior (h : IsRegionPush I N N' ξ C Φ) {x : W} (hxC : x ∈ C)
    (hx : x ∈ interior N) : Φ x ∈ interior N' := by
  obtain ⟨U, hU, hCU, hmaps⟩ := h.exists_open
  obtain ⟨Ψ, hΨ, hΨΦ, hΦΨ⟩ := h.exists_inverse
  have himg : Φ '' (interior N ∩ U) = Ψ ⁻¹' (interior N ∩ U) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change Ψ (Φ z) ∈ interior N ∩ U
      rwa [hΨΦ z]
    · intro hy
      exact ⟨Ψ y, hy, hΦΨ y⟩
  have hopen : IsOpen (Φ '' (interior N ∩ U)) := by
    rw [himg]
    exact (isOpen_interior.inter hU).preimage hΨ.continuous
  have hsub : Φ '' (interior N ∩ U) ⊆ N' := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps z ⟨interior_subset hz.1, hz.2⟩
  exact interior_maximal hsub hopen (mem_image_of_mem Φ ⟨hx, hCU hxC⟩)

/-- A push carries interior points of the manifold to interior points. -/
theorem isInteriorPoint (h : IsRegionPush I N N' ξ C Φ) {x : W} (hx : I.IsInteriorPoint x) :
    I.IsInteriorPoint (Φ x) := by
  obtain ⟨Ψ, hΨ, hΨΦ, hΦΨ⟩ := h.exists_inverse
  exact isInteriorPoint_of_rightInverse (h.contMDiff.mdifferentiable (by simp))
    (hΨ.mdifferentiable (by simp)) hΨΦ hΦΨ hx

/-- The differential of a push is injective at every point. -/
theorem injective_mfderiv (h : IsRegionPush I N N' ξ C Φ) (x : W) :
    Injective (mfderiv I I Φ x) := by
  obtain ⟨Ψ, hΨ, hΨΦ, -⟩ := h.exists_inverse
  exact injective_mfderiv_of_leftInverse (h.contMDiff.mdifferentiable (by simp) x)
    (hΨ.mdifferentiable (by simp) _) hΨΦ

end IsRegionPush

variable [T2Space W] [IsManifold I ∞ W]

/-! ### Compactness -/

/-- The set swept out by the bands of a relative framed link is compact. -/
theorem IsRelLinkParam.isCompact {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (hp : IsRelLinkParam I N ξ b a) : IsCompact (bandSet b ∪ arcSet a) := by
  refine IsCompact.union ?_ ?_
  · rw [bandSet_eq_iUnion]
    exact isCompact_iUnion fun i => hp.1.isCompact_band i
  · rw [arcSet_eq_iUnion_image]
    exact isCompact_iUnion fun j => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hp.2.2.1 j).continuousOn

/-- The set swept out by the bands of a relative framed link lies in the region. -/
theorem IsRelLinkParam.subset_region {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I N ξ b a) : bandSet b ∪ arcSet a ⊆ N := by
  rintro x (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
  · exact interior_subset (hp.2.1 i s t ht)
  · exact (hp.2.2.2.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1

/-- A relative framed link is compact. -/
theorem Directed.IsRelLink.isCompact_of_isRelLink {L : Set W} (h : Directed.IsRelLink I N ξ L) :
    IsCompact L := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  exact hp.isCompact

/-- A relative framed link lies in its region. -/
theorem Directed.IsRelLink.subset_of_isRelLink {L : Set W} (h : Directed.IsRelLink I N ξ L) :
    L ⊆ N := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  exact hp.subset_region

/-! ### Relative framed links -/

/-- A push of a relative framed link of `N` into `N'` carries its bands to the bands of a
relative framed link of `N'`. -/
theorem IsRelLinkParam.regionPush {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (hp : IsRelLinkParam I N ξ b a) {Φ : W → W}
    (hΦ : IsRegionPush I N N' ξ (bandSet b ∪ arcSet a) Φ)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary I N') :
    IsRelLinkParam I N' ξ (fun i p => Φ (b i p)) (fun j p => Φ (a j p)) := by
  obtain ⟨hb, hbN, hsm, himm, hainj, hba, haN, hends, hall⟩ := hp
  have hinj : Injective Φ := hΦ.injective
  have hbC : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ bandSet b ∪ arcSet a := fun i s t ht =>
    Or.inl ⟨i, s, t, ht, rfl⟩
  have haC : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p ∈ bandSet b ∪ arcSet a :=
    fun j p hp => Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hb.comp_of_injOn hΦ.contMDiff hinj.injOn (fun x _ => hΦ.injective_mfderiv x)
      (fun x hx => ?_), fun i s t ht => hΦ.mem_interior (hbC i s t ht) (hbN i s t ht),
    fun j => hΦ.contMDiff.comp_contMDiffOn (hsm j), fun j p hp => ?_,
    fun j j' p hp p' hp' e => hainj j j' p hp p' hp' (hinj e),
    fun i j s t ht p hp e => hba i j s t ht p hp (hinj e), fun j p hp => ⟨?_, ?_, ?_⟩,
    fun j => ?_, fun i => ?_⟩
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact hΦ.isInteriorPoint (hb.2.2.2.2 i s t ht)
  · have hcomp : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (Φ ∘ a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p =
        (mfderiv I I Φ (a j p)).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
      mfderiv_comp_mfderivWithin p (hΦ.contMDiff.mdifferentiable (by simp) _)
        ((hsm j).mdifferentiableOn (by simp) p hp) (SlabBand.uniqueMDiffOn_rect p hp)
    change Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (Φ ∘ a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p)
    rw [hcomp]
    exact (hΦ.injective_mfderiv _).comp (himm j p hp)
  · exact hΦ.mem_region (haC j p hp) (haN j p hp).1
  · intro hmem
    by_contra hne
    have hnb : a j p ∉ regionBoundary I N := fun h => hne ((haN j p hp).2.1 h)
    have hint : a j p ∈ interior N := by
      by_contra h
      exact hnb (Or.inl ⟨subset_closure (haN j p hp).1, h⟩)
    have hW : I.IsInteriorPoint (a j p) := by
      by_contra h
      exact hnb (Or.inr ⟨(haN j p hp).1, (I.isBoundaryPoint_iff_not_isInteriorPoint _).2 h⟩)
    rcases hmem with hf | hbd
    · exact hf.2 (hΦ.mem_interior (haC j p hp) hint)
    · exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hbd.2 (hΦ.isInteriorPoint hW)
  · obtain ⟨i, i', hi⟩ := hends j
    have hneg : -p.2 ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩
    rintro (h0 | h1)
    · change Φ (a j p) ∈ regionBoundary I N'
      rw [show p = (0, p.2) from Prod.ext h0 rfl, (hi p.2 hp.2).1, hΦ.fix i _ hneg]
      exact hξ i _ hneg
    · change Φ (a j p) ∈ regionBoundary I N'
      rw [show p = (1, p.2) from Prod.ext h1 rfl, (hi p.2 hp.2).2, hΦ.fix i' _ hp.2]
      exact hξ i' _ hp.2
  · obtain ⟨i, i', hi⟩ := hends j
    refine ⟨i, i', fun t ht => ⟨?_, ?_⟩⟩
    · change Φ (a j (0, t)) = ξ i (-t)
      rw [(hi t ht).1]
      exact hΦ.fix i _ ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
    · change Φ (a j (1, t)) = ξ i' t
      rw [(hi t ht).2]
      exact hΦ.fix i' _ ht
  · obtain ⟨j, hj⟩ := hall i
    refine ⟨j, hj.imp (fun h => ?_) fun h => ?_⟩
    · change Φ (a j (0, 0)) = ξ i 0
      rw [h]
      exact hΦ.fix i _ h00
    · change Φ (a j (1, 0)) = ξ i 0
      rw [h]
      exact hΦ.fix i _ h00

/-- A push of a relative framed link of `N` into `N'` carries it to a relative framed link of
`N'`. -/
theorem Directed.IsRelLink.regionPush {L : Set W} (hL : Directed.IsRelLink I N ξ L) {Φ : W → W}
    (hΦ : IsRegionPush I N N' ξ L Φ)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary I N') :
    Directed.IsRelLink I N' ξ (Φ '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  exact ⟨n, m, _, _, hp.regionPush hΦ hξ, image_bandSet_union_arcSet Φ b a⟩

/-! ### Isotopies of bands -/

/-- A smooth family of maps which, at every time in `[0, 1]`, carries the bands of one relative
framed link to the bands of a relative framed link of `N'` moves the link by an isotopy of
bands. -/
theorem relBandIsotopic_image_of_family {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (Φ : ℝ → W → W) (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × W => Φ p.1 p.2)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1,
      IsRelLinkParam I N' ξ (fun i p => Φ u (b i p)) (fun j p => Φ u (a j p))) :
    Directed.RelBandIsotopic I N' ξ (Φ 0 '' (bandSet b ∪ arcSet a))
      (Φ 1 '' (bandSet b ∪ arcSet a)) := by
  refine ⟨n, m, fun u i p => Φ u (b i p), fun u j p => Φ u (a j p), fun i => ?_, fun j => ?_, hp,
    image_bandSet_union_arcSet _ b a, image_bandSet_union_arcSet _ b a⟩
  · have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, b i q.2)) :=
      contDiff_fst.contMDiff.prodMk ((hb i).comp contDiff_snd.contMDiff)
    exact hΦ.comp h2
  · have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, a j q.2)) (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((ha j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    exact hΦ.comp_contMDiffOn h2

/-- The links of an isotopy of bands of `N` lie in a compact part `C` of `N`, and every push of
`C` into `N'` carries the isotopy to an isotopy of bands of `N'`. -/
theorem Directed.RelBandIsotopic.exists_regionPush {L L' : Set W}
    (h : Directed.RelBandIsotopic I N ξ L L') :
    ∃ C : Set W, IsCompact C ∧ C ⊆ N ∧ L ⊆ C ∧ L' ⊆ C ∧ ∀ (N' : Set W) (Φ : W → W),
      IsRegionPush I N N' ξ C Φ → (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary I N') →
      Directed.RelBandIsotopic I N' ξ (Φ '' L) (Φ '' L') := by
  obtain ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  set Q : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set C : Set W := (⋃ i, (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) '' Q) ∪
    ⋃ j, (fun q : ℝ × ℝ × ℝ => a q.1 j q.2) '' Q with hC
  have hsub : ∀ u ∈ Icc (0 : ℝ) 1, bandSet (b u) ∪ arcSet (a u) ⊆ C := by
    intro u hu x hx
    rcases hx with hx | hx
    · rw [bandSet_eq_iUnion] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [(hp u hu).1.band_eq_image_Icc i] at hi
      obtain ⟨q, hq, rfl⟩ := hi
      exact Or.inl (mem_iUnion.2 ⟨i, (u, q), ⟨hu, hq⟩, rfl⟩)
    · rw [arcSet_eq_iUnion_image] at hx
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨j, (u, q), ⟨hu, hq⟩, rfl⟩)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨C, ?_, ?_, hsub 0 h0, hsub 1 h1, fun N' Φ hΦ hξ => ?_⟩
  · refine IsCompact.union ?_ ?_
    · exact isCompact_iUnion fun i => hQc.image (hb i).continuous
    · exact isCompact_iUnion fun j => hQc.image_of_continuousOn
        ((ha j).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
  · rintro x (hx | hx)
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact (hp q.1 hq.1).subset_region (Or.inl ⟨i, q.2.1, q.2.2, abs_le.2 hq.2.2, rfl⟩)
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact (hp q.1 hq.1).subset_region
        (Or.inr ⟨j, q.2.1, q.2.2, hq.2.1.1, hq.2.1.2, abs_le.2 hq.2.2, rfl⟩)
  · refine ⟨n, m, fun u i p => Φ (b u i p), fun u j p => Φ (a u j p),
      fun i => hΦ.contMDiff.comp (hb i), fun j => hΦ.contMDiff.comp_contMDiffOn (ha j),
      fun u hu => (hp u hu).regionPush (hΦ.mono (hsub u hu)) hξ,
      image_bandSet_union_arcSet Φ (b 0) (a 0), image_bandSet_union_arcSet Φ (b 1) (a 1)⟩

/-! ### The skein relations -/

variable {o : Manifold.Orientation I W}

/-- The links and the ball of a skein triple of `N` lie in a compact part `C` of `N`, and every
orientation preserving push of `C` into `N'` carries the triple to a skein triple of `N'`. -/
theorem Directed.IsRelSkeinTriple.exists_regionPush {Lp L0 Li : Set W}
    (h : Directed.IsRelSkeinTriple o N ξ Lp L0 Li) :
    ∃ C : Set W, IsCompact C ∧ C ⊆ N ∧ Lp ⊆ C ∧ L0 ⊆ C ∧ Li ⊆ C ∧ ∀ (N' : Set W) (Φ : W → W),
      IsRegionPush I N N' ξ C Φ → o.Preserves o Φ →
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary I N') →
      Directed.IsRelSkeinTriple o N' ξ (Φ '' Lp) (Φ '' L0) (Φ '' Li) := by
  obtain ⟨h0, hi, φ, hφ, hφN, ⟨n, m, b, a, hp, rfl, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
  have hball : IsCompact (φ '' standardBall) :=
    (isCompact_centredCube (r := 3) (by norm_num)).image hφ.1.continuous
  refine ⟨bandSet b ∪ arcSet a ∪ L0 ∪ Li ∪ φ '' standardBall,
    ((hp.isCompact.union h0.isCompact_of_isRelLink).union hi.isCompact_of_isRelLink).union hball,
    ?_, ?_, ?_, ?_, fun N' Φ hΦ ho hξ => ?_⟩
  · exact union_subset (union_subset (union_subset hp.subset_region h0.subset_of_isRelLink)
      hi.subset_of_isRelLink) (hφN.trans interior_subset)
  · exact fun x hx => Or.inl (Or.inl (Or.inl hx))
  · exact fun x hx => Or.inl (Or.inl (Or.inr hx))
  · exact fun x hx => Or.inl (Or.inr hx)
  · have hinj : Injective Φ := hΦ.injective
    have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
        IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ →
        IsCrossStrip (fun i p => Φ (b i p)) (Φ ∘ φ) σ ∨
          IsArcCrossStrip (fun j p => Φ (a j p)) (Φ ∘ φ) σ := by
      rintro σ (⟨i, t₀, c, e, hc, he, hs⟩ | ⟨j, t₀, c, e, hc, he, hs⟩)
      · exact Or.inl ⟨i, t₀, c, e, hc, he, fun t ht s hs' => congrArg Φ (hs t ht s hs')⟩
      · exact Or.inr ⟨j, t₀, c, e, hc, he, fun t ht s hs' =>
          ⟨(hs t ht s hs').1, (hs t ht s hs').2.1, congrArg Φ (hs t ht s hs').2.2⟩⟩
    refine ⟨h0.regionPush (hΦ.mono fun x hx => Or.inl (Or.inl (Or.inr hx))) hξ,
      hi.regionPush (hΦ.mono fun x hx => Or.inl (Or.inr hx)) hξ, Φ ∘ φ,
      hφ.comp hΦ.contMDiff hinj ho, ?_, ⟨n, m, _, _,
        hp.regionPush (hΦ.mono fun x hx => Or.inl (Or.inl (Or.inl hx))) hξ,
        image_bandSet_union_arcSet Φ b a, hstrip _ hover, hstrip _ hunder⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [image_comp]
      rintro _ ⟨x, hx, rfl⟩
      exact hΦ.mem_interior (Or.inr hx) (hφN hx)
    · rw [image_comp, ← image_inter hinj, e1, image_comp]
    · rw [image_comp, ← image_inter hinj, e2, image_comp]
    · rw [image_comp, ← image_inter hinj, e3, image_comp]
    · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e4]
    · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e5]

/-- The link and the ball of a union with a trivial framed knot in `N` lie in a compact part `C`
of `N`, and every orientation preserving push of `C` into `N'` carries the union to a union with
a trivial framed knot in `N'`. -/
theorem Directed.IsRelTrivialUnion.exists_regionPush {L L' : Set W}
    (h : Directed.IsRelTrivialUnion o N ξ L L') :
    ∃ C : Set W, IsCompact C ∧ C ⊆ N ∧ L ⊆ C ∧ L' ⊆ C ∧ ∀ (N' : Set W) (Φ : W → W),
      IsRegionPush I N N' ξ C Φ → o.Preserves o Φ →
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary I N') →
      Directed.IsRelTrivialUnion o N' ξ (Φ '' L) (Φ '' L') := by
  obtain ⟨hL, hL', φ, hφ, hφN, hdisj, rfl⟩ := h
  have hball : IsCompact (φ '' standardBall) :=
    (isCompact_centredCube (r := 3) (by norm_num)).image hφ.1.continuous
  refine ⟨L ∪ φ '' standardAnnulus ∪ φ '' standardBall,
    hL'.isCompact_of_isRelLink.union hball, ?_, ?_, ?_, fun N' Φ hΦ ho hξ => ?_⟩
  · exact union_subset hL'.subset_of_isRelLink (hφN.trans interior_subset)
  · exact fun x hx => Or.inl (Or.inl hx)
  · exact fun x hx => Or.inl hx
  · have hinj : Injective Φ := hΦ.injective
    refine ⟨hL.regionPush (hΦ.mono fun x hx => Or.inl (Or.inl hx)) hξ,
      hL'.regionPush (hΦ.mono fun x hx => Or.inl hx) hξ, Φ ∘ φ, hφ.comp hΦ.contMDiff hinj ho,
      ?_, ?_, ?_⟩
    · rw [image_comp]
      rintro _ ⟨x, hx, rfl⟩
      exact hΦ.mem_interior (Or.inr hx) (hφN hx)
    · rw [image_comp]
      exact (disjoint_image_iff hinj).2 hdisj
    · rw [image_union, image_comp]

end Skein
