/-
The part of a boundary tangle of a thickened surface that lies over a summand of the surface.
-/
import Canon.Lemmas.Skein.DisjointSum
import Canon.Lemmas.Skein.MullerEmbedding

/-!
# The part of a tangle over a summand of the surface

Let `j : S₁ → S` be the inclusion of a *summand* of the surface `S`: a smooth orientation
preserving map with a smooth left inverse `r : S → S₁` and with a range that is both open and
closed, which sends boundary points to boundary points.  The two inclusions of the surfaces
`S₁` and `S₂` into their disjoint union are of this kind.

A band is connected, so a band of a boundary tangle of `S × ℝ` lies either over the range of `j`
or over its complement, and the same holds for all the bands of an isotopy and for a coordinate
ball.  Hence the points of a stated boundary tangle `T` of `S` that lie over the range of `j`
form a stated boundary tangle of `S₁`, its *part* over `S₁`; isotopic tangles have isotopic
parts; and the parts of the three tangles of a skein triple either form a skein triple, when the
coordinate ball lies over the range of `j`, or coincide, when it does not.  The same holds for a
tangle and its union with a trivial loop.

## Main definitions and statements

* `Skein.IsSummand o₁ o j r`: the hypotheses on `j` and `r`.
* `Skein.connectedComponentIn_image_of_isClopen_range`: the connected components of a set seen in
  a summand.
* `Skein.IsSummand.isMarkedEmbedding`: the inclusion of a summand is an embedding of marked
  surfaces, for every end locus `X` of `S` and its preimage.
* `Skein.IsSummand.isBandSystem_corestrict`: the bands of a system that lie over the summand
  form a system of bands of the summand.
* `Skein.IsSummand.isTangleParam_corestrict`: the bands of a boundary tangle that lie over the
  summand form a boundary tangle of the summand.
* `Skein.StatedTangle.part`: the part of a stated boundary tangle over the summand;
  `Skein.StatedTangle.IsotopicB.part`: isotopic tangles have isotopic parts.
* `Skein.IsSummand.exists_isOrientedBall`: a coordinate ball which meets the thickened summand
  is a coordinate ball of it.
* `Skein.IsSummand.isSkeinTriple_part`, `Skein.IsSummand.isTrivialLoopUnion_part`,
  `Skein.IsSummand.part_eq_of_diff_eq`: the parts of the tangles of a skein relation.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

/-! ### Connected components in a summand -/

/-- For a map `f` which induces the topology of its source and whose range is both open and
closed, the connected component of `f x` in a set `X` is the image of the connected component of
`x` in the preimage of `X`. -/
theorem connectedComponentIn_image_of_isClopen_range {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Topology.IsInducing f) (hcl : IsClopen (range f))
    (X : Set β) (x : α) :
    connectedComponentIn X (f x) = f '' connectedComponentIn (f ⁻¹' X) x := by
  by_cases hx : f x ∈ X
  · refine Subset.antisymm ?_ ?_
    · have hC : IsPreconnected (connectedComponentIn X (f x)) :=
        isPreconnected_connectedComponentIn
      have hxC : f x ∈ connectedComponentIn X (f x) := mem_connectedComponentIn hx
      have hsub : connectedComponentIn X (f x) ⊆ range f :=
        hC.subset_isClopen hcl ⟨f x, hxC, mem_range_self x⟩
      have hCeq : f '' (f ⁻¹' connectedComponentIn X (f x)) = connectedComponentIn X (f x) :=
        image_preimage_eq_of_subset hsub
      have hpre : IsPreconnected (f ⁻¹' connectedComponentIn X (f x)) := by
        rw [← hf.isPreconnected_image, hCeq]
        exact hC
      have hle : f ⁻¹' connectedComponentIn X (f x) ⊆ connectedComponentIn (f ⁻¹' X) x :=
        hpre.subset_connectedComponentIn hxC (preimage_mono (connectedComponentIn_subset X (f x)))
      rw [← hCeq]
      exact image_mono hle
    · have hD : IsPreconnected (connectedComponentIn (f ⁻¹' X) x) :=
        isPreconnected_connectedComponentIn
      exact (hD.image f hf.continuous.continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx, rfl⟩
        (image_subset_iff.2 (connectedComponentIn_subset _ _))
  · rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty (show x ∉ f ⁻¹' X from hx),
      image_empty]

/-- Among finitely many maps that are continuous on a connected set `D`, those which send a point
of `D` into a given set `C` that is both open and closed send all of `D` into it, and they can be
enumerated. -/
theorem exists_enumeration_of_isClopen_on {Y N : Type*} [TopologicalSpace Y] [TopologicalSpace N]
    {n : ℕ} {g : Fin n → Y → N} {D : Set Y} (hD : IsPreconnected D)
    (hg : ∀ i, ContinuousOn (g i) D) {C : Set N} (hC : IsClopen C) :
    ∃ (k : ℕ) (e : Fin k → Fin n), Injective e ∧ (∀ l, ∀ y ∈ D, g (e l) y ∈ C) ∧
      ∀ i, ∀ y ∈ D, g i y ∈ C → ∃ l, e l = i := by
  have : PreconnectedSpace D := Subtype.preconnectedSpace hD
  obtain ⟨k, e, he, hmem, hsurj⟩ := exists_enumeration_of_isClopen
    (g := fun i (y : D) => g i y) (fun i => (hg i).domRestrict) hC
  exact ⟨k, e, he, fun l y hy => hmem l ⟨y, hy⟩, fun i y hy h => hsurj i ⟨y, hy⟩ h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-! ### Summands of a surface -/

/-- The map `j : S₁ → S` is the inclusion of a *summand* of the oriented surface `S`, with the
retraction `r : S → S₁`: both maps are smooth, `r` is a left inverse of `j`, the range of `j` is
both open and closed, `j` preserves the orientations and sends boundary points to boundary
points. -/
structure IsSummand (o₁ : Manifold.Orientation I S₁) (o : Manifold.Orientation I S) (j : S₁ → S)
    (r : S → S₁) : Prop where
  contMDiff : ContMDiff I I ∞ j
  contMDiff_retraction : ContMDiff I I ∞ r
  leftInverse : ∀ x, r (j x) = x
  isClopen_range : IsClopen (range j)
  preserves : o₁.Preserves o j
  boundary : ∀ x ∈ I.boundary S₁, j x ∈ I.boundary S

namespace IsSummand

variable {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} {j : S₁ → S}
  {r : S → S₁}

/-- The inclusion of a summand is injective. -/
theorem injective (h : IsSummand o₁ o j r) : Injective j :=
  LeftInverse.injective h.leftInverse

/-- The inclusion of a summand induces the topology of the summand. -/
theorem isInducing (h : IsSummand o₁ o j r) : Topology.IsInducing j :=
  (LeftInverse.isEmbedding h.leftInverse h.contMDiff_retraction.continuous
    h.contMDiff.continuous).isInducing

/-- The inclusion of a summand is an embedding of marked surfaces, for every end locus `X` of
the surface and its preimage in the summand. -/
theorem isMarkedEmbedding (h : IsSummand o₁ o j r) (X : Set S) :
    IsMarkedEmbedding o₁ o (j ⁻¹' X) X j where
  contMDiff := h.contMDiff
  injective := h.injective
  preserves := h.preserves
  boundary := h.boundary
  mapsTo _ hx := hx
  component x _ y _ hxy := by
    rw [connectedComponentIn_image_of_isClopen_range h.isInducing h.isClopen_range,
      connectedComponentIn_image_of_isClopen_range h.isInducing h.isClopen_range] at hxy
    exact h.injective.image_injective hxy

/-- The retraction of the thickened surface onto the thickened summand is smooth. -/
theorem contMDiff_retraction_prodMap (h : IsSummand o₁ o j r) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map r (id : ℝ → ℝ)) :=
  h.contMDiff_retraction.prodMap contMDiff_id

/-- The thickened retraction is a left inverse of the thickened inclusion. -/
theorem retraction_prodMap (h : IsSummand o₁ o j r) (p : S₁ × ℝ) :
    Prod.map r (id : ℝ → ℝ) (Prod.map j (id : ℝ → ℝ) p) = p :=
  Prod.ext (h.leftInverse p.1) rfl

/-- On the thickened summand the thickened inclusion is a left inverse of the thickened
retraction. -/
theorem prodMap_retraction (h : IsSummand o₁ o j r) {q : S × ℝ}
    (hq : q ∈ range (Prod.map j (id : ℝ → ℝ))) :
    Prod.map j (id : ℝ → ℝ) (Prod.map r (id : ℝ → ℝ) q) = q := by
  obtain ⟨p, rfl⟩ := hq
  rw [h.retraction_prodMap]

/-- The thickened summand is both open and closed in the thickened surface. -/
theorem isClopen_range_prodMap (h : IsSummand o₁ o j r) :
    IsClopen (range (Prod.map j (id : ℝ → ℝ))) := by
  rw [range_prodMap, range_id]
  exact h.isClopen_range.prod isClopen_univ

/-- The thickened inclusion is injective. -/
theorem injective_prodMap (h : IsSummand o₁ o j r) : Injective (Prod.map j (id : ℝ → ℝ)) :=
  h.injective.prodMap injective_id

/-- A point of the thickened summand is a boundary point exactly when its image in the thickened
surface is a boundary point. -/
theorem prodMap_mem_boundary_iff (h : IsSummand o₁ o j r) {p : S₁ × ℝ} :
    Prod.map j (id : ℝ → ℝ) p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) :=
  (h.isMarkedEmbedding univ).prodMap_mem_boundary_iff

/-! ### The bands over a summand -/

variable {X : Set S} {n m k k' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {e : Fin k → Fin n} {e' : Fin k' → Fin m}

/-- The rectangles of a family which lie over a summand, pulled back to the thickened summand,
sweep out the preimage of the set swept out by the whole family. -/
theorem arcBandSet_corestrict (h : IsSummand o₁ o j r)
    (hmem' : ∀ i, ∀ p ∈ bandRect, a (e' i) p ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hsurj' : ∀ i, ∀ p ∈ bandRect, a i p ∈ range (Prod.map j (id : ℝ → ℝ)) → ∃ l, e' l = i) :
    arcBandSet (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) =
      Prod.map j (id : ℝ → ℝ) ⁻¹' arcBandSet a := by
  ext x
  simp only [arcBandSet, mem_iUnion, mem_image, mem_preimage, comp_apply]
  constructor
  · rintro ⟨i, p, hp, rfl⟩
    exact ⟨e' i, p, hp, (h.prodMap_retraction (hmem' i p hp)).symm⟩
  · rintro ⟨i, p, hp, hx⟩
    obtain ⟨l, rfl⟩ := hsurj' i p hp ⟨x, hx.symm⟩
    exact ⟨l, p, hp, by rw [hx, h.retraction_prodMap]⟩

/-- The bands of a system which lie over a summand, pulled back to the thickened summand, sweep
out the preimage of the set swept out by the whole system. -/
theorem bandSystemSet_corestrict (h : IsSummand o₁ o j r)
    (hmem : ∀ i p, c (e i) p ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hmem' : ∀ i, ∀ p ∈ bandRect, a (e' i) p ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hsurj : ∀ i p, c i p ∈ range (Prod.map j (id : ℝ → ℝ)) → ∃ l, e l = i)
    (hsurj' : ∀ i, ∀ p ∈ bandRect, a i p ∈ range (Prod.map j (id : ℝ → ℝ)) → ∃ l, e' l = i) :
    bandSystemSet (fun i => Prod.map r (id : ℝ → ℝ) ∘ c (e i))
        (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) =
      Prod.map j (id : ℝ → ℝ) ⁻¹' bandSystemSet c a := by
  rw [bandSystemSet, bandSystemSet, preimage_union, h.arcBandSet_corestrict hmem' hsurj',
    bandSet_corestrict h.retraction_prodMap (fun i p => h.prodMap_retraction (hmem i p)) hsurj]

/-- The labelled ends of the rectangles of a family which lie over a summand, pulled back to the
thickened summand, are the preimages of the labelled ends of the whole family. -/
theorem bandEnds_corestrict (h : IsSummand o₁ o j r) {L : Type*} (σ : Fin m → Bool → L) (l : L)
    (hmem' : ∀ i, ∀ p ∈ bandRect, a (e' i) p ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hsurj' : ∀ i, ∀ p ∈ bandRect, a i p ∈ range (Prod.map j (id : ℝ → ℝ)) → ∃ l, e' l = i) :
    bandEnds (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) (fun i => σ (e' i)) l =
      Prod.map j (id : ℝ → ℝ) ⁻¹' bandEnds a σ l := by
  have h0 : ∀ s ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), s) ∈ bandRect := fun s hs =>
    ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), s) ∈ bandRect := fun s hs =>
    ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  ext x
  simp only [bandEnds, mem_ofPred_eq, mem_preimage, comp_apply]
  constructor
  · rintro ⟨i, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩
    · exact ⟨e' i, s, hs, Or.inl ⟨hσ, (h.prodMap_retraction (hmem' i _ (h0 s hs))).symm⟩⟩
    · exact ⟨e' i, s, hs, Or.inr ⟨hσ, (h.prodMap_retraction (hmem' i _ (h1 s hs))).symm⟩⟩
  · rintro ⟨i, s, hs, ⟨hσ, hx⟩ | ⟨hσ, hx⟩⟩
    · obtain ⟨l', rfl⟩ := hsurj' i _ (h0 s hs) ⟨x, hx.symm⟩
      exact ⟨l', s, hs, Or.inl ⟨hσ, by rw [hx, h.retraction_prodMap]⟩⟩
    · obtain ⟨l', rfl⟩ := hsurj' i _ (h1 s hs) ⟨x, hx.symm⟩
      exact ⟨l', s, hs, Or.inr ⟨hσ, by rw [hx, h.retraction_prodMap]⟩⟩

/-- The interior points of the thickened summand are the points sent to interior points of the
thickened surface. -/
theorem isInteriorPoint_of_prodMap (h : IsSummand o₁ o j r) (p : S₁ × ℝ)
    (hp : (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (Prod.map j (id : ℝ → ℝ) p)) :
    (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint p := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hp ⊢
  exact fun hb => hp (h.prodMap_mem_boundary_iff.2 hb)

/-- **The bands over a summand form a system of bands.**  If the maps `c (e i)` and `a (e' i)`
are bands of a system of bands of `S × ℝ` that lie over a summand of `S`, enumerated without
repetition, then their compositions with the retraction form a system of bands of the thickened
summand. -/
theorem isBandSystem_corestrict (h : IsSummand o₁ o j r)
    (hc : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (he : Injective e) (he' : Injective e')
    (hmem : ∀ i p, c (e i) p ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hmem' : ∀ i, ∀ p ∈ bandRect, a (e' i) p ∈ range (Prod.map j (id : ℝ → ℝ))) :
    IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (fun i => Prod.map r (id : ℝ → ℝ) ∘ c (e i))
      (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hJ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    h.contMDiff.prodMap contMDiff_id
  have hjr : ∀ i p, Prod.map j (id : ℝ → ℝ) (Prod.map r (id : ℝ → ℝ) (c (e i) p)) = c (e i) p :=
    fun i p => h.prodMap_retraction (hmem i p)
  have hjr' : ∀ i, ∀ p ∈ bandRect,
      Prod.map j (id : ℝ → ℝ) (Prod.map r (id : ℝ → ℝ) (a (e' i) p)) = a (e' i) p :=
    fun i p hp => h.prodMap_retraction (hmem' i p hp)
  refine ⟨h1.corestrict hJ h.contMDiff_retraction_prodMap h.isInteriorPoint_of_prodMap he hjr,
    fun i => h.contMDiff_retraction_prodMap.comp_contMDiffOn (h2 (e' i)), fun i p hp => ?_,
    fun i i' p hp p' hp' heq => ?_, fun i p hp => ?_, ?_⟩
  · have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) bandRect p :=
      ((h.contMDiff_retraction_prodMap.comp_contMDiffOn (h2 (e' i))).mdifferentiableOn
        (by simp)) p hp
    have hdJ : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ))
        ((Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) p) := hJ.mdifferentiableAt (by simp)
    have h3' := h3 (e' i) p hp
    rw [← mfderivWithin_congr (f₁ := Prod.map j (id : ℝ → ℝ) ∘ (Prod.map r (id : ℝ → ℝ) ∘
        a (e' i))) (fun q hq => hjr' i q hq) (hjr' i p hp),
      mfderiv_comp_mfderivWithin p hdJ hd (TangleStack.uniqueMDiffOn_bandRect p hp)] at h3'
    exact Function.Injective.of_comp h3'
  · have h' : a (e' i) p = a (e' i') p' := by
      rw [← hjr' i p hp, ← hjr' i' p' hp']
      exact congrArg (Prod.map j (id : ℝ → ℝ)) heq
    obtain ⟨h7, h8⟩ := h4 (e' i) (e' i') p hp p' hp' h'
    exact ⟨he' h7, h8⟩
  · rw [← h5 (e' i) p hp, ← hjr' i p hp]
    exact h.prodMap_mem_boundary_iff.symm
  · refine disjoint_left.2 ?_
    rintro x ⟨i, s, t, ht, rfl⟩ hx
    obtain ⟨i', p, hp, hx⟩ := mem_iUnion.1 hx
    have h' : a (e' i') p = c (e i) (s, t) := by
      rw [← hjr i (s, t), ← hjr' i' p hp]
      exact congrArg (Prod.map j (id : ℝ → ℝ)) hx
    exact disjoint_left.1 h6 ⟨e i, s, t, ht, rfl⟩ (mem_iUnion.2 ⟨e' i', p, hp, h'⟩)

/-- **The bands over a summand form a boundary tangle.**  If the maps `c (e i)` and `a (e' i)`
are bands of a boundary tangle of `S × ℝ` with end locus `X` that lie over a summand of `S`,
enumerated without repetition, then their compositions with the retraction form a boundary
tangle of the thickened summand, with end locus the preimage of `X`. -/
theorem isTangleParam_corestrict (h : IsSummand o₁ o j r) (hc : IsTangleParam I X c a)
    (he : Injective e) (he' : Injective e')
    (hmem : ∀ i p, c (e i) p ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hmem' : ∀ i, ∀ p ∈ bandRect, a (e' i) p ∈ range (Prod.map j (id : ℝ → ℝ))) :
    IsTangleParam I (j ⁻¹' X) (fun i => Prod.map r (id : ℝ → ℝ) ∘ c (e i))
      (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) := by
  obtain ⟨hsys, hends, hmono, hheight⟩ := hc
  have hjr : ∀ i p, Prod.map j (id : ℝ → ℝ) (Prod.map r (id : ℝ → ℝ) (c (e i) p)) = c (e i) p :=
    fun i p => h.prodMap_retraction (hmem i p)
  have hjr' : ∀ i, ∀ p ∈ bandRect,
      Prod.map j (id : ℝ → ℝ) (Prod.map r (id : ℝ → ℝ) (a (e' i) p)) = a (e' i) p :=
    fun i p hp => h.prodMap_retraction (hmem' i p hp)
  have hsub : bandSystemSet (fun i => Prod.map r (id : ℝ → ℝ) ∘ c (e i))
      (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) ⊆
      Prod.map j (id : ℝ → ℝ) ⁻¹' bandSystemSet c a := by
    rintro x (⟨i, s, t, ht, rfl⟩ | hx)
    · exact Or.inl ⟨e i, s, t, ht, (hjr i (s, t)).symm⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨e' i, p, hp, (hjr' i p hp).symm⟩)
  refine ⟨h.isBandSystem_corestrict hsys he he' hmem hmem', fun i t ht s hs => ⟨?_, ?_⟩,
    fun i t ht => hmono (e' i) t ht, fun p hp q hq hpb hqb hcomp hpq => ?_⟩
  · have hp : (t, s) ∈ bandRect := by
      refine ⟨?_, hs⟩
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    change j (r (a (e' i) (t, s)).1) ∈ X
    rw [show j (r (a (e' i) (t, s)).1) = (a (e' i) (t, s)).1 from
      congrArg Prod.fst (hjr' i (t, s) hp)]
    exact (hends (e' i) t ht s hs).1
  · exact congrArg r (hends (e' i) t ht s hs).2
  · have hcomp' : connectedComponentIn X (Prod.map j (id : ℝ → ℝ) p).1 =
        connectedComponentIn X (Prod.map j (id : ℝ → ℝ) q).1 := by
      change connectedComponentIn X (j p.1) = connectedComponentIn X (j q.1)
      rw [connectedComponentIn_image_of_isClopen_range h.isInducing h.isClopen_range,
        connectedComponentIn_image_of_isClopen_range h.isInducing h.isClopen_range, hcomp]
    exact h.injective_prodMap (hheight _ (hsub hp) _ (hsub hq) (h.prodMap_mem_boundary_iff.2 hpb)
      (h.prodMap_mem_boundary_iff.2 hqb) hcomp' hpq)

end IsSummand

/-! ### The part of a stated tangle over a summand -/

section Part

variable {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} {j : S₁ → S}
  {r : S → S₁} {X : Set S} {L : Type*}

/-- The rectangle `[0, 1] × [-1, 1]` is connected. -/
theorem isPreconnected_bandRect : IsPreconnected bandRect :=
  isPreconnected_Icc.prod isPreconnected_Icc

/-- The bands of a system can be enumerated according to whether they lie over a given set of
the thickened surface that is both open and closed: each band lies in the set or in its
complement. -/
theorem IsBandSystem.exists_enumerations {J : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {n m : ℕ} {c : Fin n → ℝ × ℝ → M}
    {a : Fin m → ℝ × ℝ → M} (hc : IsBandSystem J c a) {C : Set M} (hC : IsClopen C) :
    ∃ (k k' : ℕ) (e : Fin k → Fin n) (e' : Fin k' → Fin m), Injective e ∧ Injective e' ∧
      (∀ i p, c (e i) p ∈ C) ∧ (∀ i, ∀ p ∈ bandRect, a (e' i) p ∈ C) ∧
      (∀ i p, c i p ∈ C → ∃ l, e l = i) ∧ ∀ i, ∀ p ∈ bandRect, a i p ∈ C → ∃ l, e' l = i := by
  obtain ⟨k, e, he, hmem, hsurj⟩ :=
    exists_enumeration_of_isClopen (fun i => (hc.1.1 i).continuous) hC
  obtain ⟨k', e', he', hmem', hsurj'⟩ := exists_enumeration_of_isClopen_on isPreconnected_bandRect
    (fun i => (hc.2.1 i).continuousOn) hC
  exact ⟨k, k', e, e', he, he', hmem, hmem', hsurj, hsurj'⟩

/-- The part of a stated boundary tangle of the thickened surface `S × ℝ` over a summand `S₁` of
`S`: the points of its bands, and of its ends with each label, that lie over the summand.  Each
band of the tangle lies over the summand or over its complement, so the part is a stated
boundary tangle of `S₁ × ℝ`; its end locus is the part of the end locus in the summand. -/
def StatedTangle.part (h : IsSummand o₁ o j r) (T : StatedTangle I X L) :
    StatedTangle I (j ⁻¹' X) L :=
  ⟨(Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1, fun l => Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.2 l), by
    obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
    obtain ⟨k, k', e, e', hinj, hinj', hmem, hmem', hsurj, hsurj'⟩ :=
      hc.1.exists_enumerations h.isClopen_range_prodMap
    refine ⟨k, k', _, _, fun i => σ (e' i), h.isTangleParam_corestrict hc hinj hinj' hmem hmem',
      ?_, ?_⟩
    · rw [hB, h.bandSystemSet_corestrict hmem hmem' hsurj hsurj']
    · funext l
      rw [he, h.bandEnds_corestrict σ l hmem' hsurj']⟩

/-- The bands of the part of a stated tangle over a summand. -/
theorem StatedTangle.part_fst (h : IsSummand o₁ o j r) (T : StatedTangle I X L) :
    (T.part h).1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1 :=
  rfl

/-- The ends with a given label of the part of a stated tangle over a summand. -/
theorem StatedTangle.part_snd (h : IsSummand o₁ o j r) (T : StatedTangle I X L) (l : L) :
    (T.part h).1.2 l = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.2 l :=
  rfl

/-- **Isotopic tangles have isotopic parts** over a summand of the surface: the bands of an
isotopy which lie over the summand at one time lie over it at all times. -/
theorem StatedTangle.IsotopicB.part (h : IsSummand o₁ o j r) {T T' : StatedTangle I X L}
    (hT : T.IsotopicB T') : (T.part h).IsotopicB (T'.part h) := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩ := hT
  obtain ⟨k, e, he, hmem, hsurj⟩ := exists_enumeration_of_isClopen
    (g := fun (i : Fin n) (q : ℝ × ℝ × ℝ) => c q.1 i q.2) (fun i => (hsm.1 i).continuous)
    h.isClopen_range_prodMap
  obtain ⟨k', e', he', hmem', hsurj'⟩ := exists_enumeration_of_isClopen_on
    (g := fun (i : Fin m) (q : ℝ × ℝ × ℝ) => a q.1 i q.2)
    (isPreconnected_univ.prod isPreconnected_bandRect) (fun i => (hsm.2 i).continuousOn)
    h.isClopen_range_prodMap
  have hm : ∀ u i p, c u (e i) p ∈ range (Prod.map j (id : ℝ → ℝ)) := fun u i p =>
    hmem i (u, p)
  have hm' : ∀ u i, ∀ p ∈ bandRect, a u (e' i) p ∈ range (Prod.map j (id : ℝ → ℝ)) :=
    fun u i p hp => hmem' i (u, p) ⟨mem_univ u, hp⟩
  have hs : ∀ u i p, c u i p ∈ range (Prod.map j (id : ℝ → ℝ)) → ∃ l, e l = i := fun u i p =>
    hsurj i (u, p)
  have hs' : ∀ u i, ∀ p ∈ bandRect, a u i p ∈ range (Prod.map j (id : ℝ → ℝ)) →
      ∃ l, e' l = i := fun u i p hp => hsurj' i (u, p) ⟨mem_univ u, hp⟩
  refine ⟨k, k', fun u i => Prod.map r (id : ℝ → ℝ) ∘ c u (e i),
    fun u i => Prod.map r (id : ℝ → ℝ) ∘ a u (e' i), fun i => σ (e' i),
    ⟨fun i => h.contMDiff_retraction_prodMap.comp (hsm.1 (e i)),
      fun i => h.contMDiff_retraction_prodMap.comp_contMDiffOn (hsm.2 (e' i))⟩,
    fun u hu => h.isTangleParam_corestrict (hpar u hu) he he' (hm u) (hm' u), ?_, ?_⟩
  · refine Prod.ext ?_ (funext fun l => ?_)
    · rw [StatedTangle.part_fst, h0]
      exact (h.bandSystemSet_corestrict (hm 0) (hm' 0) (hs 0) (hs' 0)).symm
    · rw [StatedTangle.part_snd, h0]
      exact (h.bandEnds_corestrict σ l (hm' 0) (hs' 0)).symm
  · refine Prod.ext ?_ (funext fun l => ?_)
    · rw [StatedTangle.part_fst, h1]
      exact (h.bandSystemSet_corestrict (hm 1) (hm' 1) (hs 1) (hs' 1)).symm
    · rw [StatedTangle.part_snd, h1]
      exact (h.bandEnds_corestrict σ l (hm' 1) (hs' 1)).symm

/-- Two stated tangles whose bands coincide outside a set that does not meet the thickened
summand, and whose ends have the same labels, have the same part over the summand. -/
theorem IsSummand.part_eq_of_diff_eq (h : IsSummand o₁ o j r) {T T' : StatedTangle I X L}
    {B : Set (S × ℝ)} (hB : Disjoint B (range (Prod.map j (id : ℝ → ℝ))))
    (hd : T.1.1 \ B = T'.1.1 \ B) (hl : T.1.2 = T'.1.2) : T.part h = T'.part h :=
  Subtype.ext (Prod.ext (preimage_eq_of_diff_eq hd hB)
    (funext fun l => congrArg (fun A => Prod.map j (id : ℝ → ℝ) ⁻¹' A) (congrFun hl l)))

end Part

/-! ### Coordinate balls and the skein relations over a summand -/

section Relations

variable [FiniteDimensional ℝ E] {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S}
  {j : S₁ → S} {r : S → S₁} {X : Set S} {L : Type*}

/-- The thickened retraction preserves orientation at the points of the thickened summand. -/
theorem IsSummand.preservesAt_retraction_prodMap (h : IsSummand o₁ o j r) (p : S₁ × ℝ) :
    (thickenedOrientation o).PreservesAt (thickenedOrientation o₁) (Prod.map r (id : ℝ → ℝ))
      (Prod.map j (id : ℝ → ℝ) p) := by
  refine Manifold.Orientation.PreservesAt.of_comp_right
    ((h.isMarkedEmbedding univ).preserves_prodMap p) ?_
    (h.contMDiff_retraction_prodMap.mdifferentiableAt (by simp))
    ((h.isMarkedEmbedding univ).contMDiff_prodMap.mdifferentiableAt (by simp))
  have hid : Prod.map r (id : ℝ → ℝ) ∘ Prod.map j (id : ℝ → ℝ) = id :=
    funext h.retraction_prodMap
  rw [hid]
  exact Manifold.Orientation.preservesAt_id _ p

/-- An oriented coordinate ball of the thickened surface whose centre lies over a summand is the
image of an oriented coordinate ball of the thickened summand. -/
theorem IsSummand.exists_isOrientedBall (h : IsSummand o₁ o j r)
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (h0 : φ 0 ∈ range (Prod.map j (id : ℝ → ℝ))) :
    ∃ φ₁ : EuclideanSpace ℝ (Fin 3) → S₁ × ℝ, IsOrientedBall (thickenedOrientation o₁) φ₁ ∧
      φ = Prod.map j (id : ℝ → ℝ) ∘ φ₁ := by
  have hall : ∀ x, φ x ∈ range (Prod.map j (id : ℝ → ℝ)) :=
    forall_mem_of_isClopen hφ.1.continuous h.isClopen_range_prodMap (x₀ := 0) h0
  have hJφ : ∀ x, Prod.map j (id : ℝ → ℝ) (Prod.map r (id : ℝ → ℝ) (φ x)) = φ x := fun x =>
    h.prodMap_retraction (hall x)
  refine ⟨Prod.map r (id : ℝ → ℝ) ∘ φ, ⟨h.contMDiff_retraction_prodMap.comp hφ.1, fun x => ?_,
    fun x hx y hy hxy => hφ.2.2 hx hy ?_⟩, funext fun x => (hJφ x).symm⟩
  · obtain ⟨p, hp⟩ := hall x
    have h1 : (thickenedOrientation o).PreservesAt (thickenedOrientation o₁)
        (Prod.map r (id : ℝ → ℝ)) (φ x) := hp ▸ h.preservesAt_retraction_prodMap p
    exact h1.comp (hφ.2.1 x) (h.contMDiff_retraction_prodMap.mdifferentiableAt (by simp))
      (hφ.1.mdifferentiableAt (by simp))
  · rw [← hJφ x, ← hJφ y]
    exact congrArg (Prod.map j (id : ℝ → ℝ)) hxy

/-- **A skein triple around a ball over a summand.**  If three stated boundary tangles of the
thickened surface form a skein triple around an oriented coordinate ball whose centre lies over
a summand, then their parts over the summand form a skein triple. -/
theorem IsSummand.isSkeinTriple_part (h : IsSummand o₁ o j r) {Tp TA TB : StatedTangle I X L}
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (h0 : φ 0 ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hT : (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
        IsTangleParam I X c a ∧ Tp.1.1 = bandSystemSet c a ∧
        (IsCrossStrip c φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
        (IsCrossStrip c φ underRibbon ∨ IsArcCrossStrip a φ underRibbon)) ∧
      Tp.1.1 ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) ∧
      TA.1.1 ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall) ∧
      TB.1.1 ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall) ∧
      Tp.1.1 \ φ '' standardBall = TA.1.1 \ φ '' standardBall ∧
      Tp.1.1 \ φ '' standardBall = TB.1.1 \ φ '' standardBall ∧
      Tp.1.2 = TA.1.2 ∧ Tp.1.2 = TB.1.2) :
    StatedTangle.IsSkeinTriple o₁ (Tp.part h) (TA.part h) (TB.part h) := by
  obtain ⟨φ₁, hφ₁, rfl⟩ := h.exists_isOrientedBall hφ h0
  obtain ⟨⟨n, m, c, a, hc, hTp, hover, hunder⟩, e1, e2, e3, e4, e5, e6, e7⟩ := hT
  obtain ⟨k, k', e, e', hinj, hinj', hmem, hmem', hsurj, hsurj'⟩ :=
    hc.1.exists_enumerations h.isClopen_range_prodMap
  have himage : ∀ B : Set (EuclideanSpace ℝ (Fin 3)),
      Prod.map j (id : ℝ → ℝ) ⁻¹' ((Prod.map j (id : ℝ → ℝ) ∘ φ₁) '' B) = φ₁ '' B := fun B => by
    rw [image_comp, preimage_image_eq _ h.injective_prodMap]
  have hcross : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsCrossStrip c (Prod.map j (id : ℝ → ℝ) ∘ φ₁) σ →
        IsCrossStrip (fun i => Prod.map r (id : ℝ → ℝ) ∘ c (e i)) φ₁ σ := by
    rintro σ ⟨i, t₀, v, ε, hv, hε, hs⟩
    obtain ⟨l, rfl⟩ := hsurj i (t₀ + v * 0, ε * 0) ⟨φ₁ (σ (0, 0)),
      (hs 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩).symm⟩
    refine ⟨l, t₀, v, ε, hv, hε, fun t ht s' hs' => ?_⟩
    change Prod.map r (id : ℝ → ℝ) (c (e l) (t₀ + v * t, ε * s')) = φ₁ (σ (t, s'))
    rw [hs t ht s' hs']
    exact h.retraction_prodMap _
  have harc : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsArcCrossStrip a (Prod.map j (id : ℝ → ℝ) ∘ φ₁) σ →
        IsArcCrossStrip (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) φ₁ σ := by
    rintro σ ⟨i, t₀, v, ε, hv, hε, hs⟩
    have hs0 := hs 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩
    obtain ⟨l, rfl⟩ := hsurj' i (t₀ + v * 0, ε * 0)
      ⟨⟨hs0.1, hs0.2.1⟩, by rw [mul_zero]; exact ⟨by norm_num, by norm_num⟩⟩
      ⟨φ₁ (σ (0, 0)), hs0.2.2.symm⟩
    refine ⟨l, t₀, v, ε, hv, hε, fun t ht s' hs' => ⟨(hs t ht s' hs').1, (hs t ht s' hs').2.1, ?_⟩⟩
    change Prod.map r (id : ℝ → ℝ) (a (e' l) (t₀ + v * t, ε * s')) = φ₁ (σ (t, s'))
    rw [(hs t ht s' hs').2.2]
    exact h.retraction_prodMap _
  refine ⟨φ₁, hφ₁, ⟨k, k', _, _, h.isTangleParam_corestrict hc hinj hinj' hmem hmem', ?_,
    hover.imp (hcross _) (harc _), hunder.imp (hcross _) (harc _)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [StatedTangle.part_fst, hTp, h.bandSystemSet_corestrict hmem hmem' hsurj hsurj']
  · rw [StatedTangle.part_fst, ← himage standardBall, ← preimage_inter, e1, himage]
  · rw [StatedTangle.part_fst, ← himage standardBall, ← preimage_inter, e2, himage]
  · rw [StatedTangle.part_fst, ← himage standardBall, ← preimage_inter, e3, himage]
  · rw [StatedTangle.part_fst, StatedTangle.part_fst, ← himage standardBall, ← preimage_sdiff,
      ← preimage_sdiff, e4]
  · rw [StatedTangle.part_fst, StatedTangle.part_fst, ← himage standardBall, ← preimage_sdiff,
      ← preimage_sdiff, e5]
  · exact funext fun l => congrArg (fun B => Prod.map j (id : ℝ → ℝ) ⁻¹' B) (congrFun e6 l)
  · exact funext fun l => congrArg (fun B => Prod.map j (id : ℝ → ℝ) ⁻¹' B) (congrFun e7 l)

/-- **A trivial loop in a ball over a summand.**  If a stated boundary tangle of the thickened
surface is the union of another one with a trivial loop in an oriented coordinate ball whose
centre lies over a summand, then the same holds for their parts over the summand. -/
theorem IsSummand.isTrivialLoopUnion_part (h : IsSummand o₁ o j r) {T T' : StatedTangle I X L}
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (h0 : φ 0 ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hT : Disjoint (φ '' standardBall) T.1.1 ∧ T'.1.1 = T.1.1 ∪ φ '' standardAnnulus ∧
      T'.1.2 = T.1.2) :
    StatedTangle.IsTrivialLoopUnion o₁ (T.part h) (T'.part h) := by
  obtain ⟨φ₁, hφ₁, rfl⟩ := h.exists_isOrientedBall hφ h0
  obtain ⟨hd, hT', hl⟩ := hT
  have himage : ∀ B : Set (EuclideanSpace ℝ (Fin 3)),
      Prod.map j (id : ℝ → ℝ) ⁻¹' ((Prod.map j (id : ℝ → ℝ) ∘ φ₁) '' B) = φ₁ '' B := fun B => by
    rw [image_comp, preimage_image_eq _ h.injective_prodMap]
  refine ⟨φ₁, hφ₁, ?_, ?_, ?_⟩
  · rw [StatedTangle.part_fst, ← himage standardBall]
    exact hd.preimage _
  · rw [StatedTangle.part_fst, StatedTangle.part_fst, hT', preimage_union, himage]
  · exact funext fun l => congrArg (fun B => Prod.map j (id : ℝ → ℝ) ⁻¹' B) (congrFun hl l)

end Relations

/-! ### Two complementary summands -/

section Complementary

variable [FiniteDimensional ℝ E] {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂]
  [IsManifold I ∞ S₂] {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o : Manifold.Orientation I S} {j₁ : S₁ → S} {r₁ : S → S₁} {j₂ : S₂ → S} {r₂ : S → S₂}
  {X : Set S} {L : Type*}

/-- A point of the thickened surface lies over one of two complementary summands, and not over
both. -/
theorem mem_range_prodMap_or_of_isCompl {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hcompl : IsCompl (range f) (range g)) (q : γ × ℝ) :
    (q ∈ range (Prod.map f (id : ℝ → ℝ)) ∧ q ∉ range (Prod.map g (id : ℝ → ℝ))) ∨
      (q ∈ range (Prod.map g (id : ℝ → ℝ)) ∧ q ∉ range (Prod.map f (id : ℝ → ℝ))) := by
  have hq : q.1 ∈ range f ∪ range g := by
    have htop : range f ∪ range g = univ := hcompl.sup_eq_top
    rw [htop]
    exact mem_univ q.1
  rcases hq with ⟨x, hx⟩ | ⟨x, hx⟩
  · refine Or.inl ⟨⟨(x, q.2), Prod.ext hx rfl⟩, ?_⟩
    rintro ⟨p, rfl⟩
    exact disjoint_left.1 hcompl.disjoint ⟨x, hx⟩ ⟨p.1, rfl⟩
  · refine Or.inr ⟨⟨(x, q.2), Prod.ext hx rfl⟩, ?_⟩
    rintro ⟨p, rfl⟩
    exact disjoint_left.1 hcompl.disjoint ⟨p.1, rfl⟩ ⟨x, hx⟩

omit [FiniteDimensional ℝ E] in
/-- A continuous map of the space `ℝ³` into the thickened surface whose value at the origin does
not lie over a summand takes no value over the summand. -/
theorem IsSummand.disjoint_range_of_notMem (h : IsSummand o₁ o j₁ r₁)
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : Continuous φ)
    (h0 : φ 0 ∉ range (Prod.map j₁ (id : ℝ → ℝ))) :
    Disjoint (range φ) (range (Prod.map j₁ (id : ℝ → ℝ))) := by
  have hall : ∀ x, φ x ∈ (range (Prod.map j₁ (id : ℝ → ℝ)))ᶜ :=
    forall_mem_of_isClopen hφ h.isClopen_range_prodMap.compl (x₀ := 0) h0
  refine disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ hx
  exact hall x hx

/-- **A skein triple of a surface with two complementary summands** is a skein triple over one
of the summands: the parts of the three tangles over this summand form a skein triple, and their
parts over the other summand coincide. -/
theorem StatedTangle.IsSkeinTriple.part_cases (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hcompl : IsCompl (range j₁) (range j₂))
    {Tp TA TB : StatedTangle I X L} (hT : IsSkeinTriple o Tp TA TB) :
    (IsSkeinTriple o₁ (Tp.part h₁) (TA.part h₁) (TB.part h₁) ∧ TA.part h₂ = Tp.part h₂ ∧
        TB.part h₂ = Tp.part h₂) ∨
      (IsSkeinTriple o₂ (Tp.part h₂) (TA.part h₂) (TB.part h₂) ∧ TA.part h₁ = Tp.part h₁ ∧
        TB.part h₁ = Tp.part h₁) := by
  obtain ⟨φ, hφ, hdata⟩ := hT
  have hball : φ '' standardBall ⊆ range φ := image_subset_range _ _
  rcases mem_range_prodMap_or_of_isCompl hcompl (φ 0) with ⟨h0, h0'⟩ | ⟨h0, h0'⟩
  · have hd := (h₂.disjoint_range_of_notMem hφ.1.continuous h0').mono_left hball
    exact Or.inl ⟨h₁.isSkeinTriple_part hφ h0 hdata,
      (h₂.part_eq_of_diff_eq hd hdata.2.2.2.2.1 hdata.2.2.2.2.2.2.1).symm,
      (h₂.part_eq_of_diff_eq hd hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2).symm⟩
  · have hd := (h₁.disjoint_range_of_notMem hφ.1.continuous h0').mono_left hball
    exact Or.inr ⟨h₂.isSkeinTriple_part hφ h0 hdata,
      (h₁.part_eq_of_diff_eq hd hdata.2.2.2.2.1 hdata.2.2.2.2.2.2.1).symm,
      (h₁.part_eq_of_diff_eq hd hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2).symm⟩

/-- **A union with a trivial loop in a surface with two complementary summands** is one over
one of the summands: the parts of the two tangles over this summand differ by a trivial loop,
and their parts over the other summand coincide. -/
theorem StatedTangle.IsTrivialLoopUnion.part_cases (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hcompl : IsCompl (range j₁) (range j₂))
    {T T' : StatedTangle I X L} (hT : IsTrivialLoopUnion o T T') :
    (IsTrivialLoopUnion o₁ (T.part h₁) (T'.part h₁) ∧ T'.part h₂ = T.part h₂) ∨
      (IsTrivialLoopUnion o₂ (T.part h₂) (T'.part h₂) ∧ T'.part h₁ = T.part h₁) := by
  obtain ⟨φ, hφ, hdata⟩ := hT
  have hann : φ '' standardAnnulus ⊆ range φ := image_subset_range _ _
  have hdiff : T'.1.1 \ φ '' standardAnnulus = T.1.1 \ φ '' standardAnnulus := by
    rw [hdata.2.1, union_sdiff_right]
  rcases mem_range_prodMap_or_of_isCompl hcompl (φ 0) with ⟨h0, h0'⟩ | ⟨h0, h0'⟩
  · have hd := (h₂.disjoint_range_of_notMem hφ.1.continuous h0').mono_left hann
    exact Or.inl ⟨h₁.isTrivialLoopUnion_part hφ h0 hdata,
      h₂.part_eq_of_diff_eq hd hdiff hdata.2.2⟩
  · have hd := (h₁.disjoint_range_of_notMem hφ.1.continuous h0').mono_left hann
    exact Or.inr ⟨h₂.isTrivialLoopUnion_part hφ h0 hdata,
      h₁.part_eq_of_diff_eq hd hdiff hdata.2.2⟩

end Complementary

end Skein
