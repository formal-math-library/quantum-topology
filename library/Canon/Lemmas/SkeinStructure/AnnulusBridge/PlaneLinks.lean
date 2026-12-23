/-
Links of a three-manifold placed over a plane region.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Crossing
import Canon.Lemmas.Homfly.FramedSkein.Union

/-!
# Links placed over a plane region

A smooth injective orientation-preserving map `j` of an oriented manifold into the thickening of
a plane region sends isotopy classes of framed oriented links to elements of the framed Homfly
skein of the region, and skein triples to crossing relations.

## Main definitions and results

* `SkeinStructure.BandBridge.linkValue`: the element of a class of links.
* `SkeinStructure.BandBridge.linkValue_triple`: the crossing relation.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Skein
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] {F : Set ℂ} {v : Rˣ} {z : R}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3}

/-- A placement of an oriented manifold over a plane region: a smooth injective
orientation-preserving map into the thickened interior. -/
structure IsPlacement (F : Set ℂ) (o : Manifold.Orientation I M) (j : M → R3) : Prop where
  /-- The placement is smooth. -/
  smooth : ContMDiff I 𝓘(ℝ, R3) ∞ j
  /-- The placement is injective. -/
  injective : Injective j
  /-- The placement preserves the orientation. -/
  preserves : o.Preserves (Manifold.Orientation.euclidean 3) j
  /-- The placement lies over the region. -/
  range_subset : range j ⊆ thickening F

namespace IsPlacement

variable (hj : IsPlacement F o j) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
include hj

/-- Placed bands are bands over the region. -/
theorem isBandsIn (hb : IsBandFamily I b) : IsBandsIn F fun i p => j (b i p) := by
  refine ⟨hb.comp_of_preserves hj.smooth hj.injective hj.preserves, ?_⟩
  rintro x ⟨i, s, t, -, rfl⟩
  exact hj.range_subset (mem_range_self _)

/-- A placed oriented cube is a cube over the region. -/
theorem isChartIn {φ : R3 → M} (hφ : IsOrientedBall o φ) : IsChartIn (thickening F) (j ∘ φ) :=
  ⟨hφ.comp hj.smooth hj.injective hj.preserves,
    (image_subset_range _ _).trans ((range_comp_subset_range _ _).trans hj.range_subset)⟩

/-- Isotopic links give isotopic placed bands. -/
theorem bandClass_eq_of_isotopic {L L' : OrientedFramedLink I M} (h : L.Isotopic L') :
    bandClass F (fun i p => j (L.2.1 i p)) (hj.isBandsIn L.2.2) =
      bandClass F (fun i p => j (L'.2.1 i p)) (hj.isBandsIn L'.2.2) := by
  induction h with
  | rel L L' h =>
    obtain ⟨B, σ, e, hB, hfam, he, h0, h1⟩ := h
    refine bandClass_eq_of_bandIsotopy _ _ (B := fun u i p => j (B u i p)) σ e
      (fun i => contMDiff_iff_contDiff.1 (hj.smooth.comp (hB i)))
      (fun u hu => hj.isBandsIn (hfam u hu)) he ?_ fun i s t => congrArg j (h1 i s t)
    rw [h0]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end IsPlacement

/-- The element of the skein of the region of a class of framed oriented links. -/
def linkValue (hj : IsPlacement F o j) (v : Rˣ) (z : R) :
    OrientedLinkClass I M → ClosedSkein F 1 v z :=
  Quotient.lift (fun L => bandValue F v z _ (hj.isBandsIn L.2.2))
    fun _ _ h => bandValue_congr (hj.bandClass_eq_of_isotopic h)

/-- The element of the class of a family of bands. -/
theorem linkValue_mk (hj : IsPlacement F o j) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (hb : IsBandFamily I b) :
    linkValue hj v z (OrientedLinkClass.mk b hb) =
      bandValue F v z (fun i p => j (b i p)) (hj.isBandsIn hb) :=
  rfl

/-- **The crossing relation** of placed skein triples. -/
theorem linkValue_triple (hj : IsPlacement F o j) {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M}
    {bz : Fin m → ℝ × ℝ → M} (hp : IsBandFamily I bp) (hm : IsBandFamily I bm)
    (hz : IsBandFamily I bz) (h : IsFramedSkeinTriple o bp bm bz) :
    linkValue hj v z (OrientedLinkClass.mk bp hp) - linkValue hj v z (OrientedLinkClass.mk bm hm) =
      z • linkValue hj v z (OrientedLinkClass.mk bz hz) := by
  obtain ⟨φ, hφ, -, -, -, ⟨i, t₁, c₁, e₁, hc₁, he₁, hi⟩, ⟨i', t₂, c₂, e₂, hc₂, he₂, hi'⟩,
    hinter, hout, hzin, hzout, -, hruns⟩ := h
  have himg : ∀ {k : ℕ} (b : Fin k → ℝ × ℝ → M),
      bandSet (fun i p => j (b i p)) = j '' bandSet b := fun b => bandSet_comp j b
  have hball : (j ∘ φ) '' standardBall = j '' (φ '' standardBall) := image_comp j φ _
  rw [linkValue_mk, linkValue_mk, linkValue_mk]
  refine bandValue_triple (hj.isChartIn hφ) _ _ _ hc₁ he₁ hc₂ he₂
    (fun t ht s hs => congrArg j (hi t ht s hs).1) (fun t ht s hs => congrArg j (hi t ht s hs).2)
    (fun t ht s hs => congrArg j (hi' t ht s hs).1) (fun t ht s hs => congrArg j (hi' t ht s hs).2)
    ?_ (fun k s t ht hn => congrArg j (hout k s t ht fun hmem => hn
        (hball ▸ mem_image_of_mem j hmem)))
    ?_ ?_ fun k s hs => ?_
  · rw [himg, hball, ← image_inter hj.injective, hinter, image_image]
    rfl
  · rw [himg, hball, ← image_inter hj.injective, hzin, image_image]
    rfl
  · rw [himg, himg, hball, ← image_sdiff hj.injective, ← image_sdiff hj.injective, hzout]
  · obtain ⟨k', ε, ρ, hε, hρ, he⟩ :=
      hruns k s fun hmem => hs (hball ▸ mem_image_of_mem j hmem)
    exact ⟨k', ε, ρ, hε, hρ, fun u hu => congrArg j (he u hu)⟩

end SkeinStructure.BandBridge
