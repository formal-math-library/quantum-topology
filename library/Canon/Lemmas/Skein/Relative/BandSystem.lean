/-
Relative framed links of a whole manifold and systems of bands with ends.
-/
import Canon.Skein.Relative
import Canon.Skein.BoundaryTangle

/-!
# Relative framed links of a manifold as systems of bands

When the region is the whole manifold `W`, its boundary is the boundary of `W`, and the bands of
a relative framed link are a system of bands in the sense of `Skein.IsBandSystem`: closed bands
in the interior and rectangles which meet the boundary of `W` exactly in their two ends.  So the
results on systems of bands apply to relative framed links of `W`.

## Main results

* `Skein.regionBoundary_univ_eq_boundary`: the boundary of the region `univ`.
* `Skein.arcBandSet_eq_arcSet`, `Skein.bandSystemSet_eq_bandSet_union_arcSet`: the two names
  of the set swept out by a family of rectangles, and by a system of bands.
* `Skein.IsRelLinkParam.isBandSystem`, `Skein.IsBandSystem.isRelLinkParam_univ`: the bands of a
  relative framed link of `W` are a system of bands, and a system of bands whose rectangles end
  on the framed points, each of them an end, parametrises a relative framed link of `W`.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The boundary of the whole manifold, regarded as a region of itself, is the boundary of the
manifold. -/
theorem regionBoundary_univ_eq_boundary : regionBoundary I (univ : Set W) = I.boundary W := by
  rw [regionBoundary, frontier_univ, empty_union, univ_inter]

omit [TopologicalSpace W] in
/-- The union of the images of the rectangle under a family of maps is the set swept out by the
family. -/
theorem arcBandSet_eq_arcSet {m : ℕ} (a : Fin m → ℝ × ℝ → W) : arcBandSet a = arcSet a := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact mem_iUnion.2 ⟨j, (s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩

omit [TopologicalSpace W] in
/-- The set swept out by a system of bands is the set swept out by its closed bands and its
rectangles. -/
theorem bandSystemSet_eq_bandSet_union_arcSet {n m : ℕ} (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) : bandSystemSet b a = bandSet b ∪ arcSet a := by
  rw [← arcBandSet_eq_arcSet]
  rfl

variable [T2Space W] [IsManifold I ∞ W] {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- The bands of a relative framed link of the whole manifold are a system of bands: closed bands
in the interior and rectangles meeting the boundary exactly in their two ends. -/
theorem IsRelLinkParam.isBandSystem (h : IsRelLinkParam I univ ξ b a) : IsBandSystem I b a := by
  obtain ⟨hb, -, hsm, hder, hemb, hba, haN, -, -⟩ := h
  refine ⟨hb, hsm, hder, hemb, fun j p hp => ?_, disjoint_left.2 ?_⟩
  · rw [← regionBoundary_univ_eq_boundary]
    exact (haN j p hp).2
  · rintro _ ⟨i, s, t, ht, rfl⟩ hx
    obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 hx
    exact hba i j s t ht p hp he.symm

/-- A system of bands whose rectangles end on the framed points `ξ`, each framed point being an
end, is a parametrisation of a relative framed link of the whole manifold. -/
theorem IsBandSystem.isRelLinkParam_univ (h : IsBandSystem I b a)
    (hends : ∀ j, ∃ i i', ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (-t) ∧ a j (1, t) = ξ i' t)
    (hall : ∀ i, ∃ j, a j (0, 0) = ξ i 0 ∨ a j (1, 0) = ξ i 0) :
    IsRelLinkParam I univ ξ b a := by
  obtain ⟨hb, hsm, hder, hemb, hbd, hdisj⟩ := h
  refine ⟨hb, fun i s t _ => ?_, hsm, hder, hemb, fun i j s t ht p hp he => ?_,
    fun j p hp => ⟨mem_univ _, ?_⟩, hends, hall⟩
  · rw [interior_univ]
    exact mem_univ _
  · exact disjoint_left.1 hdisj ⟨i, s, t, ht, rfl⟩ (mem_iUnion.2 ⟨j, p, hp, he.symm⟩)
  · rw [regionBoundary_univ_eq_boundary]
    exact hbd j p hp

end Skein
