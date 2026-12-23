/-
Relative framed links of a region, seen in a manifold which is an open part of the region.
-/
import Canon.Lemmas.Manifold.RegionPart
import Canon.Lemmas.Skein.BandRoom
import Canon.Lemmas.Skein.Relative.PullBack

/-!
# Relative framed links in an open part of a region

Let the map `ι` identify a manifold `M` with an open part of a region `N`
(`Manifold.IsRegionPart`), for example with the part of `N` where its boundary is smooth.  If this
part contains the interior points of `N` and the framed points, then it contains all relative framed
links of `N`, and a smooth family of such links is a smooth family of links of `M`.

## Main results

* `Manifold.IsRegionPart.mem_regionBoundary_iff`: the boundaries of `M` and `N`.
* `Skein.IsRelBandSystem.clamp`, `Skein.exists_room_interior`: closed bands given by maps of the
  plane to the interior.
* `Skein.exists_lift_family`: families of links of `N` as families of links of `M`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  {N : Set W} {ι : M → W}

/-- The boundary of an open part of a region is the boundary of the region in it. -/
theorem Manifold.IsRegionPart.mem_regionBoundary_iff [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (h : IsRegionPart J I N ι) (hd : finrank ℝ F = finrank ℝ E) {x : M} :
    ι x ∈ Skein.regionBoundary I N ↔ x ∈ Skein.regionBoundary J (univ : Set M) := by
  have h1 := Skein.mem_diff_regionBoundary_iff (I := I) (N := N) (x := ι x)
  have h2 := Skein.mem_diff_regionBoundary_iff (I := J) (N := univ) (x := x)
  rw [← h.isInteriorPoint_iff hd] at h1
  simp only [interior_univ, mem_univ, true_and] at h2
  rw [← not_iff_not]
  exact ⟨fun hx => (h2.2 (h1.1 ⟨h.mem x, hx⟩)).2, fun hx => (h1.2 (h2.1 ⟨mem_univ x, hx⟩)).2⟩

namespace Skein

variable [T2Space W] [IsManifold I ∞ W] [T2Space M] [IsManifold J ∞ M] {k n m : ℕ}
  {ξ : Fin k → ℝ → W}

/-- A relative framed link with the variables across its closed bands clamped. -/
theorem IsRelBandSystem.clamp {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelBandSystem I N ξ b a) {η : ℝ} (hη : 0 < η) :
    IsRelBandSystem I N ξ (fun i p => b i (p.1, closedClamp η p.2)) a := by
  obtain ⟨⟨δ, hδ, h⟩, htr⟩ := h
  refine ⟨⟨δ, hδ, h.1.clamp hη, fun i s t ht => ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun i j s t ht => ?_, h.2.2.2.2.2.2⟩, htr⟩ <;> simp only [closedClamp_of_abs_le hη ht]
  · exact h.2.1 i s t ht
  · exact h.2.2.2.2.2.1 i j s t ht

/-- The closed bands of a family of relative framed links stay in the interior of the region a
little beyond their sides. -/
theorem exists_room_interior {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsRelBandSystem I N ξ (b u) (a u)) :
    ∃ η : ℝ, 0 < η ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i (p : ℝ × ℝ),
      b u i (p.1, closedClamp η p.2) ∈ interior N ∩ I.interior W := by
  obtain ⟨η, hη, hroom⟩ := exists_room hb (fun u hu => (h u hu).1.choose_spec.2.1.2.1)
    (isOpen_interior.inter (I.isOpen_interior (M := W) (n := ∞) (by simp)))
    fun u hu i s t ht => ⟨(h u hu).1.choose_spec.2.2.1 i s t ht,
      (h u hu).1.choose_spec.2.1.2.2.2.2 i s t ht⟩
  exact ⟨η, hη, fun u hu i p => hroom u hu i p.1 _ (abs_closedClamp_le hη p.2)⟩

/-- **Families of relative framed links of a region as families of links of an open part** which
contains the interior points of the region and the framed points. -/
theorem exists_lift_family [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hι : IsRegionPart J I N ι) (hd : finrank ℝ F = finrank ℝ E)
    (hint : interior N ∩ I.interior W ⊆ range ι)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ range ι) {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsRelBandSystem I N ξ (b u) (a u)) :
    ∃ (ξ' : Fin k → ℝ → M) (b' : ℝ → Fin n → ℝ × ℝ → M) (a' : ℝ → Fin m → ℝ × ℝ → M),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ fun q : ℝ × ℝ × ℝ => b' q.1 i q.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (fun q : ℝ × ℝ × ℝ => a' q.1 j q.2)
        (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
      (∀ u, IsRelBandSystem J univ ξ' (b' u) (a' u)) ∧
      ∀ u, ι '' (bandSet (b' u) ∪ arcSet (a' u)) =
        bandSet (b (Real.smoothTransition u)) ∪ arcSet (a (Real.smoothTransition u)) := by
  set σ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have haι : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a u j q ∈ range ι := fun u hu j q hq => by
    obtain ⟨⟨δ, hδ, hp⟩, -⟩ := h u hu
    obtain ⟨hqN, hqb⟩ := hp.2.2.2.2.2.2.1 j q hq
    by_cases hqr : a u j q ∈ regionBoundary I N
    · obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
      have hmem : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i (δ i * t) ∈ range ι := fun i t ht =>
        hξ i _ (abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht))
      rcases hqb.1 hqr with e | e
      · rw [show q = (0, q.2) from Prod.ext e rfl, (hi q.2 hq.2).1]
        exact hmem i _ ⟨neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩
      · rw [show q = (1, q.2) from Prod.ext e rfl, (hi q.2 hq.2).2]
        exact hmem i' _ hq.2
    · exact hint (mem_diff_regionBoundary_iff.1 ⟨hqN, hqr⟩)
  obtain ⟨η, hη, hroom⟩ := exists_room_interior (fun i => (hb i).continuous) h
  choose b' hb' using fun u i (p : ℝ × ℝ) => hint (hroom _ (hσ u) i p)
  choose a' ha' using fun u j (p : ℝ × ℝ) => haι (σ u) (hσ u) j
    (projIcc (0 : ℝ) 1 zero_le_one p.1, projIcc (-1 : ℝ) 1 (by norm_num) p.2)
    ⟨Subtype.property _, Subtype.property _⟩
  choose ξ' hξ' using fun i (t : ℝ) => hξ i (projIcc (-1 : ℝ) 1 (by norm_num) t)
    (Subtype.property _)
  have ha'' : ∀ u j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ι (a' u j q) = a (σ u) j q :=
    fun u j q hq => by rw [ha', projIcc_of_mem _ hq.1, projIcc_of_mem _ hq.2]
  have hbs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ fun q : ℝ × ℝ × ℝ => b' q.1 i q.2 := fun i q =>
    hι.contMDiffWithinAt_of_comp (by
      rw [show (ι ∘ fun q : ℝ × ℝ × ℝ => b' q.1 i q.2) = fun q =>
        b (σ q.1) i (q.2.1, closedClamp η q.2.2) from funext fun q => hb' q.1 i q.2]
      exact (hb i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_closedClamp η).comp
          (contDiff_snd.comp contDiff_snd)))).contMDiff q)
  have has : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (fun q : ℝ × ℝ × ℝ => a' q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := fun j q hq => hι.contMDiffWithinAt_of_comp
    (((ha j).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      contDiff_snd).contMDiff.contMDiffOn (fun q hq => ⟨mem_univ _, hq.2⟩) q hq).congr
      (fun q' hq' => ha'' _ j _ hq'.2) (ha'' _ j _ hq.2))
  refine ⟨ξ', b', a', hbs, has, fun u => ((h _ (hσ u)).clamp hη).of_comp hι.contMDiff.contMDiffOn
    hι.injective.injOn subset_rfl (subset_univ _)
    (fun x _ => (hι.mem_regionBoundary_iff hd).symm) (fun i t ht x _ e => hι.injective ?_)
    (fun i => (hbs i).comp (contDiff_const.prodMk contDiff_id).contMDiff)
    (fun j => (has j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hq⟩)
    (fun i p => ⟨mem_univ _, hb' u i p⟩) fun j q hq => ⟨mem_univ _, ha'' u j q hq⟩, fun u => ?_⟩
  · rw [hξ', projIcc_of_mem _ ht, e]
  · rw [image_union, ← bandSet_comp, ← arcSet_map, ← bandSet_clamp (b (σ u)) hη]
    simp only [hb']
    congr 1
    ext x
    exact exists_congr fun j => exists_congr fun s => exists_congr fun t =>
      and_congr_right fun h0 => and_congr_right fun h1 => and_congr_right fun ht => by
        simp only [ha'' u j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩]

end Skein
