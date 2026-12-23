/-
The collapse of a design in the standard handle is near homeomorphisms.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.RecursiveShapes
import Canon.Lemmas.TopologicalFour.Skyscraper.Design

/-!
# Collapsing a design is near homeomorphisms

When each gap of a design, thickened by its member of the null family, is recursively
starlike-equivalent, the map which collapses these sets is as near as one likes to homeomorphisms
which agree with it on any closed set missing all of them.

* `TopologicalFour.Skyscraper.HasGaps.exists_homeomorph_near_collapse`: the near homeomorphisms.
-/

open Metric Set Function Topology

namespace TopologicalFour.Skyscraper

universe u

variable {ι : Type*} {D : Type u} [MetricSpace D] [CompactSpace D]
  {H : Type*} [MetricSpace H] [CompactSpace H] {d : D → H} {V : ι → Set H} {F G : ι → Set D}

open TopologicalFour.Decomposition in
/-- A collapse of the thickened gaps, each recursively starlike-equivalent, is as near as one
likes to homeomorphisms that agree with it on a closed set which misses them. -/
theorem HasGaps.exists_homeomorph_near_collapse (h : HasGaps d V F) (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W] (hd : Pairwise (Disjoint on G))
    (hFG : ∀ i, F i ⊆ G i)
    (hn : ∀ δ > 0, {i | δ < diam (G i)}.Finite)
    (hsh : ∀ i, IsRecursivelyStarlikeEquivalent W (V i ∪ d '' G i))
    {A : Set D} (hA : IsClosed A) (hAG : ∀ i, Disjoint A (G i))
    {Q : Type*} [MetricSpace Q] {g : H → Q} (hgc : Continuous g) (hgs : Surjective g)
    (hg : ∀ x y, g x = g y ↔ x = y ∨ ∃ i, x ∈ V i ∪ d '' G i ∧ y ∈ V i ∪ d '' G i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : H ≃ₜ Q, (∀ x, dist (e x) (g x) < ε) ∧ ∀ a ∈ A, e (d a) = g (d a) := by
  choose a₀ ha₀ _ using h.exists_mem
  set K : ι → Set H := fun i => V i ∪ d '' G i with hK
  have hmem : ∀ i, d (a₀ i) ∈ K i := fun i => Or.inr (mem_image_of_mem d (hFG i (ha₀ i)))
  have hKd : ∀ {i j x}, x ∈ K i → x ∈ K j → i = j := by
    rintro i j x (hx | ⟨b, hb, rfl⟩) (hx' | ⟨c, hc, hcx⟩)
    · exact h.disjoint.eq (not_disjoint_iff.2 ⟨x, hx, hx'⟩)
    · exact absurd ⟨c, hcx⟩ ((h.disjoint_range i).notMem_of_mem_left hx)
    · exact absurd (mem_range_self b) ((h.disjoint_range j).notMem_of_mem_left hx')
    · exact hd.eq (not_disjoint_iff.2 ⟨b, hb, h.injective hcx ▸ hc⟩)
  -- a fibre with two points is one of the thickened gaps
  have hfibre : ∀ q, (g ⁻¹' {q}).Nontrivial → ∃ i, g ⁻¹' {q} = K i := by
    intro q hq
    obtain ⟨x, hx, y, hy, hxy⟩ := hq
    obtain ⟨i, hxi, -⟩ :=
      ((hg x y).1 ((mem_singleton_iff.1 hx).trans hy.symm)).resolve_left hxy
    refine ⟨i, subset_antisymm (fun z hz => ?_) fun z hz => ?_⟩
    · rcases (hg x z).1 ((mem_singleton_iff.1 hx).trans hz.symm) with rfl | ⟨j, hxj, hzj⟩
      · exact hxi
      · exact hKd hxj hxi ▸ hzj
    · exact ((hg z x).2 (Or.inr ⟨i, hz, hxi⟩)).trans (mem_singleton_iff.1 hx)
  have hnull : ∀ δ > (0 : ℝ), {q : Q | δ < diam (g ⁻¹' {q})}.Finite := fun δ hδ => by
    refine (((h.null_union hFG hn hδ).image fun i => g (d (a₀ i)))).subset fun q hq => ?_
    rw [mem_ofPred_eq] at hq
    obtain ⟨i, hi⟩ := hfibre q (not_subsingleton_iff.1 fun hs =>
      hδ.not_gt (hq.trans_eq (diam_subsingleton hs)))
    exact ⟨i, by rwa [mem_ofPred_eq, show V i ∪ d '' G i = g ⁻¹' {q} from hi.symm], (hi ▸ hmem i : d (a₀ i) ∈ g ⁻¹' {q})⟩
  obtain ⟨e, heA, he⟩ := exists_homeomorph_near_of_null_squeezable hgc hgs hnull
    (fun q hq => by
      obtain ⟨i, hi⟩ := hfibre q hq
      exact hi ▸ isSqueezable_of_isRecursivelyStarlikeEquivalent (hsh i))
    (A := d '' A) (hA.isCompact.image h.continuous).isClosed
    (fun q hq => by
      obtain ⟨i, hi⟩ := hfibre q hq
      rw [hi, hK, disjoint_union_right]
      exact ⟨(h.disjoint_range i).symm.mono_left (image_subset_range d A),
        (hAG i).image h.injective.injOn (subset_univ _) (subset_univ _)⟩) hε
  exact ⟨e, he, fun a ha => heA (mem_image_of_mem d ha)⟩

end TopologicalFour.Skyscraper
