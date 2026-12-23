/-
Two spaces with a design in common have a common quotient.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.Collapse

/-!
# Designs and their common quotient

A compact metric space `X` contains a closed set, the image of `D`, whose complement is cut into
a null family of pairwise disjoint open gaps, each gap with its frontier in a given part of the
image.  If `H` contains the same `D` with gaps indexed alike and with frontiers in the same parts,
then collapsing each closed gap, thickened by a member of a null family of `D`, gives the same
quotient of the two spaces, by maps that agree on `D`.  When the map from `H` is near
homeomorphisms, this gives a map `X → H` with countably many singular values, nowhere dense and
off the marked part of the boundary: the input of the recognition by replication.

* `TopologicalFour.Skyscraper.HasGaps`: the hypothesis on each of the two spaces.
* `TopologicalFour.Skyscraper.HasGaps.exists_collapse_map`: the map to the quotient of the design.
* `TopologicalFour.Skyscraper.exists_commonQuotient`: the common quotient.
* `TopologicalFour.Skyscraper.exists_map_of_commonQuotient`: the map from `X` to `H`.
-/

open Metric Set Function TopologicalSpace
open scoped Topology
open Topology (IsClosedEmbedding)

namespace TopologicalFour.Skyscraper

universe u

variable {ι : Type*} {D : Type u} [MetricSpace D] [CompactSpace D]
  {X : Type*} [MetricSpace X]

/-- The map `d` embeds `D` in `X`, the sets `U i` are the gaps of its complement, null, and the
frontier of `U i` lies in the image of `F i` and meets it. -/
structure HasGaps (d : D → X) (U : ι → Set X) (F : ι → Set D) : Prop where
  continuous : Continuous d
  injective : Injective d
  isOpen : ∀ i, IsOpen (U i)
  disjoint : Pairwise (Disjoint on U)
  disjoint_range : ∀ i, Disjoint (U i) (range d)
  cover : ∀ x, x ∈ range d ∨ ∃ i, x ∈ U i
  closure_subset : ∀ i, closure (U i) ⊆ U i ∪ d '' F i
  exists_mem : ∀ i, ∃ a ∈ F i, d a ∈ closure (U i)
  null : ∀ δ > 0, {i | δ < diam (U i)}.Finite

variable {d : D → X} {U : ι → Set X} {F : ι → Set D}

namespace HasGaps

omit [MetricSpace D] [CompactSpace D] in
/-- In a connected space a nonempty gap with the frontier in a given part meets that part. -/
theorem exists_mem_of_connected [PreconnectedSpace X] [Nonempty D] {i : ι} (hU : IsOpen (U i))
    (hne : (U i).Nonempty) (hdisj : Disjoint (U i) (range d))
    (hcl : closure (U i) ⊆ U i ∪ d '' F i) : ∃ a ∈ F i, d a ∈ closure (U i) := by
  by_contra! h
  have hclosed : IsClosed (U i) := isClosed_of_closure_subset fun x hx => by
    rcases hcl hx with hx' | ⟨a, ha, rfl⟩
    · exact hx'
    · exact absurd hx (h a ha)
  obtain ⟨a⟩ := ‹Nonempty D›
  have := IsClopen.eq_univ ⟨hclosed, hU⟩ hne
  exact hdisj.notMem_of_mem_right (mem_range_self a) (this.symm ▸ mem_univ (d a))

/-- A member of the family with its thickening is closed. -/
theorem isClosed_union (h : HasGaps d U F) {i : ι} {G : Set D} (hG : IsClosed G) (hFG : F i ⊆ G) :
    IsClosed (U i ∪ d '' G) := by
  refine isClosed_of_closure_subset ?_
  rw [closure_union, (hG.isCompact.image h.continuous).isClosed.closure_eq]
  exact union_subset ((h.closure_subset i).trans (union_subset_union_right _ (image_mono hFG)))
    subset_union_right

/-- The gaps with their thickenings form a null family. -/
theorem null_union (h : HasGaps d U F) [CompactSpace X] {G : ι → Set D}
    (hFG : ∀ i, F i ⊆ G i) (hn : ∀ δ > 0, {i | δ < diam (G i)}.Finite) {δ : ℝ} (hδ : 0 < δ) :
    {i | δ < diam (U i ∪ d '' G i)}.Finite := by
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous h.continuous) (δ / 2) (half_pos hδ)
  refine ((h.null _ (half_pos hδ)).union (hn _ (half_pos hη))).subset fun i hi => ?_
  by_contra hsmall
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hsmall
  obtain ⟨a, ha, ha'⟩ := h.exists_mem i
  have hG : diam (d '' G i) ≤ δ / 2 := by
    refine diam_le_of_forall_dist_le (half_pos hδ).le ?_
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    exact (hmod (((dist_le_diam_of_mem (Bornology.IsBounded.all _) hb hc).trans
      hsmall.2).trans_lt (half_lt_self hη))).le
  rw [mem_ofPred_eq] at hi
  refine hi.not_ge ?_
  calc diam (U i ∪ d '' G i) ≤ diam (closure (U i) ∪ d '' G i) :=
        diam_mono (union_subset_union_left _ subset_closure) (Bornology.IsBounded.all _)
    _ ≤ diam (closure (U i)) + diam (d '' G i) :=
        diam_union' ⟨d a, ha', mem_image_of_mem d (hFG i ha)⟩
    _ ≤ δ := by rw [Metric.diam_closure]; linarith [hsmall.1]

/-- A map of `D` that collapses the thickenings of the gaps extends over the gaps, with point
preimages the points and the thickened gaps. -/
theorem exists_collapse_map (h : HasGaps d U F) [CompactSpace X] {G : ι → Set D}
    (hd : Pairwise (Disjoint on G)) (hFG : ∀ i, F i ⊆ G i) {Q : Type*} [MetricSpace Q] {π : D → Q}
    (hπ : Continuous π)
    (hπG : ∀ a b, π a = π b ↔ a = b ∨ ∃ i, a ∈ G i ∧ b ∈ G i) :
    ∃ f : X → Q, Continuous f ∧ (∀ a, f (d a) = π a) ∧
      (∀ i, ∀ x ∈ U i, ∀ a ∈ G i, f x = π a) ∧
      ∀ x y, f x = f y ↔ x = y ∨ ∃ i, x ∈ U i ∪ d '' G i ∧ y ∈ U i ∪ d '' G i := by
  choose a₀ ha₀ ha₀' using h.exists_mem
  classical
  let f : X → Q := fun x =>
    if hx : x ∈ range d then π hx.choose else π (a₀ ((h.cover x).resolve_left hx).choose)
  have hfd : ∀ a, f (d a) = π a := fun a => by
    have hx : d a ∈ range d := mem_range_self a
    simp only [f, dif_pos hx]
    rw [h.injective hx.choose_spec]
  have hfU : ∀ i, ∀ x ∈ U i, ∀ a ∈ G i, f x = π a := fun i x hx a ha => by
    have hxd : x ∉ range d := fun hd => (h.disjoint_range i).notMem_of_mem_left hx hd
    simp only [f, dif_neg hxd]
    have hi : ((h.cover x).resolve_left hxd).choose = i :=
      h.disjoint.eq (not_disjoint_iff.2 ⟨x, ((h.cover x).resolve_left hxd).choose_spec, hx⟩)
    rw [hi]
    exact (hπG _ _).2 (Or.inr ⟨i, hFG i (ha₀ i), ha⟩)
  refine ⟨f, continuous_iff_continuousAt.2 fun x => ?_, hfd, hfU, fun x y => ?_⟩
  · rcases h.cover x with ⟨a, rfl⟩ | ⟨i, hi⟩
    swap
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem ((h.isOpen i).mem_nhds hi)
        fun y hy => (hfU i y hy _ (hFG i (ha₀ i))).symm)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨η, hη, hηπ⟩ := Metric.continuous_iff.1 hπ a ε hε
    have he : IsClosedEmbedding d := h.continuous.isClosedEmbedding h.injective
    obtain ⟨δ, hδ, hδd⟩ : ∃ δ > 0, ∀ b, dist (d b) (d a) < δ → dist b a < η := by
      have := he.isInducing.nhds_eq_comap a ▸ ball_mem_nhds a hη
      obtain ⟨S, hS, hSb⟩ := Filter.mem_comap.1 this
      obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 hS
      exact ⟨δ, hδ, fun b hb => hSb (hδS hb)⟩
    set bad := {i | δ / 2 < diam (U i) ∧ d a ∉ closure (U i)} with hbad
    have hfin : bad.Finite := (h.null _ (half_pos hδ)).subset fun i hi => hi.1
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1
      (hfin.isClosed_biUnion fun i _ => isClosed_closure (s := U i)).isOpen_compl (d a) (by
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        exact fun i hi => hi.2)
    refine ⟨min r (δ / 2), lt_min hr (half_pos hδ), fun {y} hy => ?_⟩
    have hyδ := hy.trans_le (min_le_right r _)
    rw [hfd]
    rcases h.cover y with ⟨b, rfl⟩ | ⟨i, hi⟩
    · rw [hfd]
      exact hηπ b (hδd b (hyδ.trans (half_lt_self hδ)))
    by_cases hclose : d a ∈ closure (U i)
    · rcases h.closure_subset i hclose with hmem | ⟨b, hb, hba⟩
      · exact absurd (mem_range_self a) ((h.disjoint_range i).notMem_of_mem_left hmem)
      · rw [hfU i y hi a (hFG i (h.injective hba ▸ hb)), dist_self]
        exact hε
    have hsmall : diam (U i) ≤ δ / 2 := le_of_not_gt fun hgt =>
      hrs (mem_ball.2 (hy.trans_le (min_le_left r _)))
        (mem_iUnion₂.2 ⟨i, ⟨hgt, hclose⟩, subset_closure hi⟩)
    rw [hfU i y hi _ (hFG i (ha₀ i))]
    refine hηπ _ (hδd _ ?_)
    have h1 : dist (d (a₀ i)) y ≤ δ / 2 :=
      (dist_le_diam_of_mem (Bornology.IsBounded.all _) (ha₀' i) (subset_closure hi)).trans
        ((Metric.diam_closure _).trans_le hsmall)
    linarith [dist_triangle (d (a₀ i)) y (d a)]
  · have key : ∀ i, ∀ z ∈ U i ∪ d '' G i, f z = π (a₀ i) := by
      rintro i z (hz | ⟨a, ha, rfl⟩)
      · exact hfU i z hz _ (hFG i (ha₀ i))
      · rw [hfd]
        exact (hπG _ _).2 (Or.inr ⟨i, ha, hFG i (ha₀ i)⟩)
    have rep : ∀ z, ∃ b, f z = π b ∧ (z = d b ∨ ∃ i, z ∈ U i ∧ b = a₀ i) := fun z => by
      rcases h.cover z with ⟨b, rfl⟩ | ⟨i, hi⟩
      · exact ⟨b, hfd b, Or.inl rfl⟩
      · exact ⟨a₀ i, key i z (Or.inl hi), Or.inr ⟨i, hi, rfl⟩⟩
    have mem : ∀ {z b k}, (z = d b ∨ ∃ i, z ∈ U i ∧ b = a₀ i) → b ∈ G k →
        z ∈ U k ∪ d '' G k := by
      rintro z b k (rfl | ⟨i, hi, rfl⟩) hb
      · exact Or.inr (mem_image_of_mem d hb)
      · exact Or.inl (hd.eq (not_disjoint_iff.2 ⟨a₀ i, hFG i (ha₀ i), hb⟩) ▸ hi)
    constructor
    · intro hxy
      obtain ⟨b, hxb, hb⟩ := rep x
      obtain ⟨c, hyc, hc⟩ := rep y
      rw [hxb, hyc, hπG] at hxy
      rcases hxy with rfl | ⟨k, hbk, hck⟩
      · rcases hb with hb' | ⟨i, hi, hbi⟩
        · rcases hc with hc' | ⟨i, hi, hci⟩
          · exact Or.inl (hb'.trans hc'.symm)
          · exact Or.inr ⟨i, mem (Or.inl hb') (hci ▸ hFG i (ha₀ i)), Or.inl hi⟩
        · exact Or.inr ⟨i, Or.inl hi, mem hc (hbi ▸ hFG i (ha₀ i))⟩
      · exact Or.inr ⟨k, mem hb hbk, mem hc hck⟩
    · rintro (rfl | ⟨i, hx, hy⟩)
      · rfl
      · rw [key i x hx, key i y hy]

end HasGaps

/-- Two spaces with the same design have a common quotient: each gap is collapsed together with
its thickening in `D`, and the two collapsing maps agree on `D`. -/
theorem exists_commonQuotient {H : Type*} [MetricSpace H] [CompactSpace X] [CompactSpace H]
    {d' : D → H} {V : ι → Set H} (hX : HasGaps d U F) (hH : HasGaps d' V F) {G : ι → Set D}
    (hc : ∀ i, IsClosed (G i)) (hd : Pairwise (Disjoint on G)) (hFG : ∀ i, F i ⊆ G i)
    (hn : ∀ δ > 0, {i | δ < diam (G i)}.Finite) :
    ∃ (Q : Type u) (_ : MetricSpace Q) (π : D → Q) (f : X → Q) (g : H → Q),
      CompactSpace Q ∧ Continuous π ∧ Surjective π ∧
      (∀ a b, π a = π b ↔ a = b ∨ ∃ i, a ∈ G i ∧ b ∈ G i) ∧
      (Continuous f ∧ Surjective f ∧ (∀ a, f (d a) = π a) ∧
        (∀ i, ∀ x ∈ U i, ∀ a ∈ G i, f x = π a) ∧
        ∀ x y, f x = f y ↔ x = y ∨ ∃ i, x ∈ U i ∪ d '' G i ∧ y ∈ U i ∪ d '' G i) ∧
      Continuous g ∧ Surjective g ∧ (∀ a, g (d' a) = π a) ∧
        (∀ i, ∀ x ∈ V i, ∀ a ∈ G i, g x = π a) ∧
        ∀ x y, g x = g y ↔ x = y ∨ ∃ i, x ∈ V i ∪ d' '' G i ∧ y ∈ V i ∪ d' '' G i := by
  obtain ⟨Q, _, π, hQ, hπ, hπs, hπG⟩ := exists_collapse hc hd hn
  obtain ⟨f, hf⟩ := hX.exists_collapse_map hd hFG hπ hπG
  obtain ⟨g, hg⟩ := hH.exists_collapse_map hd hFG hπ hπG
  refine ⟨Q, ‹_›, π, f, g, hQ, hπ, hπs, hπG, ⟨hf.1, fun q => ?_, hf.2⟩, hg.1, fun q => ?_, hg.2⟩
  · obtain ⟨a, rfl⟩ := hπs q
    exact ⟨d a, hf.2.1 a⟩
  · obtain ⟨a, rfl⟩ := hπs q
    exact ⟨d' a, hg.2.1 a⟩

/-- If the collapse of the design of `H` is near enough to a homeomorphism to give one that agrees
with it on the marked part `A`, then the common quotient gives a map from `X` onto `H` which
agrees on `A` with the identity of the designs, has `d '' A` as the preimage of `d' '' A`, and
has countably many singular values, nowhere dense and off `d' '' A`. -/
theorem exists_map_of_commonQuotient [Countable ι] {H : Type*} [MetricSpace H] [CompactSpace X]
    [CompactSpace H] {d' : D → H} {V : ι → Set H} (hX : HasGaps d U F) (hH : HasGaps d' V F)
    {G : ι → Set D} (hc : ∀ i, IsClosed (G i)) (hd : Pairwise (Disjoint on G))
    (hFG : ∀ i, F i ⊆ G i) (hn : ∀ δ > 0, {i | δ < diam (G i)}.Finite)
    (hdense : interior (closure (⋃ i, G i)) = ∅) {A : Set D} (hA : ∀ i, Disjoint A (G i))
    (hnear : ∀ (Q : Type u) [MetricSpace Q] [CompactSpace Q] (g : H → Q), Continuous g →
      Surjective g →
      (∀ x y, g x = g y ↔ x = y ∨ ∃ i, x ∈ V i ∪ d' '' G i ∧ y ∈ V i ∪ d' '' G i) →
      ∃ e : H ≃ₜ Q, ∀ a ∈ A, e (d' a) = g (d' a)) :
    ∃ φ : X → H, Continuous φ ∧ Surjective φ ∧ (∀ a ∈ A, φ (d a) = d' a) ∧
      φ ⁻¹' (d' '' A) = d '' A ∧
      ∃ S : Set H, S.Countable ∧ interior (closure S) = ∅ ∧ Disjoint S (d' '' A) ∧
        ∀ x y, φ x = φ y → φ x ∉ S → x = y := by
  obtain ⟨Q, _, π, f, g, hQ, hπ, hπs, hπG, ⟨hfc, hfs, hfd, hfU, hff⟩, hgc, hgs, hgd, -, hgg⟩ :=
    exists_commonQuotient hX hH hc hd hFG hn
  obtain ⟨e, he⟩ := hnear Q g hgc hgs hgg
  choose a₀ ha₀ ha₀' using hX.exists_mem
  set C := closure (⋃ i, G i)
  -- the closed saturated set over the singular values is nowhere dense
  have hC : π ⁻¹' (π '' C) = C := by
    refine (subset_preimage_image π C).antisymm' fun a ha => ?_
    obtain ⟨b, hb, hab⟩ := ha
    rcases (hπG _ _).1 hab with rfl | ⟨i, -, hai⟩
    · exact hb
    · exact subset_closure (mem_iUnion_of_mem i hai)
  have hS : interior (π '' C) = ∅ := by
    by_contra hne
    obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨a, rfl⟩ := hπs q
    have : a ∈ interior C :=
      interior_mono hC.le (preimage_interior_subset_interior_preimage hπ hq)
    rw [hdense] at this
    exact this
  have hcl : IsClosed (π '' C) := (isClosed_closure.isCompact.image hπ).isClosed
  have hAx : ∀ a ∈ A, ∀ i, π a ≠ π (a₀ i) := fun a ha i h => by
    rcases (hπG _ _).1 h with rfl | ⟨j, hj, -⟩
    · exact (hA i).notMem_of_mem_left ha (hFG i (ha₀ i))
    · exact (hA j).notMem_of_mem_left ha hj
  refine ⟨e.symm ∘ f, e.symm.continuous.comp hfc, e.symm.surjective.comp hfs, fun a ha => ?_, ?_,
    range fun i => e.symm (π (a₀ i)), countable_range _, ?_, ?_, fun x y hxy hx => ?_⟩
  · rw [comp_apply, hfd, ← hgd, ← he a ha, e.symm_apply_apply]
  · ext x
    constructor
    · rintro ⟨a, ha, hax⟩
      refine ⟨a, ha, ?_⟩
      have hfx : f (d a) = f x := by
        rw [hfd, ← hgd, ← he a ha, hax, comp_apply, e.apply_symm_apply]
      rcases (hff _ _).1 hfx with h | ⟨i, hi | ⟨b, hb, hbe⟩, -⟩
      · exact h
      · exact absurd (mem_range_self a) ((hX.disjoint_range i).notMem_of_mem_left hi)
      · exact absurd (hX.injective hbe ▸ hb) ((hA i).notMem_of_mem_left ha)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, by rw [comp_apply, hfd, ← hgd, ← he a ha, e.symm_apply_apply]⟩
  · have hsub : closure (range fun i => e.symm (π (a₀ i))) ⊆ e ⁻¹' (π '' C) := by
      refine closure_minimal ?_ (hcl.preimage e.continuous)
      rintro _ ⟨i, rfl⟩
      exact ⟨a₀ i, subset_closure (mem_iUnion_of_mem i (hFG i (ha₀ i))), by simp⟩
    refine subset_empty_iff.1 ((interior_mono hsub).trans ?_)
    rw [← e.preimage_interior, hS, preimage_empty]
  · rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨a, ha, hax⟩
    exact hAx a ha i (by rw [← hgd, ← he a ha, hax, e.apply_symm_apply])
  · rcases (hff _ _).1 (e.symm.injective hxy) with h | ⟨i, hi, -⟩
    · exact h
    refine absurd ⟨i, ?_⟩ hx
    rcases hi with hi | ⟨b, hb, rfl⟩
    · simp [hfU i x hi _ (hFG i (ha₀ i))]
    · simp only [comp_apply, hfd]
      rw [(hπG _ _).2 (Or.inr ⟨i, hb, hFG i (ha₀ i)⟩)]

end TopologicalFour.Skyscraper
