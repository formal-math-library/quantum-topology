/-
An ambient isotopy of a punctured surface carries a loop around a puncture to a loop around the
same puncture.
-/
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Surface.PeripheralAround

/-!
# Isotopies of a punctured surface fix its punctures

Let `ι` embed a space `S` as an open subset of a compact Hausdorff space `Sbar` with finite
complement, the punctures, and let `Φ` be an isotopy of `S`: a homeomorphism of `ℝ × S` which
preserves the first coordinate, the time, and is the identity at time `0`.  No compact support
is asked.  Then the time-`1` map, extended by the identity on the punctures, is continuous on
`Sbar`: a point near a puncture `v` stays near `v` during the isotopy, because the points which
meet a given compact set of `S` at some time between `0` and `1` form a compact set, and the
track of a point is connected.

Consequently the time-`1` map carries a loop around the puncture `v`, the boundary circle of an
embedded closed disc of `Sbar` whose only puncture is `v`, to a loop around the same puncture.

## Main results

* `Surface.continuous_extendThrough_of_isotopy`: the extension of the time-`1` map is
  continuous.
* `Surface.IsPeripheralLoopAround.image_isotopy`: the image of a loop around `v` is a loop
  around `v`.
-/

open Set Topology

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The time-`1` map of an isotopy of `S`, extended by the identity on the finitely many points
of a compact Hausdorff space `Sbar` outside the open subset `S`, is continuous. -/
theorem continuous_extendThrough_of_isotopy [T2Space Sbar] [CompactSpace Sbar] {ι : S → Sbar}
    (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite) (Φ : ℝ × S ≃ₜ ℝ × S)
    (h1 : ∀ x, (Φ x).1 = x.1) (h0 : ∀ p, Φ (0, p) = (0, p)) :
    Continuous (extendThrough ι fun p => (Φ (1, p)).2) := by
  classical
  set φ : S → S := fun p => (Φ (1, p)).2 with hφ
  have hφc : Continuous φ :=
    (continuous_snd.comp Φ.continuous).comp (Continuous.prodMk_right 1)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ range ι
  · obtain ⟨p, rfl⟩ := hx
    have he : extendThrough ι φ ∘ ι = fun p => ι (φ p) :=
      funext fun p => extendThrough_apply hι.injective _ _
    have hc : ContinuousAt (extendThrough ι φ ∘ ι) p := by
      rw [he]
      exact (hι.continuous.comp hφc).continuousAt
    exact hι.continuousAt_iff.1 hc
  · -- `x` is a puncture
    rw [ContinuousAt, extendThrough_of_notMem _ hx]
    intro W hW
    obtain ⟨U₀, hU₀, hdisj₀⟩ := hfin.t2_separation
    -- disjoint open neighbourhoods of the punctures, the one of `x` inside `W`
    set U : Sbar → Set Sbar := fun u => if u = x then U₀ x ∩ interior W else U₀ u with hU
    have hUx : U x = U₀ x ∩ interior W := by simp [hU]
    have hUsub : ∀ u, U u ⊆ U₀ u := fun u => by
      by_cases hu : u = x
      · subst hu
        rw [hUx]
        exact inter_subset_left
      · simp [hU, hu]
    have hUmem : ∀ u, u ∈ U u := fun u => by
      by_cases hu : u = x
      · subst hu
        rw [hUx]
        exact ⟨(hU₀ u).1, mem_interior_iff_mem_nhds.2 hW⟩
      · simpa [hU, hu] using (hU₀ u).1
    have hUopen : ∀ u, IsOpen (U u) := fun u => by
      by_cases hu : u = x
      · subst hu
        rw [hUx]
        exact (hU₀ u).2.inter isOpen_interior
      · simpa [hU, hu] using (hU₀ u).2
    -- the compact rest of the surface
    set K : Set Sbar := (⋃ u ∈ (range ι)ᶜ, U u)ᶜ with hK
    have hKc : IsCompact K :=
      (isOpen_biUnion fun u _ => hUopen u).isClosed_compl.isCompact
    have hKsub : K ⊆ range ι := by
      intro y hy
      by_contra hyr
      exact hy (mem_biUnion hyr (hUmem y))
    have hKS : IsCompact (ι ⁻¹' K) := hι.isInducing.isCompact_preimage' hKc hKsub
    -- the points which meet it at some time between `0` and `1`
    set K' : Set S := Prod.snd '' (Φ.symm '' (Icc (0 : ℝ) 1 ×ˢ (ι ⁻¹' K))) with hK'
    have hK'c : IsCompact K' :=
      ((isCompact_Icc.prod hKS).image Φ.symm.continuous).image continuous_snd
    have hK'cl : IsClosed (ι '' K') := (hK'c.image hι.continuous).isClosed
    have hxK' : x ∉ ι '' K' := fun h => hx (image_subset_range _ _ h)
    have hW₀ : U x ∩ (ι '' K')ᶜ ∈ 𝓝 x :=
      ((hUopen x).inter hK'cl.isOpen_compl).mem_nhds ⟨hUmem x, hxK'⟩
    have hUW : U x ⊆ W := by
      rw [hUx]
      exact inter_subset_right.trans interior_subset
    rw [Filter.mem_map]
    refine Filter.mem_of_superset hW₀ ?_
    rintro y ⟨hyU, hyK⟩
    show extendThrough ι φ y ∈ W
    by_cases hy : y ∈ range ι
    · obtain ⟨p, rfl⟩ := hy
      rw [extendThrough_apply hι.injective]
      -- the track of `p` during the isotopy
      set c : ℝ → Sbar := fun t => ι (Φ (t, p)).2 with hc
      have hcc : Continuous c :=
        hι.continuous.comp ((continuous_snd.comp Φ.continuous).comp (Continuous.prodMk_left p))
      have hcK : ∀ t ∈ Icc (0 : ℝ) 1, c t ∉ K := by
        intro t ht hct
        refine hyK ⟨p, ⟨(t, p), ⟨Φ (t, p), ⟨?_, hct⟩, Φ.symm_apply_apply _⟩, rfl⟩, rfl⟩
        rw [h1]
        exact ht
      have hcr : ∀ t, c t ∈ range ι := fun t => mem_range_self _
      have hpre : IsPreconnected (c '' Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image c hcc.continuousOn
      have hBopen : IsOpen (⋃ u ∈ (range ι)ᶜ \ {x}, U u) := isOpen_biUnion fun u _ => hUopen u
      have hAB : Disjoint (U x) (⋃ u ∈ (range ι)ᶜ \ {x}, U u) := by
        rw [disjoint_iUnion₂_right]
        intro u hu
        exact (hdisj₀ hx hu.1 (fun h => hu.2 h.symm)).mono (hUsub x) (hUsub u)
      have hcover : c '' Icc (0 : ℝ) 1 ⊆ U x ∪ ⋃ u ∈ (range ι)ᶜ \ {x}, U u := by
        rintro _ ⟨t, ht, rfl⟩
        have h2 : c t ∈ ⋃ u ∈ (range ι)ᶜ, U u := by
          by_contra h3
          exact hcK t ht h3
        obtain ⟨u, hu, hcu⟩ := mem_iUnion₂.1 h2
        by_cases hux : u = x
        · exact Or.inl (hux ▸ hcu)
        · exact Or.inr (mem_biUnion (⟨hu, hux⟩ : u ∈ (range ι)ᶜ \ {x}) hcu)
      have hc0 : c 0 = ι p := by simp [hc, h0]
      have h0mem : c 0 ∈ c '' Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have h1mem : c 1 ∈ c '' Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      rcases hpre.subset_or_subset (hUopen x) hBopen hAB hcover with h | h
      · exact hUW (h h1mem)
      · exact absurd (h h0mem) (disjoint_left.1 hAB (hc0 ▸ hyU))
    · rw [extendThrough_of_notMem _ hy]
      exact hUW hyU

/-- **An isotopy of a punctured surface fixes its punctures.**  Let `ι` embed `S` as an open
subset with finite complement of a compact Hausdorff space `Sbar`, and let `Φ` be an isotopy of
`S`, a homeomorphism of `ℝ × S` preserving the time which is the identity at time `0`.  If the
image of `C` in `Sbar` is a loop around the puncture `v`, so is the image of `C` under the
time-`1` map of the isotopy. -/
theorem IsPeripheralLoopAround.image_isotopy [T2Space Sbar] [CompactSpace Sbar] {ι : S → Sbar}
    (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite) (Φ : ℝ × S ≃ₜ ℝ × S)
    (h1 : ∀ x, (Φ x).1 = x.1) (h0 : ∀ p, Φ (0, p) = (0, p)) {v : Sbar} {C : Set S}
    (hC : IsPeripheralLoopAround (range ι)ᶜ v (ι '' C)) :
    IsPeripheralLoopAround (range ι)ᶜ v (ι '' ((fun p => (Φ (1, p)).2) '' C)) := by
  obtain ⟨-, f, hf, hfC, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 hC
  set φ : S → S := fun p => (Φ (1, p)).2 with hφ
  have hv : v ∈ range f ∩ (range ι)ᶜ := hfV ▸ mem_singleton v
  have hφi : Function.Injective φ := fun p q h => by
    have h2 : Φ (1, p) = Φ (1, q) := Prod.ext ((h1 (1, p)).trans (h1 (1, q)).symm) h
    exact (Prod.ext_iff.1 (Φ.injective h2)).2
  have hψc : Continuous (extendThrough ι φ) :=
    continuous_extendThrough_of_isotopy hι hfin Φ h1 h0
  have hψr : ∀ y, extendThrough ι φ y ∈ range ι ↔ y ∈ range ι := fun y => by
    by_cases hy : y ∈ range ι
    · obtain ⟨p, rfl⟩ := hy
      rw [extendThrough_apply hι.injective]
      exact ⟨fun _ => mem_range_self p, fun _ => mem_range_self _⟩
    · rw [extendThrough_of_notMem _ hy]
  have hψi : Function.Injective (extendThrough ι φ) := fun y y' h => by
    by_cases hy : y ∈ range ι
    · have hy' : y' ∈ range ι := (hψr y').1 (h ▸ (hψr y).2 hy)
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨p', rfl⟩ := hy'
      rw [extendThrough_apply hι.injective, extendThrough_apply hι.injective] at h
      rw [hφi (hι.injective h)]
    · have hy' : y' ∉ range ι := fun h' => hy ((hψr y).1 (h ▸ (hψr y').2 h'))
      rwa [extendThrough_of_notMem _ hy, extendThrough_of_notMem _ hy'] at h
  have : CompactSpace ↥(Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine Surface.isPeripheralLoopAround_iff.2
    ⟨fun h => hv.2 (image_subset_range _ _ h), extendThrough ι φ ∘ f,
    ((hψc.comp hf.continuous).isClosedEmbedding (hψi.comp hf.injective)).isEmbedding, ?_, ?_⟩
  · rw [image_comp, hfC, image_image, image_image]
    exact image_congr fun p _ => extendThrough_apply hι.injective _ _
  · rw [range_comp]
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      have hz' : z ∈ range f ∩ (range ι)ᶜ := ⟨hz, fun h => hy ((hψr z).2 h)⟩
      rw [hfV, mem_singleton_iff] at hz'
      rw [hz', extendThrough_of_notMem _ hv.2]
      exact mem_singleton v
    · intro hy
      rw [mem_singleton_iff] at hy
      subst hy
      exact ⟨⟨y, hv.1, extendThrough_of_notMem _ hv.2⟩, hv.2⟩

end Surface
