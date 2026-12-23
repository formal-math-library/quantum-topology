/-
Polygons, nice diagrams and admissible diagrams carried along an embedding.
-/
import Canon.Lemmas.Manifold3.PointedEquator.Basic
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Bordism.ElementaryTransport

/-!
# Diagrams carried along an embedding

Polygons, nice diagrams and admissible diagrams are notions of a surface with two families of
circles on it. An embedding `f` of the ambient space into another space carries the surface
`S` to `f '' S` and the circles `γ i` to `f ∘ γ i`, and the image diagram has the same regions,
corners and periodic domains.

## Main results

* `Manifold3.imageChart`: the chart of the image surface that corresponds to a chart of the
  surface, with `Manifold3.IsCrossingChart.imageChart` and `Manifold3.cornerSet_imageChart`.
* `Manifold3.IsPolygonRegion.image`: the image of a polygon with `n` corners is a polygon with
  `n` corners.
* `Manifold3.IsNiceDiagram.image`: the image of a nice diagram is nice.
* `Manifold3.IsPeriodicDomain.comp`: a periodic domain of the image diagram gives a periodic
  domain of the diagram.
* `Manifold3.IsAdmissibleDiagram.image`: the image of an admissible diagram is admissible.
-/

open Set Topology Function HeegaardFloer

namespace Manifold3

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {f : X → M}

/-- The chart of the image `f '' S` of a surface under an embedding `f` that corresponds to the
chart `c` of the surface `S`. -/
noncomputable def imageChart (hf : IsEmbedding f) {S : Set X} (c : OpenPartialHomeomorph S ℂ) :
    OpenPartialHomeomorph (f '' S) ℂ :=
  (hf.homeomorphImage S).symm.transOpenPartialHomeomorph c

/-- The inverse of the chart of the image surface is the inverse of the chart, followed by the
embedding. -/
theorem imageChart_symm_apply (hf : IsEmbedding f) {S : Set X} (c : OpenPartialHomeomorph S ℂ)
    (z : ℂ) : (((imageChart hf c).symm z : ↥(f '' S)) : M) = f (c.symm z : X) :=
  rfl

/-- The quarters of the chart of the image surface are the images of the quarters. -/
theorem cornerSet_imageChart (hf : IsEmbedding f) {S : Set X} (c : OpenPartialHomeomorph S ℂ)
    (j : ZMod 4) : cornerSet (imageChart hf c) j = f '' cornerSet c j := by
  unfold cornerSet
  rw [image_image]
  rfl

/-- Crossing charts are carried along embeddings. -/
theorem IsCrossingChart.imageChart (hf : IsEmbedding f) {S A B : Set X} {p : X}
    {c : OpenPartialHomeomorph S ℂ} (hc : IsCrossingChart S A B p c) :
    IsCrossingChart (f '' S) (f '' A) (f '' B) (f p) (imageChart hf c) := by
  refine ⟨hc.1, ?_, fun z hz => ?_⟩
  · rw [imageChart_symm_apply, hc.2.1]
  · rw [imageChart_symm_apply, hf.injective.mem_set_image, hf.injective.mem_set_image]
    exact hc.2.2 z hz

omit [TopologicalSpace X] [TopologicalSpace M] in
/-- The image of the surface without two sets. -/
theorem image_sdiff_union (hf : Injective f) (S A B : Set X) :
    f '' (S \ (A ∪ B)) = f '' S \ (f '' A ∪ f '' B) := by
  rw [image_sdiff hf, image_union]

omit [TopologicalSpace X] [TopologicalSpace M] in
/-- The points of the image circles are the images of the points of the circles. -/
theorem circleSet_comp (f : X → M) {ι : Type*} (γ : ι → Circle → X) :
    circleSet (fun i => f ∘ γ i) = f '' circleSet γ := by
  unfold circleSet
  rw [image_iUnion]
  simp only [range_comp]

/-- The image of a polygon with `n` corners under an embedding is a polygon with `n` corners. -/
theorem IsPolygonRegion.image (hf : IsEmbedding f) {S A B R : Set X} {n : ℕ}
    (h : IsPolygonRegion S A B n R) : IsPolygonRegion (f '' S) (f '' A) (f '' B) n (f '' R) := by
  obtain ⟨⟨y, hy, rfl⟩, ⟨e⟩, c, hc, hn⟩ := h
  -- every point common to the image sets comes from a point common to the sets
  have hpre : ∀ p' : ↥(f '' A ∩ f '' B), ∃ p : ↥(A ∩ B), f p = p' := by
    rintro ⟨p', hp'⟩
    rw [← image_inter hf.injective] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    exact ⟨⟨p, hp⟩, rfl⟩
  choose P hP using hpre
  have hPbij : Bijective (Prod.map P (id : ZMod 4 → ZMod 4)) := by
    refine Bijective.prodMap ⟨fun p q hpq => Subtype.ext ?_, fun p => ?_⟩ bijective_id
    · rw [← hP p, ← hP q, hpq]
    · exact ⟨⟨f p, mem_image_of_mem f p.2.1, mem_image_of_mem f p.2.2⟩,
        Subtype.ext (hf.injective (hP _))⟩
  refine ⟨⟨f y, ?_, ?_⟩, ⟨(hf.homeomorphImage _).symm.trans e⟩,
    fun p' => imageChart hf (c (P p')), fun p' => ?_, ?_⟩
  · rw [← image_sdiff_union hf.injective]
    exact mem_image_of_mem f hy
  · rw [← image_sdiff_union hf.injective,
      BordismB.image_connectedComponentIn_of_isEmbedding hf rfl]
  · have h1 := (hc (P p')).imageChart hf
    rwa [hP] at h1
  · have hset : {d' : ↥(f '' A ∩ f '' B) × ZMod 4 |
        cornerSet (imageChart hf (c (P d'.1))) d'.2 ⊆
          f '' connectedComponentIn (S \ (A ∪ B)) y} =
        Prod.map P id ⁻¹' {d : ↥(A ∩ B) × ZMod 4 |
          cornerSet (c d.1) d.2 ⊆ connectedComponentIn (S \ (A ∪ B)) y} := by
      ext d'
      rw [mem_ofPred_eq, cornerSet_imageChart, image_subset_image_iff hf.injective]
      rfl
    rw [hset, encard_preimage_of_bijective hPbij, hn]

variable {n : ℕ} {S b : Set X} {α β : Fin n → Circle → X}

/-- The image of a nice diagram under an embedding is nice. -/
theorem IsNiceDiagram.image (hf : IsEmbedding f) (h : IsNiceDiagram S α β b) :
    IsNiceDiagram (f '' S) (fun i => f ∘ α i) (fun i => f ∘ β i) (f '' b) := by
  intro y' hy' hd
  rw [circleSet_comp, circleSet_comp, ← image_sdiff_union hf.injective] at hy' hd ⊢
  obtain ⟨y, hy, rfl⟩ := hy'
  rw [← BordismB.image_connectedComponentIn_of_isEmbedding hf rfl] at hd ⊢
  rcases h y hy ((disjoint_image_iff hf.injective).1 hd) with h2 | h4
  · exact Or.inl (h2.image hf)
  · exact Or.inr (h4.image hf)

/-- A periodic domain of the image diagram, composed with the embedding, is a periodic domain of
the diagram. -/
theorem IsPeriodicDomain.comp (hf : IsEmbedding f) {A B : Set X} {φ : M → ℤ}
    (h : IsPeriodicDomain (f '' S) (f '' A) (f '' B) (f '' b) φ) :
    IsPeriodicDomain S A B b (φ ∘ f) := by
  refine ⟨fun x hx y hy => h.1 (f x) ?_ (f y) ?_, fun y hy => h.2.1 _ (mem_image_of_mem f hy),
    fun p hp c hc q hq => ?_⟩
  · rw [← image_sdiff_union hf.injective]
    exact mem_image_of_mem f hx
  · rw [← image_sdiff_union hf.injective,
      ← BordismB.image_connectedComponentIn_of_isEmbedding hf rfl]
    exact mem_image_of_mem f hy
  · exact h.2.2 (f p) ⟨mem_image_of_mem f hp.1, mem_image_of_mem f hp.2⟩ (imageChart hf c)
      (hc.imageChart hf) (fun j => f (q j)) fun j => by
        rw [cornerSet_imageChart]
        exact mem_image_of_mem f (hq j)

/-- The image of an admissible diagram under an embedding is admissible. -/
theorem IsAdmissibleDiagram.image (hf : IsEmbedding f) (h : IsAdmissibleDiagram S α β b) :
    IsAdmissibleDiagram (f '' S) (fun i => f ∘ α i) (fun i => f ∘ β i) (f '' b) := by
  intro φ hφ h0 y' hy'
  rw [circleSet_comp, circleSet_comp] at hφ h0 hy'
  rw [← image_sdiff_union hf.injective] at h0 hy'
  obtain ⟨y, hy, rfl⟩ := hy'
  exact h (φ ∘ f) (hφ.comp hf) (fun x hx => h0 (f x) (mem_image_of_mem f hx)) y hy

end Manifold3
