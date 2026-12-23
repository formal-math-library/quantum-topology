/-
Homeomorphisms of marked surfaces act on the skein algebra.
-/
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams

/-!
# Naturality of the skein algebra

A homeomorphism `h : S ≃ₜ T` carries the marked surface `(S, M)` to `(T, h '' M)`.  It carries
curve diagrams, resolutions of crossings and transverse pairs of diagrams to the same, so it
induces an isomorphism of the skein algebras that sends the class of a diagram `K` to the class
of `h '' K`.

* `MarkedSurface.IsResolution.image`, `MarkedSurface.Transverse.image`,
  `MarkedSurface.isCurveDiagram_image_iff`.
* `MarkedSurface.SkeinAlgebra.exists_ringEquiv_image`: the induced ring isomorphism.
-/

open Topology

namespace MarkedSurface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- A chart that carries the part of `K` in its source onto the part of `A` in its target,
composed with the inverse of a homeomorphism `h`, does the same for the image of `K` under `h`. -/
theorem image_image_inter_transOpenPartialHomeomorph (h : S ≃ₜ T)
    (e : OpenPartialHomeomorph S ℂ) {K : Set S} {A : Set ℂ}
    (hKe : e '' (K ∩ e.source) = A ∩ e.target) :
    (h.symm.transOpenPartialHomeomorph e) ''
        (h '' K ∩ (h.symm.transOpenPartialHomeomorph e).source) =
      A ∩ (h.symm.transOpenPartialHomeomorph e).target := by
  rw [image_inter_source_eq_iff] at hKe ⊢
  intro y hy
  have hy' : h.symm y ∈ e.source := hy
  change y ∈ h '' K ↔ e (h.symm y) ∈ A
  rw [← hKe _ hy']
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [h.symm_apply_apply]
  · intro hx
    exact ⟨h.symm y, hx, h.apply_symm_apply y⟩

/-- The part of the image of `A` under a homeomorphism `h` outside the source of a chart composed
with the inverse of `h` is the image of the part of `A` outside the source of the chart. -/
theorem image_diff_source_transOpenPartialHomeomorph (h : S ≃ₜ T)
    (e : OpenPartialHomeomorph S ℂ) (A : Set S) :
    h '' A \ (h.symm.transOpenPartialHomeomorph e).source = h '' (A \ e.source) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, fun hxe => hy ?_⟩, rfl⟩
    change h.symm (h x) ∈ e.source
    rwa [h.symm_apply_apply]
  · rintro ⟨x, ⟨hx, hxe⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, fun hy => hxe ?_⟩
    have hy' : h.symm (h x) ∈ e.source := hy
    rwa [h.symm_apply_apply] at hy'

/-- A homeomorphism carries the two resolutions of a diagram at a crossing to the two
resolutions of the image diagram at the image of the crossing. -/
theorem IsResolution.image (h : S ≃ₜ T) {M K K₁ K₂ : Set S} {p : S}
    (hK : IsResolution M K p K₁ K₂) :
    IsResolution (h '' M) (h '' K) (h p) (h '' K₁) (h '' K₂) := by
  obtain ⟨e, hp, hp0, hsq, hM, hKe, hK₁, hK₂, hd₁, hd₂⟩ := hK
  refine ⟨h.symm.transOpenPartialHomeomorph e, ?_, ?_, hsq, ?_,
    image_image_inter_transOpenPartialHomeomorph h e hKe,
    image_image_inter_transOpenPartialHomeomorph h e hK₁,
    image_image_inter_transOpenPartialHomeomorph h e hK₂, ?_, ?_⟩
  · change h.symm (h p) ∈ e.source
    rwa [h.symm_apply_apply]
  · change e (h.symm (h p)) = 0
    rwa [h.symm_apply_apply]
  · rintro y ⟨hy, m, hm, rfl⟩
    have hy' : h.symm (h m) ∈ e.source := hy
    change 1 < |(e (h.symm (h m))).re| + |(e (h.symm (h m))).im|
    rw [h.symm_apply_apply] at hy' ⊢
    exact hM m ⟨hy', hm⟩
  · rw [image_diff_source_transOpenPartialHomeomorph, image_diff_source_transOpenPartialHomeomorph,
      hd₁]
  · rw [image_diff_source_transOpenPartialHomeomorph, image_diff_source_transOpenPartialHomeomorph,
      hd₂]

/-- A homeomorphism carries subsets that meet transversally to subsets that meet
transversally. -/
theorem Transverse.image (h : S ≃ₜ T) {M K₁ K₂ : Set S} (hK : Transverse M K₁ K₂) :
    Transverse (h '' M) (h '' K₁) (h '' K₂) := by
  obtain ⟨h1, h2⟩ := hK
  have hmem : ∀ y ∈ h '' K₁ ∩ h '' K₂, ∃ x ∈ K₁ ∩ K₂, h x = y := by
    rintro y ⟨⟨x, hx, rfl⟩, x', hx', hxx'⟩
    exact ⟨x, ⟨hx, h.injective hxx' ▸ hx'⟩, rfl⟩
  refine ⟨fun y hy hyM => ?_, fun y hy hyM => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hmem y hy
    obtain ⟨e, hp, hp0, he₁, he₂⟩ := h1 x hx fun hm => hyM ⟨x, hm, rfl⟩
    refine ⟨h.symm.transOpenPartialHomeomorph e, ?_, ?_,
      image_image_inter_transOpenPartialHomeomorph h e he₁,
      image_image_inter_transOpenPartialHomeomorph h e he₂⟩
    · change h.symm (h x) ∈ e.source
      rwa [h.symm_apply_apply]
    · change e (h.symm (h x)) = 0
      rwa [h.symm_apply_apply]
  · obtain ⟨x, hx, rfl⟩ := hmem y hy
    have hxM : x ∈ M := by
      obtain ⟨m, hm, hmx⟩ := hyM
      rwa [← h.injective hmx]
    obtain ⟨U, hU, hKU⟩ := h2 x hx hxM
    refine ⟨h '' U, ?_, ?_⟩
    · rw [← h.map_nhds_eq]
      exact Filter.image_mem_map hU
    · rw [← Set.image_inter h.injective, ← Set.image_inter h.injective, hKU, Set.image_singleton]

/-- The image of a subset under a homeomorphism is a curve diagram exactly if the subset is
one. -/
theorem isCurveDiagram_image_iff (h : S ≃ₜ T) {M K : Set S} :
    IsCurveDiagram (h '' M) (h '' K) ↔ IsCurveDiagram M K := by
  refine ⟨fun hK => ?_, IsCurveDiagram.image h⟩
  have hs : ∀ A : Set S, h.symm '' (h '' A) = A := fun A => h.toEquiv.symm_image_image A
  have hK' := hK.image h.symm
  rwa [hs, hs] at hK'

/-- A homeomorphism `h` of `S` onto `T` induces a ring homomorphism from the skein algebra of
`(S, M)` to the skein algebra of `(T, h '' M)` that sends the class of each curve diagram `K` to
the class of `h '' K`. -/
theorem SkeinAlgebra.exists_ringHom_image (h : S ≃ₜ T) (M : Set S) :
    ∃ F : SkeinAlgebra M →+* SkeinAlgebra (h '' M),
      ∀ K : Set S, IsCurveDiagram M K →
        F (SkeinAlgebra.mk M K) = SkeinAlgebra.mk (h '' M) (h '' K) := by
  refine SkeinAlgebra.exists_lift (fun K => SkeinAlgebra.mk (h '' M) (h '' K)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro K K' hK hK' hiso
    exact SkeinAlgebra.mk_eq_of_ambientIsotopic (hK.image h) (hK'.image h) (hiso.image h)
  · intro K K₁ K₂ p hK hK₁ hK₂ hres
    exact SkeinAlgebra.mk_eq_add_of_isResolution (hK.image h) (hK₁.image h) (hK₂.image h)
      (hres.image h)
  · intro K K' hK hK' hrem
    have hrem' := hrem.image h
    rw [Set.image_empty] at hrem'
    exact SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval (hK.image h) (hK'.image h) hrem'
  · intro K K' p hK hK' hrem
    have hrem' := hrem.image h
    rw [Set.image_singleton] at hrem'
    exact SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval (hK.image h) (hK'.image h) hrem'
  · intro K hK hmon
    exact SkeinAlgebra.mk_eq_zero_of_hasMonogon (hK.image h) (hmon.image h)
  · intro K₁ K₂ hK₁ hK₂ hK htr
    have hK' := hK.image h
    rw [Set.image_union] at hK'
    change SkeinAlgebra.mk (h '' M) (h '' (K₁ ∪ K₂)) = _
    rw [Set.image_union]
    exact SkeinAlgebra.mk_union_of_transverse (hK₁.image h) (hK₂.image h) hK' (htr.image h)
  · rw [Set.image_empty, SkeinAlgebra.mk_empty]

/-- **Naturality of the skein algebra.**  A homeomorphism `h` of `S` onto `T` induces a ring
isomorphism from the skein algebra of `(S, M)` onto the skein algebra of `(T, h '' M)` that
sends the class of each subset `K` to the class of `h '' K`. -/
theorem SkeinAlgebra.exists_ringEquiv_image (h : S ≃ₜ T) (M : Set S) :
    ∃ φ : SkeinAlgebra M ≃+* SkeinAlgebra (h '' M),
      ∀ K : Set S, φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk (h '' M) (h '' K) := by
  have hM : h.symm '' (h '' M) = M := h.symm_image_image M
  obtain ⟨F, hF⟩ := SkeinAlgebra.exists_ringHom_image h M
  have hG : ∃ G : SkeinAlgebra (h '' M) →+* SkeinAlgebra M, ∀ K' : Set T,
      IsCurveDiagram (h '' M) K' →
        G (SkeinAlgebra.mk (h '' M) K') = SkeinAlgebra.mk M (h.symm '' K') := by
    have key := SkeinAlgebra.exists_ringHom_image h.symm (h '' M)
    rw [hM] at key
    exact key
  obtain ⟨G, hG⟩ := hG
  have hFG : F.comp G = RingHom.id _ := by
    refine SkeinAlgebra.ringHom_ext fun K' hK' => ?_
    have hK : IsCurveDiagram M (h.symm '' K') := by
      have := hK'.image h.symm
      rwa [hM] at this
    have hKK : h '' (h.symm '' K') = K' := h.image_symm_image K'
    rw [RingHom.comp_apply, hG K' hK', hF _ hK, hKK, RingHom.id_apply]
  have hGF : G.comp F = RingHom.id _ := by
    refine SkeinAlgebra.ringHom_ext fun K hK => ?_
    have hKK : h.symm '' (h '' K) = K := h.symm_image_image K
    rw [RingHom.comp_apply, hF K hK, hG _ (hK.image h), hKK, RingHom.id_apply]
  refine ⟨RingEquiv.ofRingHom F G hFG hGF, fun K => ?_⟩
  change F (SkeinAlgebra.mk M K) = _
  by_cases hK : IsCurveDiagram M K
  · exact hF K hK
  · have hK' : ¬ IsCurveDiagram (h '' M) (h '' K) := fun hc =>
      hK ((isCurveDiagram_image_iff h).1 hc)
    rw [SkeinAlgebra.mk_of_not_isCurveDiagram hK, SkeinAlgebra.mk_of_not_isCurveDiagram hK',
      map_zero]

end MarkedSurface

