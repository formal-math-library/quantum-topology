import Canon.Other.Proofs.Manifold.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Extension

/-!
# Uniqueness of Dehn filling

A Dehn filling depends up to homeomorphism on the slopes only: two gluings which send the meridians
to isotopic curves differ by a homeomorphism of the boundary torus that extends over the solid
torus.
-/

noncomputable section

open Set Topology

namespace Canon

open SolidTorus

variable {ι M N N' : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace N'] {e : ι → Torus → M} {s : ι → Slope} {j : M → N} {h : ι → SolidTorus → N}
  {j' : M → N'} {h' : ι → SolidTorus → N'}

/-- Two homeomorphisms of the torus that carry the meridian to curves of one slope differ by a
homeomorphism of the torus which extends over the solid torus, preserving the core. -/
theorem exists_extension_of_isRepresentedBy_core {σ : Slope} {φ φ' : Torus ≃ₜ Torus}
    (hC : σ.IsRepresentedBy (φ '' meridian)) (hC' : σ.IsRepresentedBy (φ' '' meridian)) :
    ∃ Ψ : SolidTorus ≃ₜ SolidTorus, (∀ t, Ψ (boundaryMap t) = boundaryMap (φ'.symm (φ t))) ∧
      Ψ '' range core = range core := by
  obtain ⟨_, hs⟩ := hC
  obtain ⟨_, hs'⟩ := hC'
  obtain ⟨k, hk, (hkC : k '' (φ '' meridian) = φ' '' meridian)⟩ :=
    (Quotient.exact (hs.trans hs'.symm) :
      AreAmbientIsotopic (φ '' meridian) (φ' '' meridian))
  let β : Torus ≃ₜ Torus := (φ.trans k).trans φ'.symm
  have hβ : ∀ p, (β p).1 = 1 ↔ p.1 = 1 := fun p => by
    show φ'.symm (k (φ p)) ∈ meridian ↔ p ∈ meridian
    rw [← φ'.injective.mem_set_image, φ'.apply_symm_apply, ← hkC, k.injective.mem_set_image,
      φ.injective.mem_set_image]
  obtain ⟨B, hB, hBc⟩ := exists_extension_of_meridian_core hβ
  let γ : Torus ≃ₜ Torus := (φ'.trans k.symm).trans φ'.symm
  have hγ : AreIsotopic (Homeomorph.refl Torus) γ := by
    have := ((AreIsotopic.refl φ').trans_congr hk.symm_congr).trans_congr
      (AreIsotopic.refl φ'.symm)
    rwa [show (φ'.trans (Homeomorph.refl Torus).symm).trans φ'.symm = Homeomorph.refl Torus from
      Homeomorph.ext φ'.symm_apply_apply] at this
  obtain ⟨Γ, hΓ, hΓc⟩ := exists_extension_of_areIsotopic_core hγ
  refine ⟨B.trans Γ, fun t => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hB, hΓ]
    simp [β, γ]
  · rw [show ⇑(B.trans Γ) = Γ ∘ B from rfl, image_comp, hBc, ← range_comp]
    exact congrArg range (funext hΓc)

/-- Two homeomorphisms of the torus that carry the meridian to curves of one slope differ by a
homeomorphism of the torus which extends over the solid torus. -/
theorem exists_extension_of_isRepresentedBy {σ : Slope} {φ φ' : Torus ≃ₜ Torus}
    (hC : σ.IsRepresentedBy (φ '' meridian)) (hC' : σ.IsRepresentedBy (φ' '' meridian)) :
    ∃ Ψ : SolidTorus ≃ₜ SolidTorus, ∀ t, Ψ (boundaryMap t) = boundaryMap (φ'.symm (φ t)) :=
  let ⟨Ψ, hΨ, _⟩ := exists_extension_of_isRepresentedBy_core hC hC'
  ⟨Ψ, hΨ⟩

namespace IsDehnFillingBy

/-- The boundary of the `i`-th solid torus is glued by a homeomorphism of the torus. -/
theorem exists_gluingMap (hf : IsDehnFillingBy e s j h) (i : ι) :
    ∃ φ : Torus ≃ₜ Torus, ∀ t, j (e i (φ t)) = h i (boundaryMap t) := by
  have hje : IsEmbedding (j ∘ e i) := hf.isClosedEmbedding.isEmbedding.comp (hf.isEmbedding i)
  have hhb : IsEmbedding (h i ∘ boundaryMap) :=
    (hf.isClosedEmbedding_solidTorus i).isEmbedding.comp
      (continuous_boundaryMap.isClosedEmbedding boundaryMap_injective).isEmbedding
  have hrange : range (h i ∘ boundaryMap) = range (j ∘ e i) := by
    rw [range_comp, range_comp, hf.image_torus i]
    rfl
  refine ⟨(hhb.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans hje.toHomeomorph.symm,
    fun t => ?_⟩
  exact congrArg Subtype.val (hje.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr hrange (hhb.toHomeomorph t)))

/-- The image of the meridian under the gluing map has the slope of the filling. -/
theorem isRepresentedBy_gluingMap (hf : IsDehnFillingBy e s j h) (i : ι) {φ : Torus ≃ₜ Torus}
    (hφ : ∀ t, j (e i (φ t)) = h i (boundaryMap t)) :
    (s i).IsRepresentedBy (φ '' meridian) := by
  convert hf.meridian_slope i using 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (hφ t).symm⟩
  · rintro ⟨t, ht, htx⟩
    exact ⟨t, ht, (hf.isEmbedding i).injective
      (hf.isClosedEmbedding.injective ((hφ t).trans htx))⟩

omit [TopologicalSpace N'] in
/-- If the extensions of the changes of gluing are given, gluing them to the identity of the
manifold is well defined. -/
theorem apply_extension_eq (hf : IsDehnFillingBy e s j h) {i : ι} {φ φ' : Torus ≃ₜ Torus}
    {Ψ : SolidTorus ≃ₜ SolidTorus} (hφ : ∀ t, j (e i (φ t)) = h i (boundaryMap t))
    (hφ' : ∀ t, j' (e i (φ' t)) = h' i (boundaryMap t))
    (hΨ : ∀ t, Ψ (boundaryMap t) = boundaryMap (φ'.symm (φ t))) {p : SolidTorus} {a : M}
    (hpa : h i p = j a) : h' i (Ψ p) = j' a := by
  have hm : h i p ∈ h i '' SolidTorus.boundary :=
    hf.inter_eq i ▸ ⟨⟨a, hpa.symm⟩, mem_range_self p⟩
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hm
  obtain rfl := (hf.isClosedEmbedding_solidTorus i).injective ht
  obtain rfl : e i (φ t) = a := hf.isClosedEmbedding.injective ((hφ t).trans hpa)
  rw [hΨ, ← hφ', φ'.apply_symm_apply]

/-- Continuous maps of the manifold and of the solid tori which agree on the tori glue to a map
of the filling. -/
theorem exists_map_of_continuous (hf : IsDehnFillingBy e s j h) (hj' : Continuous j')
    (hh' : ∀ i, Continuous (h' i))
    (Ψ : ι → SolidTorus ≃ₜ SolidTorus) (hc : ∀ i p a, h i p = j a → h' i (Ψ i p) = j' a) :
    ∃ F : C(N, N'), (∀ a, F (j a) = j' a) ∧ ∀ i p, F (h i p) = h' i (Ψ i p) := by
  have hcov : ∀ x, (∃ a, j a = x) ∨ ∃ i p, h i p = x := fun x => by
    simpa using (hf.union_eq_univ ▸ mem_univ x : x ∈ range j ∪ ⋃ i, range (h i))
  have hx : ∀ x, ∃ y, (∀ a, j a = x → y = j' a) ∧ ∀ i p, h i p = x → y = h' i (Ψ i p) := by
    intro x
    rcases hcov x with ⟨a, rfl⟩ | ⟨i, p, rfl⟩
    · exact ⟨j' a, fun b hb => by rw [hf.isClosedEmbedding.injective hb],
        fun i p hp => (hc i p a hp).symm⟩
    · refine ⟨h' i (Ψ i p), fun b hb => hc i p b hb.symm, fun k q hq => ?_⟩
      obtain rfl : k = i := by
        by_contra hki
        exact disjoint_left.1 (hf.disjoint hki) ⟨q, hq⟩ ⟨p, rfl⟩
      rw [(hf.isClosedEmbedding_solidTorus k).injective hq]
  choose F hFj hFh using hx
  refine ⟨⟨F, continuous_iff_isClosed.2 fun K hK => ?_⟩, fun a => hFj _ a rfl,
    fun i p => hFh _ i p rfl⟩
  have heq : F ⁻¹' K = j '' (j' ⁻¹' K) ∪ ⋃ i, h i '' ((h' i ∘ Ψ i) ⁻¹' K) := by
    ext x
    simp only [mem_preimage, mem_union, mem_image, mem_iUnion, Function.comp_apply]
    constructor
    · intro hx
      rcases hcov x with ⟨a, rfl⟩ | ⟨i, p, rfl⟩
      · exact .inl ⟨a, hFj _ a rfl ▸ hx, rfl⟩
      · exact .inr ⟨i, p, hFh _ i p rfl ▸ hx, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨i, p, hp, rfl⟩)
      · rwa [hFj _ a rfl]
      · rwa [hFh _ i p rfl]
  rw [heq]
  refine (hf.isClosedEmbedding.isClosedMap _ (hK.preimage hj')).union
    (isClosed_iUnion_of_finite fun i => ?_)
  exact (hf.isClosedEmbedding_solidTorus i).isClosedMap _
    (hK.preimage ((hh' i).comp (Ψ i).continuous))

/-- Maps of the solid tori which agree with the identity of the manifold on the tori glue to a
map of the fillings. -/
theorem exists_map (hf : IsDehnFillingBy e s j h) (hf' : IsDehnFillingBy e s j' h')
    (Ψ : ι → SolidTorus ≃ₜ SolidTorus) (hc : ∀ i p a, h i p = j a → h' i (Ψ i p) = j' a) :
    ∃ F : C(N, N'), (∀ a, F (j a) = j' a) ∧ ∀ i p, F (h i p) = h' i (Ψ i p) :=
  hf.exists_map_of_continuous hf'.isClosedEmbedding.continuous
    (fun i => (hf'.isClosedEmbedding_solidTorus i).continuous) Ψ hc

/-- Two fillings along the same slopes are homeomorphic by a map which is the identity on the
manifold and carries the cores of the solid tori to the cores. -/
theorem exists_homeomorph_cores (hf : IsDehnFillingBy e s j h)
    (hf' : IsDehnFillingBy e s j' h') :
    ∃ F : N ≃ₜ N', (∀ a, F (j a) = j' a) ∧ ∀ i, F '' tubeCore (h i) = tubeCore (h' i) := by
  choose φ hφ using hf.exists_gluingMap
  choose φ' hφ' using hf'.exists_gluingMap
  choose Ψ hΨ hΨc using fun i => exists_extension_of_isRepresentedBy_core
    (hf.isRepresentedBy_gluingMap i (hφ i)) (hf'.isRepresentedBy_gluingMap i (hφ' i))
  have hΨ' : ∀ i t, (Ψ i).symm (boundaryMap t) = boundaryMap ((φ i).symm (φ' i t)) := fun i t => by
    rw [Homeomorph.symm_apply_eq, hΨ, (φ i).apply_symm_apply, (φ' i).symm_apply_apply]
  obtain ⟨F, hFj, hFh⟩ := hf.exists_map hf' Ψ
    fun i _ _ hpa => hf.apply_extension_eq (hφ i) (hφ' i) (hΨ i) hpa
  obtain ⟨G, hGj, hGh⟩ := hf'.exists_map hf (fun i => (Ψ i).symm)
    fun i _ _ hpa => hf'.apply_extension_eq (hφ' i) (hφ i) (hΨ' i) hpa
  refine ⟨{
    toFun := F
    invFun := G
    left_inv := fun x => ?_
    right_inv := fun y => ?_
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }, hFj, fun i => ?_⟩
  · rcases (hf.union_eq_univ ▸ mem_univ x : x ∈ range j ∪ ⋃ i, range (h i)) with ⟨a, rfl⟩ | hx
    · rw [hFj, hGj]
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
      rw [hFh, hGh, Homeomorph.symm_apply_apply]
  · rcases (hf'.union_eq_univ ▸ mem_univ y : y ∈ range j' ∪ ⋃ i, range (h' i)) with ⟨a, rfl⟩ | hy
    · rw [hGj, hFj]
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
      rw [hGh, hFh, Homeomorph.apply_symm_apply]
  · show F '' tubeCore (h i) = _
    rw [tubeCore, tubeCore, range_comp, range_comp, ← image_comp,
      show ⇑F ∘ h i = h' i ∘ Ψ i from funext (hFh i), image_comp, hΨc]

/-- Two fillings along the same slopes are homeomorphic by a map which is the identity on the
manifold. -/
theorem exists_homeomorph (hf : IsDehnFillingBy e s j h) (hf' : IsDehnFillingBy e s j' h') :
    ∃ F : N ≃ₜ N', ∀ a, F (j a) = j' a :=
  let ⟨F, hF, _⟩ := hf.exists_homeomorph_cores hf'
  ⟨F, hF⟩

end IsDehnFillingBy

/-- A Dehn filling is determined up to homeomorphism by the slopes. -/
theorem IsDehnFilling.nonempty_homeomorph (hN : IsDehnFilling e s N)
    (hN' : IsDehnFilling e s N') : Nonempty (N ≃ₜ N') := by
  obtain ⟨j, h, hf⟩ := hN
  obtain ⟨j', h', hf'⟩ := hN'
  obtain ⟨F, -⟩ := hf.exists_homeomorph hf'
  exact ⟨F⟩

end Canon

end
