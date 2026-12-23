import Canon.Other.Proofs.Manifold.DehnFilling
import Canon.Other.Proofs.Lemmas.Knot.Tube.BoundarySlopeTransport
import Canon.Other.Proofs.Lemmas.Manifold.Slope

/-!
# Fillings under homeomorphisms of the pieces

A homeomorphism of the manifold that carries each parametrised torus to another one, up to a
homeomorphism of the torus, carries a filling to a filling along the image slopes.

## Main results

* `Canon.Slope.IsRepresentedBy.map_ofCoprime`: the action of a torus homeomorphism on slopes.
* `Canon.IsDehnFilling.transfer`: the transfer of a filling.
-/

noncomputable section

open Set Topology

namespace Canon

/-- A homeomorphism of the torus that carries one linear curve onto another carries the curves
of the first slope to curves of the second. -/
theorem Slope.IsRepresentedBy.map_ofCoprime (g : Torus ≃ₜ Torus) {p q p' q' : ℤ}
    {h : IsCoprime p q} {h' : IsCoprime p' q'} {C : Set Torus}
    (hg : g '' range (torusCurve p q) = range (torusCurve p' q'))
    (hC : (Slope.ofCoprime p q h).IsRepresentedBy C) :
    (Slope.ofCoprime p' q' h').IsRepresentedBy (g '' C) := by
  obtain ⟨⟨c, hc, rfl, hn⟩, e⟩ := hC
  obtain ⟨k, hk, hkC⟩ := (Quotient.exact e :
    AreAmbientIsotopic (range c) (range (torusCurve p q)))
  refine ⟨⟨(g : C(Torus, Torus)).comp c, g.isEmbedding.comp hc, range_comp g c, fun hn' => hn ?_⟩,
    Quotient.sound ⟨(g.symm.trans k).trans g, ?_, ?_⟩⟩
  · have := hn'.comp_right (g.symm : C(Torus, Torus))
    rwa [show (g.symm : C(Torus, Torus)).comp ((g : C(Torus, Torus)).comp c) = c from
      ContinuousMap.ext fun z => g.symm_apply_apply _] at this
  · have := ((AreIsotopic.refl g.symm).trans_congr hk).trans_congr (AreIsotopic.refl g)
    rwa [show (g.symm.trans (Homeomorph.refl Torus)).trans g = Homeomorph.refl Torus from
      Homeomorph.ext g.apply_symm_apply] at this
  · show (g.symm.trans k).trans g '' (g '' range c) = range (torusCurve p' q')
    have hkC' : k '' range c = range (torusCurve p q) := hkC
    rw [← hg, ← hkC', image_image, image_image]
    exact image_congr fun x _ => by simp

/-- A filling of `M` is a filling of any homeomorphic `M'`, along the images of the slopes. -/
theorem IsDehnFilling.transfer {ι M M' N : Type*} [Finite ι] [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace N] {e : ι → Torus → M} {e' : ι → Torus → M'}
    {s s' : ι → Slope} (hN : IsDehnFilling e s N) (Φ : M ≃ₜ M') (g : ι → Torus ≃ₜ Torus)
    (hΦ : ∀ i t, Φ (e i t) = e' i (g i t))
    (hs : ∀ i C, (s i).IsRepresentedBy C → (s' i).IsRepresentedBy (g i '' C)) :
    IsDehnFilling e' s' N := by
  obtain ⟨j, h, hf⟩ := hN
  have he : ∀ i, e' i = Φ ∘ e i ∘ (g i).symm := fun i => funext fun t => by simp [hΦ]
  refine ⟨j ∘ Φ.symm, h,
    { isEmbedding := fun i => he i ▸
        Φ.isEmbedding.comp ((hf.isEmbedding i).comp (g i).symm.isEmbedding)
      isClosedEmbedding := hf.isClosedEmbedding.comp Φ.symm.isClosedEmbedding
      isClosedEmbedding_solidTorus := hf.isClosedEmbedding_solidTorus
      disjoint := hf.disjoint
      union_eq_univ := by rw [Φ.symm.surjective.range_comp]; exact hf.union_eq_univ
      inter_eq := fun i => by rw [Φ.symm.surjective.range_comp]; exact hf.inter_eq i
      image_torus := fun i => ?_
      meridian_slope := fun i => ?_ }⟩
  · rw [← range_comp, he i, show (j ∘ Φ.symm) ∘ Φ ∘ e i ∘ (g i).symm = j ∘ e i ∘ (g i).symm from
      funext fun t => by simp, ← Function.comp_assoc, (g i).symm.surjective.range_comp, range_comp,
      hf.image_torus]
  · convert hs i _ (hf.meridian_slope i) using 1
    rw [he i, (g i).image_eq_preimage_symm]
    ext t
    simp

/-- A filling of nothing is a copy of the manifold. -/
theorem isDehnFilling_of_isEmpty {ι M N : Type*} [Finite ι] [IsEmpty ι] [TopologicalSpace M]
    [TopologicalSpace N] {e : ι → Torus → M} {s : ι → Slope} :
    IsDehnFilling e s N ↔ Nonempty (M ≃ₜ N) := by
  constructor
  · rintro ⟨j, h, hf⟩
    refine ⟨hf.isClosedEmbedding.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr ?_).trans
      (Homeomorph.Set.univ N))⟩
    simpa [iUnion_of_empty] using hf.union_eq_univ
  · rintro ⟨φ⟩
    exact ⟨φ, isEmptyElim,
      { isEmbedding := isEmptyElim
        isClosedEmbedding := φ.isClosedEmbedding
        isClosedEmbedding_solidTorus := isEmptyElim
        disjoint := fun i => isEmptyElim i
        union_eq_univ := by simp [φ.surjective.range_eq]
        inter_eq := isEmptyElim
        image_torus := isEmptyElim
        meridian_slope := isEmptyElim }⟩

end Canon
