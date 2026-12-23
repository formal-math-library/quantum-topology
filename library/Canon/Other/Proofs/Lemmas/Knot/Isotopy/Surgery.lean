import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# Surgery along ambient isotopic knots

A filling of a space is a filling of any homeomorphic one along the carried tori. An ambient
isotopy carries orientation-preserving Seifert-framed tubes to such tubes, so surgery with a given
coefficient depends on a knot only up to ambient isotopy.

## Main results

* `Canon.IsDehnFillingBy.homeomorph_comp`
* `Canon.IsRationalSurgery.of_areAmbientIsotopic`
-/

noncomputable section

open Set Topology

namespace Canon

/-- A filling of a space is one of a homeomorphic space along the carried tori. -/
theorem IsDehnFillingBy.homeomorph_comp {ι M M' N : Type*} [Finite ι] [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace N] {e : ι → Torus → M} {s : ι → Slope} {j : M → N}
    {h : ι → SolidTorus → N} (H : IsDehnFillingBy e s j h) (φ : M ≃ₜ M') :
    IsDehnFillingBy (fun i => φ ∘ e i) s (j ∘ φ.symm) h where
  isEmbedding i := φ.isEmbedding.comp (H.isEmbedding i)
  isClosedEmbedding := H.isClosedEmbedding.comp φ.symm.isClosedEmbedding
  isClosedEmbedding_solidTorus := H.isClosedEmbedding_solidTorus
  disjoint := H.disjoint
  union_eq_univ := by rw [φ.symm.surjective.range_comp]; exact H.union_eq_univ
  inter_eq i := by rw [φ.symm.surjective.range_comp]; exact H.inter_eq i
  image_torus i := by
    rw [range_comp φ (e i), image_comp j φ.symm, ← image_comp φ.symm φ,
      φ.symm_comp_self, image_id]
    exact H.image_torus i
  meridian_slope i := by
    rw [show (j ∘ φ.symm) ∘ φ ∘ e i = j ∘ e i from
      funext fun t => congrArg j (φ.symm_apply_apply _)]
    exact H.meridian_slope i

/-- Surgery with a given coefficient depends on a knot only up to ambient isotopy. -/
theorem IsRationalSurgery.of_areAmbientIsotopic {K K' : Set SphereThree} {r : OnePoint ℚ}
    {N : Type*} [TopologicalSpace N] (hN : IsRationalSurgery K r N)
    (hK : AreAmbientIsotopic K K') : IsRationalSurgery K' r N := by
  obtain ⟨g, hg, rfl⟩ := hK
  obtain ⟨τ, hτ, hs, rfl, hfam, j, h, hd⟩ := hN
  refine ⟨g ∘ τ, hτ.homeomorph_comp hg.isOrientationPreservingEmbedding, hs.homeomorph_comp g,
    tubeCore_homeomorph_comp τ g, ((hfam.isTube ()).homeomorph_comp g).isTubeFamily,
    j ∘ (knotExteriorHomeomorph g τ).symm, h, ?_⟩
  exact hd.homeomorph_comp (knotExteriorHomeomorph g τ)

end Canon
