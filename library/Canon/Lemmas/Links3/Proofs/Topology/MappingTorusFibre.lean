import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Lemmas.Topology.MappingTorus.Fibre

/-!
# Fibres of mapping tori

Some proofs present a space `M` as the mapping torus of a homeomorphism `φ` of `X` by a map
`q : X × ℝ → M`, and use the homeomorphism `Manifold3.MappingTorusFibre.homeomorph` from `X` onto
the set of the points `q (x, 0)`.  These sets are the official fibres of `M`.

## Main results

* `Published3.Links.MappingTorusFibre.isFibre_range`: the image of the homeomorphism is a fibre.
* `Published3.Links.MappingTorusFibre.exists_eq_of_isFibre`: every fibre is such an image.
-/

open Set MappingTorusB

namespace Published3.Links.MappingTorusFibre

variable {M : Type*} [TopologicalSpace M]

/-- **Fibre of a mapping torus.**  The homeomorphism that the proofs use maps `X` onto a fibre in the
official sense. -/
theorem isFibre_range {X : Type*} [TopologicalSpace X] {φ : X ≃ₜ X} {q : X × ℝ → M}
    (h : IsPresentation φ q) :
    MappingTorus.IsFibre (range fun x => (Manifold3.MappingTorusFibre.homeomorph h x : M)) :=
  h.isFibre

/-- Every official fibre `S` is the image of the homeomorphism that the proofs use, for a
presentation as the mapping torus of a homeomorphism of `S`. -/
theorem exists_eq_of_isFibre {S : Set M} (hS : MappingTorus.IsFibre S) :
    ∃ (φ : S ≃ₜ S) (q : S × ℝ → M) (h : IsPresentation φ q),
      ∀ x, (Manifold3.MappingTorusFibre.homeomorph h x : M) = x :=
  let ⟨φ, q, h, hq⟩ := MappingTorus.isFibre_iff.1 hS
  ⟨φ, q, h, hq⟩

end Published3.Links.MappingTorusFibre
