import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Knot.Tie.ConnectedSum
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Lobachevsky
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifert
import Canon.Other.Proofs.Manifold.Hyperbolic.JSJVolume

/-!
# The simplicial volume of a hyperbolic knot

The complement of a hyperbolic knot needs no cutting, so its simplicial volume is its hyperbolic
volume in units of the regular ideal tetrahedron. A sum of one knot alone has the same complement.
-/

noncomputable section

namespace Canon

/-- A connected sum of one knot alone has the complement of that knot. -/
theorem Knot.IsConnectedSumList.nonempty_compl_homeomorph_singleton {P K : Knot}
    (h : IsConnectedSumList [P] K) :
    Nonempty (↥(P.1.sphereImage)ᶜ ≃ₜ ↥(K.1.sphereImage)ᶜ) := by
  cases h with
  | cons hU hK =>
    cases hU with
    | nil hU =>
      obtain ⟨f, -, hf⟩ := ((Knot.isConnectedSum_unknot hU P).isIsotopic hK
        (Link.isIsotopic_refl _) (Link.isIsotopic_refl _)).areAmbientIsotopic_sphereImage
      exact nonempty_compl_homeomorph_of_image f hf

end Canon

end
