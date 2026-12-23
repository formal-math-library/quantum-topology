import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Presentation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The group of a link in the sphere from a diagram

The group of a link in the three-sphere is the Wirtinger group of each diagram that represents
it: an isotopy carries the complement onto that of a link that projects to the diagram, and the
point at infinity does not change the group.

## Main results

* `Canon.LinkDiagram.Represents.nonempty_wirtingerGroup_mulEquiv`

## See more

* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Chapter VI.
-/

noncomputable section

open Set

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- The group of a represented link is the Wirtinger group of the diagram. -/
theorem Represents.nonempty_wirtingerGroup_mulEquiv (hD : D.Represents L)
    (x : ↥(L.sphereImage)ᶜ) :
    Nonempty (knotGroup L.sphereImage x ≃* D.WirtingerGroup) := by
  obtain ⟨L', hiso, hproj⟩ := hD
  obtain ⟨V⟩ := hproj.nonempty_visits
  obtain ⟨x₀, hx₀⟩ := L'.isPathConnected_upperRegion.nonempty
  obtain ⟨e₀⟩ := V.nonempty_mulEquiv_wirtingerGroup hx₀
  let e₁ := (MulEquiv.ofBijective _ (L'.bijective_map_complementMap x₀)).symm.trans e₀
  obtain ⟨h, -, himage⟩ := hiso.areAmbientIsotopic_sphereImage
  let φ : ↥(L.sphereImage)ᶜ ≃ₜ ↥(L'.sphereImage)ᶜ :=
    (h.image _).trans (Homeomorph.setCongr
      (show h '' (L.sphereImage)ᶜ = (L'.sphereImage)ᶜ by rw [image_compl_eq h.bijective, himage]))
  have : PathConnectedSpace ↥(L'.sphereImage)ᶜ := L'.pathConnectedSpace_compl_sphereImage
  exact ⟨((MulEquiv.ofBijective (FundamentalGroup.map ⟨φ, φ.continuous⟩ x)
    (show Function.Bijective (FundamentalGroup.map ⟨φ, φ.continuous⟩ x) from
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv φ.toHomotopyEquiv).fullyFaithfulFunctor
        |>.map_bijective _ _)).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (φ x) (L'.complementMap x₀))).trans
        e₁⟩

end Canon.LinkDiagram
