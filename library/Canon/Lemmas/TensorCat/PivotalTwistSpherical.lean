/-
A pivotal structure on a braided category is the pivotal structure of its twist.
-/
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.TwistPivotal
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.TwistPivotalTrace

/-!
# The pivotal structure of the twist of a pivotal structure

On a braided monoidal category with duals, a pivotal structure `ψ` has the twist
`θ = u⁻¹ ∘ ψ`, with `u` the Drinfeld morphism, and a twist `θ` has the pivotal structure
`u ∘ θ`.

* `TensorCat.pivotalCategory_ext`: two pivotal structures with the same isomorphisms are equal.
* `TensorCat.twistPivotal_pivotalTwist`: a pivotal structure is the pivotal structure of its
  twist.
* `TensorCat.isSpherical_of_isRibbon_pivotalTwist`: a pivotal structure whose twist is a ribbon
  structure is spherical.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two pivotal structures with the same pivotal isomorphisms are equal. -/
theorem pivotalCategory_ext {P P' : PivotalCategoryB C}
    (h : ∀ X : C, @PivotalCategoryB.pivotalIso C _ _ _ P X =
      @PivotalCategoryB.pivotalIso C _ _ _ P' X) : P = P' := by
  cases P with
  | mk p n t =>
    cases P' with
    | mk p' n' t' =>
      have hp : p = p' := funext h
      subst hp
      rfl

variable [BraidedCategory C]

/-- A pivotal structure on a braided category is the pivotal structure of its twist. -/
theorem twistPivotal_pivotalTwist [P : PivotalCategoryB C] :
    twistPivotal (pivotalTwist C pivotalIso pivotalIso_naturality) (isTwist_pivotalTwist C) = P :=
      by
  refine pivotalCategory_ext fun X => ?_
  ext
  change (pivotalTwist C pivotalIso pivotalIso_naturality).hom.app X ≫ drinfeldMorphism X = _
  simp [pivotalTwist]

/-- A pivotal structure on a braided category whose twist is a ribbon structure is
spherical. -/
theorem isSpherical_of_isRibbon_pivotalTwist [PivotalCategoryB C]
    (h : IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality)) : IsSpherical C := by
  have h1 := isSpherical_twistPivotal h
  rwa [twistPivotal_pivotalTwist] at h1

end TensorCat
