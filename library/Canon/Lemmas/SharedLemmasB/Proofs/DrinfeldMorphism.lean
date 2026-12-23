import Canon.Bridge.Proofs.TensorCat.RibbonCategory

/-!
# The two definitions of the Drinfeld morphism and of a ribbon category agree

The lemmas on graph invariants use the morphism `Canon.drinfeldMorphism` from an object to its
double dual and the class `Canon.RibbonCategory`; the library otherwise has
`TensorCat.drinfeldMorphism` and the condition `TensorCat.IsRibbon` on an automorphism of the
identity functor. They agree in every braided category with duals.

## Main results

* `SharedLemmasB.drinfeldMorphism_eq`: the two morphisms are equal.
* `SharedLemmasB.exists_ribbonCategory_iff`: an automorphism of the identity functor is the twist of
  a ribbon structure in the one sense exactly when it is in the other.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace SharedLemmasB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The two definitions of the Drinfeld morphism give the same morphism. -/
theorem drinfeldMorphism_eq (X : C) : Canon.drinfeldMorphism X = drinfeldMorphism X :=
  rfl

/-- An automorphism of the identity functor is the twist of a structure of the class
`Canon.RibbonCategory` exactly when it is a ribbon structure. -/
theorem exists_ribbonCategory_iff (θ : 𝟭 C ≅ 𝟭 C) :
    (∃ _ : Canon.RibbonCategory C, otherTwist C = θ) ↔ IsRibbon θ := by
  refine ⟨?_, fun h => ⟨toOtherRibbonCategory θ h, Iso.ext (NatTrans.ext rfl)⟩⟩
  rintro ⟨_, rfl⟩
  exact isRibbon_otherTwist C

end SharedLemmasB
