import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Trivialised

/-!
# Isomorphisms between inverses of isomorphic 1-morphisms

* `FarTopology.Fusion.OppEnd.inverseIso`: inverses of isomorphic 1-morphisms are isomorphic.
* `FarTopology.Fusion.OppEnd.cancelComp`: a composite of inverses inverts the composite.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FarTopology.Fusion.OppEnd

variable {Q : Type u} [Bicategory.{w, v} Q] {a b c : Q}

/-- A left inverse of `x'` is isomorphic to a right inverse of a 1-morphism isomorphic to `x'`. -/
def inverseIso {x x' : a ⟶ b} {y y' : b ⟶ a} (P : x ≅ x') (κ : 𝟙 b ≅ y' ≫ x')
    (δ : 𝟙 a ≅ x ≫ y) : y ≅ y' :=
  (λ_ y).symm ≪≫ whiskerRightIso κ y ≪≫ α_ y' x' y ≪≫
    whiskerLeftIso y' (whiskerRightIso P.symm y ≪≫ δ.symm) ≪≫ ρ_ y'

/-- Two cancellations compose. -/
def cancelComp {x : a ⟶ b} {y : b ⟶ a} {x' : b ⟶ c} {y' : c ⟶ b} (δ : 𝟙 a ≅ x ≫ y)
    (δ' : 𝟙 b ≅ x' ≫ y') : 𝟙 a ≅ (x ≫ x') ≫ y' ≫ y :=
  δ ≪≫ whiskerLeftIso x ((λ_ y).symm ≪≫ whiskerRightIso δ' y ≪≫ α_ x' y' y) ≪≫
    (α_ x x' (y' ≫ y)).symm

section Trivialised

variable {o : Q} {x x' y y' : o ⟶ o} {ex : x ≅ 𝟙 o} {ex' : x' ≅ 𝟙 o} {ey : y ≅ 𝟙 o}
  {ey' : y' ≅ 𝟙 o}

/-- The isomorphism of inverses respects trivialisations. -/
theorem isTriv_inverseIso {P : x ≅ x'} {κ : 𝟙 o ≅ y' ≫ x'} {δ : 𝟙 o ≅ x ≫ y}
    (hP : IsTriv P.hom ex ex') (hκ : IsTriv κ.hom (Iso.refl _) (trivComp ey' ex'))
    (hδ : IsTriv δ.hom (Iso.refl _) (trivComp ex ey)) :
    IsTriv (inverseIso P κ δ).hom ey ey' :=
  IsTriv.leftUnitor_inv.comp (hκ.whiskerRight.comp (IsTriv.associator_hom.comp
    ((hP.inv.whiskerRight.comp hδ.inv).whiskerLeft.comp IsTriv.rightUnitor_hom)))

/-- The composite cancellation respects trivialisations. -/
theorem isTriv_cancelComp {δ : 𝟙 o ≅ x ≫ y} {δ' : 𝟙 o ≅ x' ≫ y'}
    (hδ : IsTriv δ.hom (Iso.refl _) (trivComp ex ey))
    (hδ' : IsTriv δ'.hom (Iso.refl _) (trivComp ex' ey')) :
    IsTriv (cancelComp δ δ').hom (Iso.refl _) (trivComp (trivComp ex ex') (trivComp ey' ey)) :=
  hδ.comp ((IsTriv.leftUnitor_inv.comp (hδ'.whiskerRight.comp
    IsTriv.associator_hom)).whiskerLeft.comp IsTriv.associator_inv)

end Trivialised

end FarTopology.Fusion.OppEnd
