import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.Bicategory.BraidSquares
import Canon.Lemmas.Bicategory.OverInverse
import Canon.Lemmas.Bicategory.OverTensor

/-!
# The hexagons of a central homomorphism as cells over cells

For a central homomorphism `K : Z ⟶ Z(C)` the comparisons `u` are squares under which the
half-braidings lie over the braidings of `Z`, and the two hexagon laws say that the monoidality
cell and the hexagonator of the centre lie over the two hexagonators of `Z`.

## Main definitions

* `FarTopology.Fusion.Descent.outerRight`, `outerLeft`: the squares of the braidings with a
  product.
* `FarTopology.Fusion.Descent.braidLeft`, `braidRight`: the tensored squares.

## Main results

* `FarTopology.Fusion.Descent.overCell_hexR`, `overCell_hexS`: the hexagon laws.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open HigherFusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

noncomputable section

namespace FarTopology.Fusion.Descent

/-- A law between pastings of three squares with the composition comparisons is a law of cells
over cells. -/
theorem overCell_of_legsComm₃ {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {F : A ⥤ᵖ D} {z₀ z₁ z₂ z₁' z₂' z₃ : D} {X₀ X₁ X₂ X₁' X₂' X₃ : A}
    {e₀ : z₀ ⟶ F.obj X₀} {e₁ : z₁ ⟶ F.obj X₁} {e₂ : z₂ ⟶ F.obj X₂} {e₁' : z₁' ⟶ F.obj X₁'}
    {e₂' : z₂' ⟶ F.obj X₂'} {e₃ : z₃ ⟶ F.obj X₃}
    {u₁ : z₀ ⟶ z₁} {u₂ : z₁ ⟶ z₂} {u₃ : z₂ ⟶ z₃} {v₁ : z₀ ⟶ z₁'} {v₂ : z₁' ⟶ z₂'}
    {v₃ : z₂' ⟶ z₃} {p₁ : X₀ ⟶ X₁} {p₂ : X₁ ⟶ X₂} {p₃ : X₂ ⟶ X₃} {q₁ : X₀ ⟶ X₁'}
    {q₂ : X₁' ⟶ X₂'} {q₃ : X₂' ⟶ X₃}
    {a₁ : u₁ ≫ e₁ ≅ e₀ ≫ F.map p₁} {a₂ : u₂ ≫ e₂ ≅ e₁ ≫ F.map p₂}
    {a₃ : u₃ ≫ e₃ ≅ e₂ ≫ F.map p₃} {b₁ : v₁ ≫ e₁' ≅ e₀ ≫ F.map q₁}
    {b₂ : v₂ ≫ e₂' ≅ e₁' ≫ F.map q₂} {b₃ : v₃ ≫ e₃ ≅ e₂' ≫ F.map q₃}
    {R : u₁ ≫ u₂ ≫ u₃ ≅ v₁ ≫ v₂ ≫ v₃} {T : p₁ ≫ p₂ ≫ p₃ ≅ q₁ ≫ q₂ ≫ q₃}
    (h : LegsComm (Bicategory.sqVPaste a₁ (Bicategory.sqVPaste a₂ a₃))
      (Bicategory.sqVPaste b₁ (Bicategory.sqVPaste b₂ b₃)) R.hom
      ((F.mapComp₃ p₁ p₂ p₃).symm ≪≫ F.map₂Iso T ≪≫ F.mapComp₃ q₁ q₂ q₃).hom) :
    F.OverCell (F.compOver a₁ (F.compOver a₂ a₃)) (F.compOver b₁ (F.compOver b₂ b₃))
      R.hom T.hom := by
  have la := ((LegsComm.refl a₁).sqVPaste
    (Pseudofunctor.OverCell.compOver_legsComm a₂ a₃)).comp
    (Pseudofunctor.OverCell.compOver_legsComm a₁ (F.compOver a₂ a₃))
  have lb := ((LegsComm.refl b₁).sqVPaste
    (Pseudofunctor.OverCell.compOver_legsComm b₂ b₃)).comp
    (Pseudofunctor.OverCell.compOver_legsComm b₁ (F.compOver b₂ b₃))
  have h' := ((LegsComm.inv (Iso.refl _)
    ((whiskerLeftIso (F.map p₁) (F.mapComp p₂ p₃).symm) ≪≫ (F.mapComp p₁ (p₂ ≫ p₃)).symm)
    (la.of_eq (by simp) (by simp))).comp h).comp lb
  exact h'.of_eq (by simp) (by simp [Pseudofunctor.mapComp₃])

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br C)

/-- The cells of the monoidal homomorphism under a central homomorphism. -/
abbrev hom : MonoidalHomomorphismData MZ.tensorUnit C.tensorUnit :=
  K.toMonoidalHomomorphism.toMonoidalHomomorphismData

variable (x y z : Z)

/-- The square of the half-braiding of `x` at a product, over the braiding with the product. -/
def outerRight : (K.halfBraiding x).app (C.tensorObj (K.obj y) (K.obj z)) ≫ (hom K).χLeft y z x ≅
    (hom K).χRight x y z ≫ K.map (Br.braiding.bApp x (MZ.tensorObj y z)) :=
  pasteNat ((K.halfBraiding x).squares ((hom K).χApp y z)).symm (K.u x (MZ.tensorObj y z))

/-- The square of the composite half-braiding of a product at `x`, over the braiding of the
product with `x`. -/
def outerLeft : tensorFamily (K.halfBraiding x).app (K.halfBraiding y).app (K.obj z) ≫
      (hom K).χRight z x y ≅
    (hom K).χLeft x y z ≫ K.map (Br.braiding.bApp (MZ.tensorObj x y) z) :=
  pasteNat (K.tensorLift x y (K.obj z)).symm (K.u (MZ.tensorObj x y) z)

/-- The square of a half-braiding tensored with an object on the right. -/
def braidLeft : C.tensorHom ((K.halfBraiding x).app (K.obj y)) (𝟙 (K.obj z)) ≫
      (hom K).χLeft y x z ≅
    (hom K).χLeft x y z ≫ K.map (MZ.tensorHom (Br.braiding.bApp x y) (𝟙 z)) :=
  (hom K).tensorSquare (K.u x y) ((hom K).toPseudofunctor.idOver (𝟙 (K.obj z)))

/-- The square of a half-braiding tensored with an object on the left. -/
def braidRight : C.tensorHom (𝟙 (K.obj x)) ((K.halfBraiding y).app (K.obj z)) ≫
      (hom K).χRight x z y ≅
    (hom K).χRight x y z ≫ K.map (MZ.tensorHom (𝟙 x) (Br.braiding.bApp y z)) :=
  (hom K).tensorSquare ((hom K).toPseudofunctor.idOver (𝟙 (K.obj x))) (K.u y z)

/-- The square of inverse associators, the mate of the square of associators. -/
def assocInvSquare : C.assocInvApp (K.obj x) (K.obj y) (K.obj z) ≫ (hom K).χLeft x y z ≅
    (hom K).χRight x y z ≫ K.map (MZ.assocInvApp x y z) :=
  (hom K).toPseudofunctor.mateOver (MZ.assocUnitIso x y z)
    (C.assocCounitIso (K.obj x) (K.obj y) (K.obj z)) ((hom K).ωSquare x y z)

/-- An identity square is the identity over an identity end. -/
theorem idOver_eq_idSquare : (hom K).toPseudofunctor.idOver (𝟙 (K.obj x)) = (hom K).idSquare x := by
  change (hom K).toPseudofunctor.idOver (𝟙 ((hom K).obj x)) = _
  ext
  simp [Pseudofunctor.idOver, MonoidalHomomorphismData.idSquare, unitors_equal]

/-- The monoidality cell of a half-braiding lies over the first hexagonator. -/
theorem overCell_hexR : (hom K).toPseudofunctor.OverCell
    ((hom K).toPseudofunctor.compOver ((hom K).ωSquare x y z)
      ((hom K).toPseudofunctor.compOver (outerRight K x y z) ((hom K).ωSquare y z x)))
    ((hom K).toPseudofunctor.compOver (braidLeft K x y z)
      ((hom K).toPseudofunctor.compOver ((hom K).ωSquare y x z) (braidRight K y x z)))
    ((K.halfBraiding x).monoidality (K.obj y) (K.obj z)).hom
    (Br.hexagonators.hexR x y z).hom := by
  have h := (core_hexagon_iff (T := (K.mapComp₃ _ _ _).symm ≪≫
      K.map₂Iso (Br.hexagonators.hexR x y z) ≪≫ K.mapComp₃ _ _ _)
    (T' := (K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (Br.hexagonators.hexR x y z).symm ≪≫
      K.mapComp₃ _ _ _) (K.ω x y z) ((K.halfBraiding x).squares ((hom K).χApp y z))
    (K.u x (MZ.tensorObj y z)) (K.ω y z x) _ _
    (tensorComparisonNat K.χ.hom (Br.braiding.bApp x y) (𝟙 z)) (K.ω y x z) _ _
    (tensorComparisonNat K.χ.hom (𝟙 y) (Br.braiding.bApp x z))
    (Iso.ext (Category.assoc _ _ _).symm)
    ((K.halfBraiding x).monoidality (K.obj y) (K.obj z))
    (C.tensorNat (K.u x y).symm (Iso.refl (𝟙 (K.obj z) ≫ 𝟙 (K.obj z))))
    (Iso.ext (Category.assoc _ _ _).symm)
    (C.tensorNat (Iso.refl (𝟙 (K.obj y) ≫ 𝟙 (K.obj y))) (K.u x z).symm)
    (Iso.ext (Category.assoc _ _ _).symm)
    ((hom K).tensorNat_idSquare_right (K.u x y) z)
    ((hom K).tensorNat_idSquare_left y (K.u x z))).1 (K.hexagon₁ x y z)
  unfold braidLeft braidRight MonoidalHomomorphismData.tensorSquare
  rw [idOver_eq_idSquare, idOver_eq_idSquare]
  exact overCell_of_legsComm₃ h

/-- The hexagonator of the centre lies over the second hexagonator. -/
theorem overCell_hexS : (hom K).toPseudofunctor.OverCell
    ((hom K).toPseudofunctor.compOver (assocInvSquare K x y z)
      ((hom K).toPseudofunctor.compOver (outerLeft K x y z) (assocInvSquare K z x y)))
    ((hom K).toPseudofunctor.compOver (braidRight K x y z)
      ((hom K).toPseudofunctor.compOver (assocInvSquare K x z y) (braidLeft K x z y)))
    (hexagonCell (K.halfBraiding x).app (K.halfBraiding y).app (K.obj z)).hom
    (Br.hexagonators.hexS x y z).hom := by
  have e : ∀ a b c, assocInvSquare K a b c =
      (TensorComparison.ωStar K.χ.hom K.ω a b c).symm ≪≫ (α_ _ _ _).symm := fun a b c => by
    refine (Eq.trans (BraidedMonoidalHomomorphismData.core_mateSquare _ _ (K.ω a b c)) ?_).symm
    unfold assocInvSquare Pseudofunctor.mateOver MonoidalHomomorphismData.ωSquare
    congr 1
    ext
    exact Category.assoc _ _ _
  have h := (core_hexagon_iff (T := (K.mapComp₃ _ _ _).symm ≪≫
      K.map₂Iso (Br.hexagonators.hexS x y z) ≪≫ K.mapComp₃ _ _ _)
    (T' := (K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (Br.hexagonators.hexS x y z).symm ≪≫
      K.mapComp₃ _ _ _) (TensorComparison.ωStar K.χ.hom K.ω x y z)
    (K.tensorLift x y (K.obj z))
    (K.u (MZ.tensorObj x y) z) (TensorComparison.ωStar K.χ.hom K.ω z x y) _ _
    (tensorComparisonNat K.χ.hom (𝟙 x) (Br.braiding.bApp y z))
    (TensorComparison.ωStar K.χ.hom K.ω x z y) _ _
    (tensorComparisonNat K.χ.hom (Br.braiding.bApp x z) (𝟙 y))
    (Iso.ext (Category.assoc _ _ _).symm)
    (hexagonCell (K.halfBraiding x).app (K.halfBraiding y).app (K.obj z))
    (C.tensorNat (Iso.refl (𝟙 (K.obj x) ≫ 𝟙 (K.obj x))) (K.u y z).symm)
    (Iso.ext (Category.assoc _ _ _).symm)
    (C.tensorNat (K.u x z).symm (Iso.refl (𝟙 (K.obj y) ≫ 𝟙 (K.obj y))))
    (Iso.ext (Category.assoc _ _ _).symm)
    ((hom K).tensorNat_idSquare_left x (K.u y z))
    ((hom K).tensorNat_idSquare_right (K.u x z) y)).1 (K.hexagon₂ x y z)
  unfold braidLeft braidRight MonoidalHomomorphismData.tensorSquare
  rw [idOver_eq_idSquare, idOver_eq_idSquare, e, e, e]
  exact overCell_of_legsComm₃ h

end FarTopology.Fusion.Descent
