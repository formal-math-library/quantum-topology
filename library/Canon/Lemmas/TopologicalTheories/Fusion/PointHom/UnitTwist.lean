/-
The braiding with the unit, and the two twists by an endomorphism of the unit.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Receive
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Biadjoint

/-!
# Twists by endomorphisms of the unit

In a braided monoidal bicategory the braiding with the unit followed by the left unitor is
isomorphic to the right unitor, so an endomorphism of the unit tensored on the left and on the
right gives isomorphic endomorphisms of every object.

* `FarTopology.Fusion.nonempty_bApp_lApp_iso`: the braiding with the unit.
* `FarTopology.Fusion.nonempty_rApp_twist_iso`: the two twists.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  (Br : BraidedMonoidalBicategory MC.toTensorAssociator MC.pentagonator MC.associahedron
    MC.tensorUnit MC.twoUnitors)
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)

/-- Tensoring with an identity on the right respects composition up to isomorphism. -/
def rightTensorComp {a b c : M} (f : a ⟶ b) (g : b ⟶ c) (e : M) :
    MC.tensorHom f (𝟙 e) ≫ MC.tensorHom g (𝟙 e) ≅ MC.tensorHom (f ≫ g) (𝟙 e) :=
  ((partialObj MC.tensor e).mapComp f g).symm

/-- Tensoring with an identity on the left respects composition up to isomorphism. -/
def leftTensorComp {a b c : M} (f : a ⟶ b) (g : b ⟶ c) (e : M) :
    MC.tensorHom (𝟙 e) f ≫ MC.tensorHom (𝟙 e) g ≅ MC.tensorHom (𝟙 e) (f ≫ g) :=
  ((leftTensor MC e).mapComp f g).symm

include θ in
/-- **The braiding with the unit followed by the left unitor is the right unitor.** -/
theorem nonempty_bApp_lApp_iso (c : M) :
    Nonempty (Br.braiding.bApp c MC.tensorUnit.unit ≫ MC.tensorUnit.lApp c ≅
      MC.tensorUnit.rApp c) := by
  let U := MC.tensorUnit
  let I := U.unit
  let q := Br.braiding.bApp c I
  let p := q ≫ U.lApp c
  -- the first hexagonator at `(c, I, I)`, followed by `(1 ⊗ l) ≫ l`
  let L : (MC.assocApp c I I ≫ Br.braiding.bApp c (MC.tensorObj I I) ≫ MC.assocApp I I c) ≫
      MC.tensorHom (𝟙 I) (U.lApp c) ≫ U.lApp c ≅ MC.tensorHom (U.rApp c) (𝟙 I) ≫ p :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (MC.assocApp c I I ≫ Br.braiding.bApp c (MC.tensorObj I I))
        (whiskerRightIso (((MC.twoUnitors.mu I c).symm ≪≫ MC.tensorHomIso θ.symm (Iso.refl (𝟙 c))))
          (U.lApp c)) ≪⊗≫
      whiskerLeftIso (MC.assocApp c I I)
        (whiskerRightIso (Br.braiding.bNat (𝟙 c) (U.lApp I)).symm (U.lApp c)) ≪⊗≫
      whiskerRightIso (MC.twoUnitors.mu c I).symm p ≪⊗≫ Iso.refl _
  let R : (MC.tensorHom q (𝟙 I) ≫ MC.assocApp I c I ≫ MC.tensorHom (𝟙 I) q) ≫
      MC.tensorHom (𝟙 I) (U.lApp c) ≫ U.lApp c ≅ MC.tensorHom p (𝟙 I) ≫ p :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (MC.tensorHom q (𝟙 I) ≫ MC.assocApp I c I)
        (whiskerRightIso (leftTensorComp q (U.lApp c) I) (U.lApp c) ≪≫ U.lNat p) ≪⊗≫
      whiskerLeftIso (MC.tensorHom q (𝟙 I))
        (whiskerRightIso (MC.twoUnitors.lambda c I).symm p) ≪⊗≫
      whiskerRightIso (rightTensorComp q (U.lApp c) I) p ≪⊗≫ Iso.refl _
  let e : MC.tensorHom p (𝟙 I) ≫ p ≅ MC.tensorHom (U.rApp c) (𝟙 I) ≫ p :=
    R.symm ≪≫ whiskerRightIso (Br.hexagonators.hexR c I I).symm _ ≪≫ L
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ : IsEquivalence p :=
    (HigherFusion.isEquivalence_app Br.braiding (c, I)).1.comp
      (HigherFusion.isEquivalence_app U.leftUnitor c).1
  have := isEquivalence_partialObj_mapFunctor MC (MC.tensorObj c I) c
  exact ⟨(((partialObj MC.tensor I).mapFunctor (MC.tensorObj c I) c).asEquivalence
    ).fullyFaithfulFunctor.preimageIso ((whiskerRightIsoEquiv η ε _ _).symm e)⟩

include θ Br in
/-- **The twists on the two sides**: conjugated by the right unitor, tensoring with an
endomorphism of the unit on the right is tensoring with it on the left. -/
theorem nonempty_rApp_twist_iso (a : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (c : M) :
    Nonempty (MC.tensorUnit.rApp c ≫ MC.tensorUnit.leftUnitor.inv.app c ≫
        MC.tensorHom a (𝟙 c) ≫ MC.tensorUnit.lApp c ≅
      MC.tensorHom (𝟙 c) a ≫ MC.tensorUnit.rApp c) := by
  obtain ⟨i⟩ := nonempty_bApp_lApp_iso Br θ c
  let v : MC.tensorUnit.lApp c ≫ MC.tensorUnit.leftUnitor.inv.app c ≅
      𝟙 (MC.tensorObj MC.tensorUnit.unit c) :=
    (modAppIso MC.tensorUnit.leftUnitor.unit c).symm
  exact ⟨whiskerRightIso i.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (Br.braiding.bApp c MC.tensorUnit.unit)
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso v (MC.tensorHom a (𝟙 c) ≫ MC.tensorUnit.lApp c) ≪≫ λ_ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (Br.braiding.bNat (𝟙 c) a).symm (MC.tensorUnit.lApp c) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (MC.tensorHom (𝟙 c) a) i⟩

end FarTopology.Fusion

end
