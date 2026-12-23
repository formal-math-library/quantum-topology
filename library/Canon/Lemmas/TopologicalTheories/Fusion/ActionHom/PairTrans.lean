/-
Joining two actions as a transformation.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Assoc
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCells
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Transformations

/-!
# Joining two actions

The inverse associativities `x ▷ (y ▷ m) ⟶ (x ⊗ y) ▷ m` form a transformation in `m`.

* `FarTopology.Fusion.pairTrans`: the transformation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion

/-- Changing the left leg of a square changes the right leg of its inverse square. -/
theorem isInverseSquare_changeLeft {B : Type*} [Bicategory B] {a b p q : B} {u u₂ : a ⟶ p}
    {x' : p ⟶ q} {y₀ : a ⟶ b} {v : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p} {η : 𝟙 a ≅ y₀ ≫ y}
    {η' : 𝟙 p ≅ x' ≫ y'} {n : u ≫ x' ≅ y₀ ≫ v} {Z : v ≫ y' ≅ y ≫ u}
    (h : IsInverseSquare η η' n Z) (ι : u₂ ≅ u) :
    IsInverseSquare η η' (whiskerRightIso ι x' ≪≫ n) (Z ≪≫ whiskerLeftIso y ι.symm) := by
  unfold IsInverseSquare SquareComm at h ⊢
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ (u₂ ◁ η'.hom ≫ ι.hom ▷ (x' ≫ y')) ⊗≫ n.hom ▷ y' ⊗≫ y₀ ◁ Z.hom ⊗≫
          (y₀ ≫ y) ◁ ι.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ι.hom ▷ 𝟙 p ⊗≫ (u ◁ η'.hom ≫ (α_ u x' y').inv ≫ n.hom ▷ y' ≫
          (α_ y₀ v y').hom ≫ y₀ ◁ Z.hom ≫ (α_ y₀ y u).inv) ⊗≫
          (y₀ ≫ y) ◁ ι.inv ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ι.hom ⊗≫ (η.hom ▷ u ≫ (y₀ ≫ y) ◁ ι.inv) ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (ι.hom ≫ ι.inv) ⊗≫ η.hom ▷ u₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (x y : C)

/-- The square of the join at a 1-morphism is inverse to that of the associativity. -/
theorem isInverseSquare_assocInvIdNat {m m' : M} (g : m ⟶ m') :
    IsInverseSquare (A.assocUnit x y m) (A.assocUnit x y m') (A.assocIdNat x y g)
      (assocInvIdNat A x y g) :=
  isInverseSquare_changeLeft (A.isInverseSquare_assocNat (𝟙 x) (𝟙 y) g)
    (A.actHomIso (MC.tensorIdIso x y).symm (Iso.refl g))

/-- The identity squares are inverse to each other. -/
theorem isInverseSquare_idNat {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    (η : 𝟙 a ≅ l ≫ r) :
    IsInverseSquare η η (λ_ l ≪≫ (ρ_ l).symm) (λ_ r ≪≫ (ρ_ r).symm) := by
  unfold IsInverseSquare SquareComm
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The unit constraint of the action by an object. -/
theorem actBy_mapId (c : C) (m : M) : ((A.actBy c).mapId m).hom = (A.actIdIso c m).hom := by
  change A.act.map₂ (𝟙 _) ≫ _ = _
  erw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- **Joining two actions**, as a transformation. -/
def pairTrans : (A.actBy y).comp (A.actBy x) ⟶ A.actBy (MC.tensorObj x y) where
  app m := actInvApp A x y m
  naturality g := assocInvIdNat A x y g
  naturality_naturality {m m' g g'} η :=
    IsInverseSquare.legs (A.isEquivalence_assocApp x y m) (isInverseSquare_assocInvIdNat A x y g)
      (isInverseSquare_assocInvIdNat A x y g') (A.assocIdNat_legsComm x y η)
  naturality_id m := by
    have h₀ : LegsComm (A.assocIdNat x y (𝟙 m)) (λ_ (A.assocApp x y m) ≪≫ (ρ_ _).symm)
        (A.actIdIso (MC.tensorObj x y) m).hom (A.mergeId₂ x y m).hom := by
      unfold LegsComm
      rw [A.assocIdNat_id]
      simp
    have h := IsInverseSquare.legs (A.isEquivalence_assocApp x y m)
      (isInverseSquare_assocInvIdNat A x y (𝟙 m)) (isInverseSquare_idNat (A.assocUnit x y m)) h₀
    have e₁ : ((A.actBy (MC.tensorObj x y)).mapId m).hom = (A.actIdIso (MC.tensorObj x y) m).hom :=
      actBy_mapId A _ m
    have e₂ : (((A.actBy y).comp (A.actBy x)).mapId m).hom = (A.mergeId₂ x y m).hom := by
      change (A.actBy x).map₂ ((A.actBy y).mapId m).hom ≫ ((A.actBy x).mapId _).hom = _
      rw [actBy_mapId, actBy_mapId]
      rfl
    rw [e₁, e₂]
    exact h.symm
  naturality_comp {p q r} f g := by
    have h₂ : LegsComm (sqVPaste (A.assocIdNat x y f) (A.assocIdNat x y g))
        (A.assocIdNat x y (f ≫ g))
        (A.mergeRight (MC.tensorObj x y) f g).hom (A.mergeRight₂ x y f g).hom :=
      A.assocIdNat_comp x y f g
    have h := IsInverseSquare.legs (A.isEquivalence_assocApp x y p)
      ((isInverseSquare_assocInvIdNat A x y f).vPaste (isInverseSquare_assocInvIdNat A x y g))
      (isInverseSquare_assocInvIdNat A x y (f ≫ g)) h₂
    have h' := LegsComm.inv (A.mergeRight₂ x y f g) (A.mergeRight (MC.tensorObj x y) f g) h
    have e₁ : ((A.actBy (MC.tensorObj x y)).mapComp f g).hom =
        (A.mergeRight (MC.tensorObj x y) f g).inv :=
      congrArg Iso.inv (A.actBy_mapComp _ f g)
    have e₂ : (((A.actBy y).comp (A.actBy x)).mapComp f g).hom =
        (A.mergeRight₂ x y f g).inv := by
      have ey : ((A.actBy y).mapComp f g).hom = (A.mergeRight y f g).inv :=
        congrArg Iso.inv (A.actBy_mapComp y f g)
      have ex := congrArg Iso.inv (A.actBy_mapComp x ((A.actBy y).map f) ((A.actBy y).map g))
      simp only [Iso.symm_inv] at ex
      change (A.actBy x).map₂ ((A.actBy y).mapComp f g).hom ≫
        ((A.actBy x).mapComp _ _).hom = _
      rw [ey, ex]
      rfl
    rw [e₁, e₂]
    unfold LegsComm at h'
    simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom] at h'
    exact h'.symm

end FarTopology.Fusion

end
