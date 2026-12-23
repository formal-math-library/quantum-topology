/-
The second hexagon law of alpha induction at one object of a module.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.SecondCore
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairPost

/-!
# The second hexagon law of alpha induction at an object

If the associativity cell of alpha induction at `d`, followed by two inverse associativities, is
`omegaPost`, then its mate between conjugate pentagons gives the same pasting as commuting `d`
twice.

* `FarTopology.Fusion.mateSquare_hexagon`: the law, in the form in which readings of the two
  pastings use it.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Square

variable {B : Type*} [Bicategory B] {D : Type*} [Bicategory D]

/-- The image of a square that cancels a tail is the opened image with the image of the tail
cancelled. -/
theorem mapSquare_cancelTail (F : B ⥤ᵖ D) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {l : c ⟶ d}
    {r : d ⟶ c} (η : 𝟙 c ≅ l ≫ r) :
    (F.mapSquare (α_ f (g ≫ l) r ≪≫
        whiskerLeftIso f (α_ g l r ≪≫ whiskerLeftIso g η.symm ≪≫ ρ_ g))).hom =
      (F.mapComp₃ f g l).hom ▷ F.map r ⊗≫ F.map f ◁ F.map g ◁ (F.mapUnitIso η).inv ⊗≫ 𝟙 _ := by
  simp only [Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃, Pseudofunctor.mapUnitIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, F.map₂_comp, F.map₂_associator,
    F.map₂_whisker_left, F.map₂_right_unitor, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp]
  simp
  bicategory

end Square

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

variable (β) in
/-- The commutation followed by joining, as the opened commutation with the pair cancelled. -/
theorem commuteJoin_eq_openApp (a b : C) (y : M) :
    commuteJoin A β a b y =
      whiskerRightIso (openApp A β b a y) (actInvApp A b a y) ≪⊗≫
        whiskerLeftIso (actInvApp A a b y ≫ A.actHom (β.bApp a b) (𝟙 y))
          (actCancel A b a y) ≪⊗≫ Iso.refl _ := by
  ext
  change (α_ (actInvApp A a b y) (A.actHom (β.bApp a b) (𝟙 y) ≫ A.assocApp b a y)
      (actInvApp A b a y)).hom ≫ actInvApp A a b y ◁ ((α_ _ _ _).hom ≫
        A.actHom (β.bApp a b) (𝟙 y) ◁ (A.assocUnit b a y).inv ≫ (ρ_ _).hom) =
    𝟙 (actInvApp A a b y ≫ A.actHom (β.bApp a b) (𝟙 y) ≫ A.assocApp b a y) ▷
        actInvApp A b a y ⊗≫
      (actInvApp A a b y ≫ A.actHom (β.bApp a b) (𝟙 y)) ◁ (A.assocUnit b a y).inv ⊗≫ 𝟙 _
  bicategory

variable (β) in
/-- The same under the action of an object. -/
theorem actCommuteJoin_eq_actBySplit (c a b : C) (y : M) :
    actCommuteJoin A β c a b y =
      whiskerRightIso (actBySplit A β c b a y) (A.actHom (𝟙 c) (actInvApp A b a y)) ≪⊗≫
        whiskerLeftIso (A.actHom (𝟙 c) (actInvApp A a b y) ≫
            A.actHom (𝟙 c) (A.actHom (β.bApp a b) (𝟙 y)))
          (actByUnit A c b a y) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom]
  refine (mapSquare_cancelTail (A.actBy c) (actInvApp A a b y) (A.actHom (β.bApp a b) (𝟙 y))
    (A.assocUnit b a y)).trans ?_
  change (actBySplit A β c b a y).hom ▷ A.actHom (𝟙 c) (actInvApp A b a y) ⊗≫
      A.actHom (𝟙 c) (actInvApp A a b y) ◁ A.actHom (𝟙 c) (A.actHom (β.bApp a b) (𝟙 y)) ◁
        (actByUnit A c b a y).hom ⊗≫ 𝟙 (A.actHom (𝟙 c) (actInvApp A a b y) ≫
          A.actHom (𝟙 c) (A.actHom (β.bApp a b) (𝟙 y))) = _
  bicategory

/-- Commuting twice is the hexagonator followed by the shuffle. -/
theorem shuffle_split (a b d : C) (y : M) :
    let F₁ := A.actHom (𝟙 a) (actInvApp A b d y)
    let F₂ := actInvApp A a (MC.tensorObj b d) y
    let F₃ := A.actHom (MC.tensorHom (𝟙 a) (β.bApp b d)) (𝟙 y)
    let F₄ := A.actHom (MC.assocInvApp a d b) (𝟙 y)
    let F₅ := A.actHom (MC.tensorHom (β.bApp a d) (𝟙 b)) (𝟙 y)
    let Nh₂ := A.actHom (𝟙 a) (moduleActApp A β d b y)
    let N := moduleActApp A β d a (A.actObj b y)
    let T₄ := actInvApp A d a (A.actObj b y)
    let T₅ := actInvApp A (MC.tensorObj d a) b y
    𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫
        (F₁ ◁ (actInvMidNat A a (β.bApp b d) y).inv) ▷ (F₄ ≫ F₅) ⊗≫
        (actCommuteJoin A β a b d y).inv ▷ (actInvApp A a (MC.tensorObj d b) y ≫ F₄ ≫ F₅) ⊗≫
        Nh₂ ◁ ((actConj A a d b y).hom ▷ F₅) ⊗≫
        (Nh₂ ≫ actInvApp A a d (A.actObj b y)) ◁ (actInvIdNat A (β.bApp a d) b y).inv ⊗≫
        (Nh₂ ◁ (commuteJoin A β a d (A.actObj b y)).inv) ▷ T₅ ⊗≫
        𝟙 (Nh₂ ≫ N ≫ T₄ ≫ T₅) =
      𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫ F₁ ◁ F₂ ◁ (actHexS A H a b d y).inv ⊗≫
        (omegaPsi A H d a b y).inv ⊗≫ 𝟙 (Nh₂ ≫ N ≫ T₄ ≫ T₅) := by
  intro F₁ F₂ F₃ F₄ F₅ Nh₂ N T₄ T₅
  simp only [omegaPsi, actCommuteJoin_eq_actBySplit, commuteJoin_eq_openApp, bicategoricalIsoComp,
    Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  let S := A.actHom (𝟙 a) (actInvApp A b d y) ≫ A.actHom (𝟙 a) (A.actHom (β.bApp b d) (𝟙 y)) ≫
    A.actHom (𝟙 a) (A.assocApp d b y)
  let χ : ((A.actHom (𝟙 a) (actInvApp A d b y) ≫ actInvApp A a (MC.tensorObj d b) y) ≫ F₄) ≫ F₅ ⟶
      N ≫ T₄ ≫ T₅ :=
    (actConj A a d b y).hom ▷ F₅ ⊗≫
      actInvApp A a d (A.actObj b y) ◁ (actInvIdNat A (β.bApp a d) b y).inv ⊗≫
      ((actInvApp A a d (A.actObj b y) ≫ A.actHom (β.bApp a d) (𝟙 (A.actObj b y))) ◁
        (actCancel A d a (A.actObj b y)).inv) ▷ T₅ ⊗≫
      (openApp A β d a (A.actObj b y)).inv ▷ (T₄ ≫ T₅)
  symm
  calc
    _ = 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫
          F₁ ◁ F₂ ◁ ((actHexS A H a b d y).inv ≫ (actHexS A H a b d y).hom) ⊗≫
          (F₁ ◁ (actInvMidNat A a (β.bApp b d) y).inv) ▷ (F₄ ≫ F₅) ⊗≫
          ((F₁ ≫ A.actHom (𝟙 a) (A.actHom (β.bApp b d) (𝟙 y))) ◁
            (actByUnit A a d b y).inv) ▷ (actInvApp A a (MC.tensorObj d b) y ≫ F₄ ≫ F₅) ⊗≫
          (S ◁ χ ≫ (actBySplit A β a d b y).inv ▷ (N ≫ T₄ ≫ T₅)) ⊗≫
          𝟙 (Nh₂ ≫ N ≫ T₄ ≫ T₅) := by
      dsimp only [F₁, F₂, F₃, F₄, F₅, Nh₂, N, T₄, T₅, S, χ]
      bicategory
    _ = _ := by
      rw [whisker_exchange, Iso.inv_hom_id]
      dsimp only [F₁, F₂, F₃, F₄, F₅, Nh₂, N, T₄, T₅, S, χ]
      bicategory

/-- The mate of the associativity cell of alpha induction between joins is the shuffle. -/
theorem mateSquare_shuffle (a b d : C) (y : M)
    (ω : moduleActApp A β d (MC.tensorObj a b) y ≫ A.actHom (𝟙 d) (A.assocApp a b y) ≅
      A.assocApp a b (A.actObj d y) ≫
        A.actHom (𝟙 a) (moduleActApp A β d b y) ≫ moduleActApp A β d a (A.actObj b y))
    (hω : whiskerRightIso ω
        (actInvApp A d a (A.actObj b y) ≫ actInvApp A (MC.tensorObj d a) b y) =
      omegaPost A H d a b y) :
    𝟙 ((A.actHom (𝟙 a) (actInvApp A b d y) ≫ actInvApp A a (MC.tensorObj b d) y) ≫
          A.actHom (MC.assocInvApp a b d) (𝟙 y) ≫
          A.actHom (β.bApp (MC.tensorObj a b) d) (𝟙 y) ≫
          A.actHom (MC.assocInvApp d a b) (𝟙 y)) ⊗≫
      (actConj A a b d y).hom ▷ (A.actHom (β.bApp (MC.tensorObj a b) d) (𝟙 y) ≫
          A.actHom (MC.assocInvApp d a b) (𝟙 y)) ⊗≫
      actInvApp A a b (A.actObj d y) ◁ ((commuteJoin A β (MC.tensorObj a b) d y).inv ▷
          A.actHom (MC.assocInvApp d a b) (𝟙 y)) ⊗≫
      (mateSquare (actByUnit A d a b y).symm
          (actCounit A a b (A.actObj d y)) ω.symm).hom ▷
        (actInvApp A d (MC.tensorObj a b) y ≫ A.actHom (MC.assocInvApp d a b) (𝟙 y)) ⊗≫
      (A.actHom (𝟙 a) (moduleActApp A β d b y) ≫ moduleActApp A β d a (A.actObj b y)) ◁
          (actConj A d a b y).hom ⊗≫
      𝟙 (A.actHom (𝟙 a) (moduleActApp A β d b y) ≫ moduleActApp A β d a (A.actObj b y) ≫
          actInvApp A d a (A.actObj b y) ≫ actInvApp A (MC.tensorObj d a) b y) =
    𝟙 _ ⊗≫ (omegaPsi A H d a b y).inv := by
  have hω' := congrArg Iso.hom hω
  simp only [omegaPost, omegaJ, omegaSource, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hω'
  let Ψ : (A.actHom (𝟙 a) (moduleActApp A β d b y) ≫ moduleActApp A β d a (A.actObj b y)) ≫
        (actInvApp A d a (A.actObj b y) ≫ actInvApp A (MC.tensorObj d a) b y) ≅
      ((A.actHom (𝟙 a) (actInvApp A b d y) ≫ actInvApp A a (MC.tensorObj b d) y) ≫
          A.actHom (MC.assocInvApp a b d) (𝟙 y)) ≫
          A.actHom (β.bApp (MC.tensorObj a b) d) (𝟙 y) ≫
          A.actHom (MC.assocInvApp d a b) (𝟙 y) :=
    Iso.refl _ ≪⊗≫ omegaPsi A H d a b y ≪⊗≫ Iso.refl _
  have h := core_mate_shuffle (actConj A a b d y).symm
    (commuteJoin A β (MC.tensorObj a b) d y) Ψ (actConj A d a b y)
    (actByUnit A d a b y).symm (actCancel A a b (A.actObj d y)).symm
    (actCounit A a b (A.actObj d y)) ω (actAdjunction A a b (A.actObj d y)).right_triangle
    (hω'.trans ?_)
  · simp only [Ψ, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv] at h
    refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) h).trans ?_) <;> bicategory
  · rw [commuteJoin_eq_openApp]
    simp only [Ψ, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.refl_inv, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_inv, Iso.symm_hom]
    bicategory

/-- **The two pastings of the second hexagon law agree at an object.** -/
theorem mateSquare_hexagon (a b d : C) (y : M)
    (ω : moduleActApp A β d (MC.tensorObj a b) y ≫ A.actHom (𝟙 d) (A.assocApp a b y) ≅
      A.assocApp a b (A.actObj d y) ≫
        A.actHom (𝟙 a) (moduleActApp A β d b y) ≫ moduleActApp A β d a (A.actObj b y))
    (hω : whiskerRightIso ω
        (actInvApp A d a (A.actObj b y) ≫ actInvApp A (MC.tensorObj d a) b y) =
      omegaPost A H d a b y) :
    let F₁ := A.actHom (𝟙 a) (actInvApp A b d y)
    let F₂ := actInvApp A a (MC.tensorObj b d) y
    let F₃ := A.actHom (MC.tensorHom (𝟙 a) (β.bApp b d)) (𝟙 y)
    let F₄ := A.actHom (MC.assocInvApp a d b) (𝟙 y)
    let F₅ := A.actHom (MC.tensorHom (β.bApp a d) (𝟙 b)) (𝟙 y)
    let Gb := A.actHom (β.bApp (MC.tensorObj a b) d) (𝟙 y)
    let Gc := A.actHom (MC.assocInvApp d a b) (𝟙 y)
    let Nh₂ := A.actHom (𝟙 a) (moduleActApp A β d b y)
    let N := moduleActApp A β d a (A.actObj b y)
    let T₄ := actInvApp A d a (A.actObj b y)
    let T₅ := actInvApp A (MC.tensorObj d a) b y
    𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫ F₁ ◁ F₂ ◁ (actHexS A H a b d y).inv ⊗≫
        (actConj A a b d y).hom ▷ (Gb ≫ Gc) ⊗≫
        actInvApp A a b (A.actObj d y) ◁
          ((commuteJoin A β (MC.tensorObj a b) d y).inv ▷ Gc) ⊗≫
        (mateSquare (actByUnit A d a b y).symm (actCounit A a b (A.actObj d y)) ω.symm).hom ▷
          (actInvApp A d (MC.tensorObj a b) y ≫ Gc) ⊗≫
        (Nh₂ ≫ N) ◁ (actConj A d a b y).hom ⊗≫ 𝟙 (Nh₂ ≫ N ≫ T₄ ≫ T₅) =
      𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫
        (F₁ ◁ (actInvMidNat A a (β.bApp b d) y).inv) ▷ (F₄ ≫ F₅) ⊗≫
        (actCommuteJoin A β a b d y).inv ▷ (actInvApp A a (MC.tensorObj d b) y ≫ F₄ ≫ F₅) ⊗≫
        Nh₂ ◁ ((actConj A a d b y).hom ▷ F₅) ⊗≫
        (Nh₂ ≫ actInvApp A a d (A.actObj b y)) ◁ (actInvIdNat A (β.bApp a d) b y).inv ⊗≫
        (Nh₂ ◁ (commuteJoin A β a d (A.actObj b y)).inv) ▷ T₅ ⊗≫
        𝟙 (Nh₂ ≫ N ≫ T₄ ≫ T₅) := by
  intro F₁ F₂ F₃ F₄ F₅ Gb Gc Nh₂ N T₄ T₅
  refine Eq.trans ?_ (shuffle_split A H a b d y).symm
  refine Eq.trans ?_ ((congrArg (fun z => 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫
      F₁ ◁ F₂ ◁ (actHexS A H a b d y).inv ⊗≫ z ⊗≫ 𝟙 (Nh₂ ≫ N ≫ T₄ ≫ T₅))
    (mateSquare_shuffle A H a b d y ω hω)).trans ?_) <;>
    · dsimp only [F₁, F₂, F₃, F₄, F₅, Gb, Gc, Nh₂, N, T₄, T₅]
      bicategory

end FarTopology.Fusion

end
