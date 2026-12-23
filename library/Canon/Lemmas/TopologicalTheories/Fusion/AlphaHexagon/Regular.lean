/-
The first hexagon law of alpha induction at one object of a module.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairComparison
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Hexagon

/-!
# The first hexagon law of alpha induction at an object

* `FarTopology.Fusion.pairComparison_hexagon`: joining first and commuting twice agree, in the
  form in which readings of the two pastings use it.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- **The two pastings of the first hexagon law agree at an object.** -/
theorem pairComparison_hexagon (a b d : C) (y : M) :
    let F₁ := actInvApp A a b (A.actObj d y)
    let F₂ := actInvApp A (MC.tensorObj a b) d y
    let F₃ := A.actHom (MC.tensorHom (β.bApp a b) (𝟙 d)) (𝟙 y)
    let F₄ := A.actHom (MC.assocApp b a d) (𝟙 y)
    let F₅ := A.actHom (MC.tensorHom (𝟙 b) (β.bApp a d)) (𝟙 y)
    let P := A.actHom (𝟙 a) (actInvApp A b d y)
    let R₂ := actInvApp A (MC.tensorObj b d) a y
    let Nh := moduleActApp A β b a (A.actObj d y)
    let Nh₂ := A.actHom (𝟙 b) (moduleActApp A β d a y)
    let Qc := A.actHom (𝟙 b) (actInvApp A a d y)
    let T₄ := A.actHom (𝟙 b) (actInvApp A d a y)
    let T₅ := actInvApp A b (MC.tensorObj d a) y
    let Gb := A.actHom (β.bApp a (MC.tensorObj b d)) (𝟙 y)
    let Gc := A.actHom (MC.assocApp b d a) (𝟙 y)
    let R₃ := actInvApp A (MC.tensorObj b a) d y
    𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫ F₁ ◁ F₂ ◁ (actHexR A H a b d y).inv ⊗≫
        (joinCell A a b d y).hom ▷ (Gb ≫ Gc) ⊗≫
        P ◁ ((commuteJoin A β a (MC.tensorObj b d) y).inv ▷ Gc) ⊗≫
        (pairComparison A H a b d y).inv ▷ (R₂ ≫ Gc) ⊗≫
        (Nh ≫ Nh₂) ◁ (joinCell A b d a y).hom ⊗≫ 𝟙 (Nh ≫ Nh₂ ≫ T₄ ≫ T₅) =
      𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫
        (F₁ ◁ (actInvIdNat A (β.bApp a b) d y).inv) ▷ (F₄ ≫ F₅) ⊗≫
        (commuteJoin A β a b (A.actObj d y)).inv ▷ (R₃ ≫ F₄ ≫ F₅) ⊗≫
        Nh ◁ ((joinCell A b a d y).hom ▷ F₅) ⊗≫
        (Nh ≫ Qc) ◁ (actInvMidNat A b (β.bApp a d) y).inv ⊗≫
        (Nh ◁ (actCommuteJoin A β b a d y).inv) ▷ T₅ ⊗≫
        𝟙 (Nh ≫ Nh₂ ≫ T₄ ≫ T₅) := by
  intro F₁ F₂ F₃ F₄ F₅ P R₂ Nh Nh₂ Qc T₄ T₅ Gb Gc R₃
  have h := congrArg Iso.hom (hexagonJoined_eq_hexagonSplit A H (pairComparison A H a b d y)
    (pairComparison_whiskerRight A H a b d y))
  simp only [hexagonJoined, hexagonSplit, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  refine Eq.trans ?_ ((congrArg
    (fun z => 𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫ z ⊗≫ 𝟙 (Nh ≫ Nh₂ ≫ T₄ ≫ T₅)) h).trans ?_) <;>
    · dsimp only [F₁, F₂, F₃, F₄, F₅, P, R₂, Nh, Nh₂, Qc, T₄, T₅, Gb, Gc, R₃]
      bicategory

end FarTopology.Fusion

end
