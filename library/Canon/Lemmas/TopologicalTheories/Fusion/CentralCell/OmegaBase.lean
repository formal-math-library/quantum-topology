/-
The associativity cell of alpha induction over the second hexagonator.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.LiftOver

/-!
# The associativity cell over the second hexagonator

Read over the acting bicategory, the associativity cell of alpha induction at `d` is its mate
preceded by the unit of the associator.

* `FarTopology.Fusion.overUnjoin`, `FarTopology.Fusion.overUnjoinUnder`: squares of associators.
* `FarTopology.Fusion.omegaBase`: the 2-cell of the acting bicategory.
* `FarTopology.Fusion.overCell_omega_base`: the cell lies over it.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : B ⥤ᵖ D}

variable (F) in
/-- A cancelling first factor as a square over an identity. -/
abbrev cancelSquare {z t : D} {X : B} {u : z ⟶ t} {r : t ⟶ z} (y : z ⟶ F.obj X)
    (U : u ≫ r ≅ 𝟙 z) : u ≫ r ≫ y ≅ y ≫ F.map (𝟙 X) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso U y ≪≫ λ_ y ≪≫ (ρ_ y).symm ≪≫ endOver F y

/-- A cancelled pair lies over the unitor. -/
theorem overCell_cancelSquare {z t : D} {X : B} {u : z ⟶ t} {r : t ⟶ z} (y : z ⟶ F.obj X)
    (U : u ≫ r ≅ 𝟙 z) :
    F.OverCell (F.compOver (cancelSquare F y U) (frameOver F r y)) (F.idOver y) U.hom
      (λ_ (𝟙 X)).hom := by
  simp only [Pseudofunctor.OverCell, LegsComm, Pseudofunctor.compOver, Pseudofunctor.idOver,
    sqVPaste, cancelSquare, frameOver, endOver, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, F.map₂_left_unitor]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((u ≫ r ≫ y) ◁ (F.mapId X).inv ≫
            (𝟙 _ ⊗≫ U.hom ▷ y ⊗≫ 𝟙 y) ▷ F.map (𝟙 X)) ⊗≫
          y ◁ ((F.mapId X).inv ▷ F.map (𝟙 X) ≫
            ((F.mapComp (𝟙 X) (𝟙 X)).inv ≫ (F.mapComp (𝟙 X) (𝟙 X)).hom) ≫
              (F.mapId X).hom ▷ F.map (𝟙 X)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ U.hom ▷ y ⊗≫ y ◁ (F.mapId X).inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Category.id_comp, inv_hom_whiskerRight, whisker_exchange]
      bicategory
    _ = _ := by bicategory

/-- A whiskered square from its mate. -/
theorem whiskerRight_of_mateSquare {a a' b b' : D} {l₁ : a ⟶ a'} {r₁ : a' ⟶ a} {l₂ : b ⟶ b'}
    {r₂ : b' ⟶ b} {X : a ⟶ b} {X' : a' ⟶ b'} (η₀ : 𝟙 a ≅ l₁ ≫ r₁) (ε₀ : r₁ ≫ l₁ ≅ 𝟙 a')
    (tri : η₀.hom ▷ l₁ ⊗≫ l₁ ◁ ε₀.hom = 𝟙 (𝟙 a ≫ l₁) ⊗≫ 𝟙 (l₁ ≫ 𝟙 a'))
    (U : l₂ ≫ r₂ ≅ 𝟙 b) (ω : X ≫ l₂ ≅ l₁ ≫ X') :
    (α_ X l₂ r₂).hom ≫ X ◁ U.hom ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ η₀.hom ▷ X ≫ (α_ l₁ r₁ X).hom ≫
        l₁ ◁ (mateSquare U.symm ε₀ ω.symm).hom ≫ (α_ l₁ X' r₂).inv = ω.hom ▷ r₂ := by
  simp only [mateSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_inv]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ U.hom ⊗≫ (η₀.hom ▷ X ≫ (l₁ ≫ r₁) ◁
            (𝟙 _ ⊗≫ X ◁ U.inv ⊗≫ ω.hom ▷ r₂ ⊗≫ 𝟙 (l₁ ≫ X' ≫ r₂))) ⊗≫
          l₁ ◁ ε₀.hom ▷ (X' ≫ r₂) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ X ◁ (U.hom ≫ U.inv) ⊗≫ ω.hom ▷ r₂ ⊗≫
          (η₀.hom ▷ l₁ ⊗≫ l₁ ◁ ε₀.hom) ▷ (X' ≫ r₂) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [tri, Iso.hom_inv_id]; bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- An associativity at a joined point lies over the associator. -/
def overUnjoin (a b d : C) (m : M) :
    A.assocApp a b (A.actObj d m) ≫ frameRight A a b d m ≅
      actInvApp A (MC.tensorObj a b) d m ≫
        (A.freePseudofunctor m).map ((𝟙 _ ≫ 𝟙 _) ≫ MC.assocApp a b d) :=
  twistSquare (A.freePseudofunctor m)
    (actCancel A a b (A.actObj d m) ≪≫ (λ_ _).symm)
    ((A.freePseudofunctor m).idOver (actInvApp A (MC.tensorObj a b) d m))
    ((A.freePseudofunctor m).idOver (actInvApp A (MC.tensorObj a b) d m)).symm
    (actConj A a b d m) (MC.assocCounitIso a b d)

/-- An associativity under the action of an object lies over an identity. -/
abbrev overUnjoinUnder (x a b : C) (m : M) :=
  cancelSquare (A.freePseudofunctor m) (actInvApp A x (MC.tensorObj a b) m)
    (actByUnit A x a b m)

/-- The unit of an associativity lies over the unit of the associator. -/
theorem overCell_assocUnit_base (a b d : C) (m : M) :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver (overUnjoin A a b d m) (overJoin A a b d m))
      ((A.freePseudofunctor m).idOver (actInvApp A (MC.tensorObj a b) d m))
      (actCancel A a b (A.actObj d m)).hom
      (((α_ _ _ _).hom ≫ (𝟙 _ ≫ 𝟙 _) ◁ (MC.assocUnitIso a b d).inv ≫ (ρ_ _).hom) ≫ (ρ_ _).hom) := by
  have h := (overCell_twistSquare (F := A.freePseudofunctor m)
    (actCancel A a b (A.actObj d m) ≪≫ (λ_ _).symm)
    ((A.freePseudofunctor m).idOver (actInvApp A (MC.tensorObj a b) d m))
    ((A.freePseudofunctor m).idOver (actInvApp A (MC.tensorObj a b) d m)).symm
    (actConj A a b d m) (MC.assocCounitIso a b d) (MC.assocUnitIso a b d)
    (map_triangle _ _ (MC.assocInvAdjunction a b d) rfl rfl)).comp
      (Pseudofunctor.OverCell.rightUnitor_hom (F := A.freePseudofunctor m)
        ((A.freePseudofunctor m).idOver (actInvApp A (MC.tensorObj a b) d m)))
  refine LegsComm.of_eq h ?_ rfl
  simp

/-- The mate of the associativity preceded by the unit of the associator. -/
def omegaBase (a b d : C) :
    β.bApp (MC.tensorObj a b) d ≫ 𝟙 (MC.tensorObj d (MC.tensorObj a b)) ⟶
      ((𝟙 _ ≫ 𝟙 _) ≫ MC.assocApp a b d) ≫ MC.tensorHom (𝟙 a) (β.bApp b d) ≫
        ((MC.assocInvApp a d b ≫ MC.tensorHom (β.bApp a d) (𝟙 b)) ≫ MC.assocApp d a b) :=
  𝟙 _ ⊗≫ (MC.assocUnitIso a b d).hom ▷ β.bApp (MC.tensorObj a b) d ⊗≫
    MC.assocApp a b d ◁ liftBase H a b d ⊗≫ 𝟙 _

/-- **The associativity cell lies over the mate preceded by the unit.** -/
theorem overCell_omega_base (a b d : C) (m : M)
    (ω : moduleActApp A β d (MC.tensorObj a b) m ≫ A.actHom (𝟙 d) (A.assocApp a b m) ≅
      A.assocApp a b (A.actObj d m) ≫
        A.actHom (𝟙 a) (moduleActApp A β d b m) ≫ moduleActApp A β d a (A.actObj b m))
    (hω : whiskerRightIso ω
        (actInvApp A d a (A.actObj b m) ≫ actInvApp A (MC.tensorObj d a) b m) =
      omegaPost A H d a b m) :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver (overTwist A β (MC.tensorObj a b) d m)
        (overUnjoinUnder A d a b m))
      ((A.freePseudofunctor m).compOver (overUnjoin A a b d m)
        ((A.freePseudofunctor m).compOver (overActBy a (overTwist A β b d m))
          (overTwistFirst A β a d b m)))
      ω.hom (omegaBase H a b d) := by
  let P := A.freePseudofunctor m
  let Tw := overTwist A β (MC.tensorObj a b) d m
  let AL := overUnjoin A a b d m
  let J := overJoin A a b d m
  let N := overNested A d a b m
  let TT := P.compOver (overActBy a (overTwist A β b d m)) (overTwistFirst A β a d b m)
  have hX : Bicategory.IsEquivalence (𝟙 (MC.tensorObj d (MC.tensorObj a b))) :=
    ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  have h := (Pseudofunctor.OverCell.associator_hom (F := P) Tw
      (overUnjoinUnder A d a b m) N).comp <|
    ((overCell_cancelSquare (F := P) (actInvApp A d (MC.tensorObj a b) m)
      (actByUnit A d a b m)).whiskerLeft (F := P) Tw).comp <|
    (Pseudofunctor.OverCell.rightUnitor_hom (F := P) Tw).comp <|
    (Pseudofunctor.OverCell.leftUnitor_inv (F := P) Tw).comp <|
    ((Pseudofunctor.OverCell.inv (t := actCancel A a b (A.actObj d m))
      (s := (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 _ ≫ 𝟙 _) (MC.assocUnitIso a b d).symm ≪≫ ρ_ _) ≪≫ ρ_ _)
      (overCell_assocUnit_base A a b d m)).whiskerRight (F := P) Tw).comp <|
    (Pseudofunctor.OverCell.associator_hom (F := P) AL J Tw).comp <|
    ((overCell_liftCell_base A H a b d m ω hω).whiskerLeft (F := P) AL).comp
      (Pseudofunctor.OverCell.associator_inv (F := P) AL TT N)
  refine Pseudofunctor.OverCell.of_whiskerRight (F := P) (nx' := N) hX ?_
  refine LegsComm.of_eq h ?_ (congrArg P.map₂ ?_)
  · refine whiskerRight_of_mateSquare (actCancel A a b (A.actObj d m)).symm
      (actCounit A a b (A.actObj d m)) ?_ (actByUnit A d a b m) ω
    refine Eq.trans ?_ ((actAdjunction A a b (A.actObj d m)).left_triangle.trans ?_)
    · rfl
    · bicategory
  · simp only [omegaBase, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
    bicategory

end FarTopology.Fusion

end
