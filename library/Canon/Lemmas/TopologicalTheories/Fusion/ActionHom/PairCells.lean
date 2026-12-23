/-
The cells of the shuffle equation at the associators of a monoidal bicategory.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PentagonMates
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.ShuffleUnits
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.TensorTriples
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairPost

/-!
# The cells of the shuffle at associators

The relations between the pentagonator, its mates and the cells of the regular module that the
shuffle cores assume.

* `FarTopology.Fusion.whiskerTensorLeft_eq`, `FarTopology.Fusion.whiskerTensorRight_eq`: units.
* `FarTopology.Fusion.unit_conjApp`, `FarTopology.Fusion.mate_unit_conjApp`: units through the
  pentagonator.
* `FarTopology.Fusion.joinCell_inv`: the join as a mate.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}

/-- A unit tensored on the left is its image under the action by the object. -/
theorem whiskerTensorLeft_eq (X : B) {m n : B} {l : m ⟶ n} {r : n ⟶ m} (η : 𝟙 m ≅ l ≫ r) :
    MB.whiskerTensorLeft X η = ((regular MB).actBy X).mapUnitIso η := by
  rw [actBy_mapUnitIso_eq]
  ext
  simp [TensorAssociator.whiskerTensorLeft, Pseudofunctor.mapUnitIso, tensorator,
    TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso, unitors_inv_equal]
  rfl

/-- A unit tensored on the right is its image under the free pseudofunctor. -/
theorem whiskerTensorRight_eq (Z : B) {m n : B} {l : m ⟶ n} {r : n ⟶ m} (η : 𝟙 m ≅ l ≫ r) :
    MB.whiskerTensorRight η Z =
      ((regular MB).freePseudofunctor Z).mapUnitIso η := by
  ext
  change _ = (((regular MB).freePseudofunctor Z).mapId m).inv ≫
    ((regular MB).freePseudofunctor Z).map₂ η.hom ≫
    (((regular MB).freePseudofunctor Z).mapComp l r).hom
  simp only [ModuleTwoCategory.freePseudofunctor_map₂,
    ModuleTwoCategory.freePseudofunctor_mapComp]
  have hid : ((regular MB).freePseudofunctor Z).mapId m = MB.tensor.mapId (m, Z) :=
    Iso.ext (ModuleTwoCategory.freePseudofunctor_mapId _ _ _)
  rw [hid]
  simp [TensorAssociator.whiskerTensorRight, tensorator, TensorAssociator.tensorHomIso,
    TensorAssociator.tensorIdIso, unitors_inv_equal]
  change (MB.tensor.mapId (m, Z)).inv ≫
      MB.tensor.map₂ (f := 𝟙 m ×ₘ 𝟙 Z) (g := (l ≫ r) ×ₘ (𝟙 Z ≫ 𝟙 Z))
        (η.hom ×ₘ (ρ_ (𝟙 Z)).inv) ≫ _ =
    (MB.tensor.mapId (m, Z)).inv ≫ MB.tensor.map₂ _ ≫ MB.tensor.map₂ _ ≫ _
  refine congrArg (fun t => _ ≫ t) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (fun t => t ≫ _) ?_
  refine Eq.trans ?_ (MB.tensor.map₂_comp _ _)
  exact congrArg MB.tensor.map₂ (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)

variable (a b c d : B)

/-- The composite unit at the source of the pentagonator. -/
abbrev sourceUnit :=
  (MB.whiskerTensorRight (MB.assocUnitIso a b c) d).hom ⊗≫
    MB.tensorHom (MB.assocApp a b c) (𝟙 d) ◁
      ((MB.assocUnitIso a (MB.tensorObj b c) d).hom ⊗≫
        MB.assocApp a (MB.tensorObj b c) d ◁
          (MB.whiskerTensorLeft a (MB.assocUnitIso b c d)).hom ▷
            MB.assocInvApp a (MB.tensorObj b c) d ⊗≫
        𝟙 ((MB.assocApp a (MB.tensorObj b c) d ≫ MB.tensorHom (𝟙 a) (MB.assocApp b c d)) ≫
          MB.tensorHom (𝟙 a) (MB.assocInvApp b c d) ≫ MB.assocInvApp a (MB.tensorObj b c) d)) ▷
      MB.tensorHom (MB.assocInvApp a b c) (𝟙 d) ⊗≫
    𝟙 ((MB.tensorHom (MB.assocApp a b c) (𝟙 d) ≫ MB.assocApp a (MB.tensorObj b c) d ≫
        MB.tensorHom (𝟙 a) (MB.assocApp b c d)) ≫
      (MB.tensorHom (𝟙 a) (MB.assocInvApp b c d) ≫ MB.assocInvApp a (MB.tensorObj b c) d) ≫
        MB.tensorHom (MB.assocInvApp a b c) (𝟙 d))

/-- The composite unit at the target of the pentagonator. -/
abbrev targetUnitPair :=
  (MB.assocUnitIso (MB.tensorObj a b) c d).hom ⊗≫
    MB.assocApp (MB.tensorObj a b) c d ◁ (MB.assocUnitIso a b (MB.tensorObj c d)).hom ▷
      MB.assocInvApp (MB.tensorObj a b) c d ⊗≫
    𝟙 ((MB.assocApp (MB.tensorObj a b) c d ≫ MB.assocApp a b (MB.tensorObj c d)) ≫
      MB.assocInvApp a b (MB.tensorObj c d) ≫ MB.assocInvApp (MB.tensorObj a b) c d)

/-- **The pentagonator and its conjugate carry units to units.** -/
theorem unit_conjApp :
    sourceUnit a b c d ≫ (MB.pentagonator.app a b c d).hom ▷ _ ≫
        _ ◁ (MB.pentagonator.conjApp a b c d).hom = targetUnitPair (MB := MB) a b c d := by
  let adjR := MB.tensorAdjunction (MB.assocAdjunction a b c) (Bicategory.Adjunction.id d)
  let adjM := MB.assocAdjunction a (MB.tensorObj b c) d
  let adjL := MB.tensorAdjunction (Bicategory.Adjunction.id a) (MB.assocAdjunction b c d)
  have hQ := (adjR.comp (adjM.comp adjL)).left_triangle
  have huR : adjR.unit = (MB.whiskerTensorRight (MB.assocUnitIso a b c) d).hom :=
    tensorAdjunction_id_right_unit d _ _ rfl
  have heR : adjR.counit = (MB.whiskerTensorRight (MB.assocCounitIso a b c).symm d).inv :=
    tensorAdjunction_id_right_counit d _ _ rfl
  have huL : adjL.unit = (MB.whiskerTensorLeft a (MB.assocUnitIso b c d)).hom :=
    tensorAdjunction_id_left_unit a _ _ rfl
  have heL : adjL.counit = (MB.whiskerTensorLeft a (MB.assocCounitIso b c d).symm).inv :=
    tensorAdjunction_id_left_counit a _ _ rfl
  have hu₀ : adjM.unit = (MB.assocUnitIso a (MB.tensorObj b c) d).hom := rfl
  have he₀ : adjM.counit = (MB.assocCounitIso a (MB.tensorObj b c) d).hom := rfl
  simp only [Bicategory.leftZigzag, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    Bicategory.Adjunction.compCounit, huR, heR, huL, heL, hu₀, he₀] at hQ
  refine core_unit_conjugate (MB.pentagonator.app a b c d) (sourceUnit a b c d)
    (𝟙 (((MB.tensorHom (𝟙 a) (MB.assocInvApp b c d) ≫ MB.assocInvApp a (MB.tensorObj b c) d) ≫
        MB.tensorHom (MB.assocInvApp a b c) (𝟙 d)) ≫ MB.tensorHom (MB.assocApp a b c) (𝟙 d) ≫
        MB.assocApp a (MB.tensorObj b c) d ≫ MB.tensorHom (𝟙 a) (MB.assocApp b c d)) ⊗≫
      (MB.tensorHom (𝟙 a) (MB.assocInvApp b c d) ≫ MB.assocInvApp a (MB.tensorObj b c) d) ◁
        (MB.whiskerTensorRight (MB.assocCounitIso a b c).symm d).inv ▷
        (MB.assocApp a (MB.tensorObj b c) d ≫ MB.tensorHom (𝟙 a) (MB.assocApp b c d)) ⊗≫
      MB.tensorHom (𝟙 a) (MB.assocInvApp b c d) ◁
          (MB.assocCounitIso a (MB.tensorObj b c) d).hom ▷
          MB.tensorHom (𝟙 a) (MB.assocApp b c d) ⊗≫
      (MB.whiskerTensorLeft a (MB.assocCounitIso b c d).symm).inv) _ ?_ _ ?_
  · refine Eq.trans ?_ hQ
    dsimp only [sourceUnit]
    bicategory
  · rw [conjApp_hom_eq]
    dsimp only [conjSource, targetUnitPair]
    bicategory

/-- **The left mate after a unit is the conjugate between units.** -/
theorem mate_unit_conjApp :
    𝟙 (MB.tensorHom (MB.assocInvApp a b c) (𝟙 d)) ⊗≫
        MB.tensorHom (MB.assocInvApp a b c) (𝟙 d) ◁
          (MB.assocUnitIso (MB.tensorObj a b) c d).hom ⊗≫
        MB.pentagonator.leftMate a b c d ▷ MB.assocInvApp (MB.tensorObj a b) c d ⊗≫
        𝟙 (MB.assocApp a (MB.tensorObj b c) d ≫ MB.tensorHom (𝟙 a) (MB.assocApp b c d) ≫
          MB.assocInvApp a b (MB.tensorObj c d) ≫ MB.assocInvApp (MB.tensorObj a b) c d) =
      𝟙 _ ⊗≫ (MB.assocUnitIso a (MB.tensorObj b c) d).hom ▷
          MB.tensorHom (MB.assocInvApp a b c) (𝟙 d) ⊗≫
        MB.assocApp a (MB.tensorObj b c) d ◁
          (MB.whiskerTensorLeft a (MB.assocUnitIso b c d)).hom ▷
          (MB.assocInvApp a (MB.tensorObj b c) d ≫ MB.tensorHom (MB.assocInvApp a b c) (𝟙 d)) ⊗≫
        (MB.assocApp a (MB.tensorObj b c) d ≫ MB.tensorHom (𝟙 a) (MB.assocApp b c d)) ◁
          (MB.pentagonator.conjApp a b c d).hom ⊗≫ 𝟙 _ := by
  let adjR := MB.tensorAdjunction (MB.assocAdjunction a b c) (Bicategory.Adjunction.id d)
  have hR := adjR.right_triangle
  have huR : adjR.unit = (MB.whiskerTensorRight (MB.assocUnitIso a b c) d).hom :=
    tensorAdjunction_id_right_unit d _ _ rfl
  have heR : adjR.counit = (MB.whiskerTensorRight (MB.assocCounitIso a b c).symm d).inv :=
    tensorAdjunction_id_right_counit d _ _ rfl
  simp only [Bicategory.rightZigzag, huR, heR] at hR
  have h := core_mate_unit (MB.pentagonator.app a b c d)
    (MB.assocUnitIso (MB.tensorObj a b) c d).hom (MB.assocUnitIso a b (MB.tensorObj c d)).hom
    (MB.whiskerTensorRight (MB.assocUnitIso a b c) d).hom
    (MB.whiskerTensorRight (MB.assocCounitIso a b c).symm d).inv
    (MB.assocUnitIso a (MB.tensorObj b c) d).hom
    (MB.whiskerTensorLeft a (MB.assocUnitIso b c d)).hom hR
    (MB.pentagonator.conjApp a b c d).hom (unit_conjApp a b c d)
  simp only [Pentagonator.leftMate]
  refine Eq.trans ?_ (h.trans ?_) <;> bicategory

/-- **The inverse of the join of three is the right mate between cancellations.** -/
theorem joinCell_inv :
    (joinCell (regular MB) a b c d).inv =
      𝟙 (MB.tensorHom (𝟙 a) (MB.assocInvApp b c d) ≫ MB.assocInvApp a (MB.tensorObj b c) d) ⊗≫
        (MB.assocCounitIso a b (MB.tensorObj c d)).inv ▷
          (MB.tensorHom (𝟙 a) (MB.assocInvApp b c d) ≫ MB.assocInvApp a (MB.tensorObj b c) d) ⊗≫
        MB.assocInvApp a b (MB.tensorObj c d) ◁ MB.pentagonator.rightMate a b c d ▷
          MB.assocInvApp a (MB.tensorObj b c) d ⊗≫
        (MB.assocInvApp a b (MB.tensorObj c d) ≫ MB.assocInvApp (MB.tensorObj a b) c d ≫
          MB.tensorHom (MB.assocApp a b c) (𝟙 d)) ◁
            (MB.assocUnitIso a (MB.tensorObj b c) d).inv ⊗≫
        𝟙 (MB.assocInvApp a b (MB.tensorObj c d) ≫ MB.assocInvApp (MB.tensorObj a b) c d ≫
          MB.tensorHom (MB.assocApp a b c) (𝟙 d)) := by
  let E := MB.assocInvApp a b (MB.tensorObj c d)
  let E' := MB.assocInvApp (MB.tensorObj a b) c d
  let Q := MB.tensorHom (MB.assocApp a b c) (𝟙 d)
  let P := MB.tensorHom (𝟙 a) (MB.assocInvApp b c d) ≫ MB.assocInvApp a (MB.tensorObj b c) d
  let J : E ≫ E' ≫ Q ≅ P := (α_ E E' Q).symm ≪≫
    whiskerRightIso (MB.pentagonator.conjApp a b c d).symm Q ≪≫ α_ P _ Q ≪≫
    whiskerLeftIso P (MB.whiskerTensorRight (MB.assocCounitIso a b c).symm d).symm ≪≫ ρ_ P
  have hJ : joinCell (regular MB) a b c d = J := by
    dsimp only [J]
    rw [whiskerTensorRight_eq]
    rfl
  rw [hJ]
  let X : P ⟶ E ≫ E' ≫ Q :=
    𝟙 P ⊗≫ (MB.assocCounitIso a b (MB.tensorObj c d)).inv ▷ P ⊗≫
      E ◁ MB.pentagonator.rightMate a b c d ▷ MB.assocInvApp a (MB.tensorObj b c) d ⊗≫
      (E ≫ E' ≫ Q) ◁ (MB.assocUnitIso a (MB.tensorObj b c) d).inv ⊗≫ 𝟙 (E ≫ E' ≫ Q)
  change J.inv = X
  apply Iso.inv_ext
  simp only [J, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (MB.pentagonator.conjApp a b c d).inv ▷ Q ⊗≫
          (𝟙 ((P ≫ MB.tensorHom (MB.assocInvApp a b c) (𝟙 d)) ≫ Q) ⊗≫
            P ◁ (MB.whiskerTensorRight (MB.assocCounitIso a b c).symm d).inv ⊗≫
            (MB.assocCounitIso a b (MB.tensorObj c d)).inv ▷ P ⊗≫
            E ◁ MB.pentagonator.rightMate a b c d ▷ MB.assocInvApp a (MB.tensorObj b c) d ⊗≫
            (E ≫ E' ≫ Q) ◁ (MB.assocUnitIso a (MB.tensorObj b c) d).inv ⊗≫
            𝟙 ((E ≫ E') ≫ Q)) ⊗≫ 𝟙 _ := by dsimp only [X]; bicategory
    _ = 𝟙 _ ⊗≫ ((MB.pentagonator.conjApp a b c d).inv ≫
          (MB.pentagonator.conjApp a b c d).hom) ▷ Q ⊗≫ 𝟙 _ := by
      rw [comp_whiskerRight, rightMate_conjApp]
      dsimp only [P, Q, E, E']
      bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A unit followed by a join is its mate. -/
theorem core_joinMate {C : Type*} [Bicategory C] {k₁ k p₆ w₆ : C} {a₂ : k₁ ⟶ k} {j' : k ⟶ k₁}
    {Rx : k ⟶ p₆} {r₉ : p₆ ⟶ w₆} {Y : k₁ ⟶ w₆} (u' : 𝟙 k₁ ≅ a₂ ≫ j') (K : j' ≫ a₂ ≅ 𝟙 k)
    (htri : u'.hom ▷ a₂ ⊗≫ a₂ ◁ K.hom = (λ_ a₂).hom ≫ (ρ_ a₂).inv) (J : j' ≫ Y ≅ Rx ≫ r₉)
    (Z : (a₂ ≫ Rx) ≫ r₉ ⟶ Y)
    (hJ : J.inv = 𝟙 (Rx ≫ r₉) ⊗≫ K.inv ▷ (Rx ≫ r₉) ⊗≫ j' ◁ Z ⊗≫ 𝟙 (j' ≫ Y)) :
    𝟙 (a₂ ≫ j' ≫ Y) ⊗≫ a₂ ◁ J.hom ⊗≫ Z ⊗≫ 𝟙 Y =
      𝟙 (a₂ ≫ j' ≫ Y) ⊗≫ u'.inv ▷ Y ⊗≫ 𝟙 Y := by
  have h' : a₂ ◁ K.inv ⊗≫ u'.inv ▷ a₂ = (ρ_ a₂).hom ≫ (λ_ a₂).inv := by
    calc
      _ = 𝟙 (a₂ ≫ 𝟙 k) ⊗≫ ((λ_ a₂).hom ≫ (ρ_ a₂).inv) ⊗≫ a₂ ◁ K.inv ⊗≫ u'.inv ▷ a₂ ⊗≫
            𝟙 (𝟙 k₁ ≫ a₂) := by bicategory
      _ = 𝟙 (a₂ ≫ 𝟙 k) ⊗≫ u'.hom ▷ a₂ ⊗≫ a₂ ◁ (K.hom ≫ K.inv) ⊗≫ u'.inv ▷ a₂ ⊗≫
            𝟙 (𝟙 k₁ ≫ a₂) := by rw [← htri]; bicategory
      _ = 𝟙 (a₂ ≫ 𝟙 k) ⊗≫ (u'.hom ≫ u'.inv) ▷ a₂ ⊗≫ 𝟙 (𝟙 k₁ ≫ a₂) := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ a₂ ◁ J.hom ⊗≫ (a₂ ◁ K.inv ⊗≫ u'.inv ▷ a₂) ▷ (Rx ≫ r₉) ⊗≫ Z ⊗≫ 𝟙 Y := by
      rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ a₂ ◁ J.hom ⊗≫ (a₂ ◁ K.inv) ▷ (Rx ≫ r₉) ⊗≫
          (u'.inv ▷ ((a₂ ≫ Rx) ≫ r₉) ≫ 𝟙 k₁ ◁ Z) ⊗≫ 𝟙 Y := by bicategory
    _ = 𝟙 _ ⊗≫ a₂ ◁ J.hom ⊗≫
          a₂ ◁ (𝟙 (Rx ≫ r₉) ⊗≫ K.inv ▷ (Rx ≫ r₉) ⊗≫ j' ◁ Z ⊗≫ 𝟙 (j' ≫ Y)) ⊗≫
          u'.inv ▷ Y ⊗≫ 𝟙 Y := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ a₂ ◁ (J.hom ≫ J.inv) ⊗≫ u'.inv ▷ Y ⊗≫ 𝟙 Y := by rw [← hJ]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end FarTopology.Fusion

end
