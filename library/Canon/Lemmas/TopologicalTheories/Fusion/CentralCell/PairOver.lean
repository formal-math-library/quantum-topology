/-
The comparison of two successive actions over the hexagonator.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairComparison
import Canon.Lemmas.Bicategory.OverCoherence
import Canon.Lemmas.Bicategory.OverPasting
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Frames

/-!
# The comparison of two successive actions over the hexagonator

Read over the acting bicategory, the comparison of alpha induction at `x` and `y` with alpha
induction at `x ⊗ y` is the hexagonator at `(c, x, y)` solved for the braiding at `(c, x ⊗ y)`.

* `FarTopology.Fusion.endOver`, `FarTopology.Fusion.frameOver`: squares over identities.
* `FarTopology.Fusion.pairBase`: the 2-cell of the acting bicategory.
* `FarTopology.Fusion.overCell_pairComparison_base`: the comparison lies over it.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : B ⥤ᵖ D)

/-- An end read in the image lies over an identity. -/
abbrev endOver {z : D} {X : B} (e : z ⟶ F.obj X) : e ≫ 𝟙 (F.obj X) ≅ e ≫ F.map (𝟙 X) :=
  whiskerLeftIso e (F.mapId X).symm

/-- The first factor of an end lies over an identity. -/
abbrev frameOver {z w : D} {X : B} (x : z ⟶ w) (y : w ⟶ F.obj X) :
    x ≫ y ≅ (x ≫ y) ≫ F.map (𝟙 X) :=
  (ρ_ (x ≫ y)).symm ≪≫ endOver F (x ≫ y)

variable {F}

/-- The image of the inverse left unitor of an identity. -/
theorem map₂_leftUnitor_inv_id (X : B) :
    F.map₂ (λ_ (𝟙 X)).inv = (λ_ (F.map (𝟙 X))).inv ≫ (F.mapId X).inv ▷ F.map (𝟙 X) ≫
      (F.mapComp (𝟙 X) (𝟙 X)).inv := by
  rw [← cancel_mono (F.map₂ (λ_ (𝟙 X)).hom), ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id,
    F.map₂_left_unitor]
  simp

/-- An end lies over an end split in two. -/
theorem overCell_endOver_comp {z w : D} {X : B} (x : z ⟶ w) (y : w ⟶ F.obj X) :
    F.OverCell (endOver F (x ≫ y)) (F.compOver (frameOver F x y) (endOver F y))
      (𝟙 (x ≫ y)) (λ_ (𝟙 X)).inv := by
  simp only [Pseudofunctor.OverCell, LegsComm, Pseudofunctor.compOver, sqVPaste, endOver,
    frameOver, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    map₂_leftUnitor_inv_id]
  calc
    _ = 𝟙 _ ⊗≫ (x ≫ y) ◁ ((F.mapId X).inv ≫ (λ_ (F.map (𝟙 X))).inv) ⊗≫
          (x ≫ y) ◁ ((F.mapId X).inv ▷ F.map (𝟙 X) ≫ (F.mapComp (𝟙 X) (𝟙 X)).inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by bicategory

/-- A square pasted from two lies over the second after the first. -/
theorem overCell_pasteNat_frame {z z' w w' : D} {X Y : B} {u : z ⟶ z'} {x : z ⟶ w}
    {x' : z' ⟶ w'} {v : w ⟶ w'} {y : w ⟶ F.obj X} {y' : w' ⟶ F.obj Y} {g : X ⟶ Y}
    (n : u ≫ x' ≅ x ≫ v) (m : v ≫ y' ≅ y ≫ F.map g) :
    F.OverCell (F.compOver (pasteNat n m) (frameOver F x' y'))
      (F.compOver (frameOver F x y) m) n.hom ((ρ_ g).hom ≫ (λ_ g).inv) := by
  have h : F.map₂ (λ_ g).inv = (λ_ (F.map g)).inv ≫ (F.mapId X).inv ▷ F.map g ≫
      (F.mapComp (𝟙 X) g).inv := by
    rw [← cancel_mono (F.map₂ (λ_ g).hom), ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id,
      F.map₂_left_unitor]
    simp
  simp only [Pseudofunctor.OverCell, LegsComm, Pseudofunctor.compOver, sqVPaste, endOver,
    frameOver, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    F.map₂_comp, F.map₂_right_unitor, h]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((u ≫ x' ≫ y') ◁ (F.mapId Y).inv ≫
            (𝟙 _ ⊗≫ n.hom ▷ y' ⊗≫ x ◁ m.hom ⊗≫ 𝟙 ((x ≫ y) ≫ F.map g)) ▷ F.map (𝟙 Y)) ⊗≫
          (x ≫ y) ◁ (((F.mapComp g (𝟙 Y)).inv ≫ (F.mapComp g (𝟙 Y)).hom) ≫
            F.map g ◁ (F.mapId Y).hom) ⊗≫
          (x ≫ y) ◁ ((F.mapId X).inv ▷ F.map g ≫ (F.mapComp (𝟙 X) g).inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ y' ⊗≫ x ◁ m.hom ⊗≫
          (x ≫ y) ◁ F.map g ◁ ((F.mapId Y).inv ≫ (F.mapId Y).hom) ⊗≫
          (x ≫ y) ◁ ((F.mapId X).inv ▷ F.map g ≫ (F.mapComp (𝟙 X) g).inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.inv_hom_id, Category.id_comp]
      bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An image of a 2-morphism between composites of three lies over it. -/
theorem overCell_mapIso3_base {a b c d b' c' : B} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    {f' : a ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d} (X : f ≫ g ≫ h ≅ f' ≫ g' ≫ h') :
    F.OverCell (F.compOver (idNat (F.map f)) (F.compOver (idNat (F.map g)) (idNat (F.map h))))
      (F.compOver (idNat (F.map f')) (F.compOver (idNat (F.map g')) (idNat (F.map h'))))
      (mapIso3 F X).hom X.hom := by
  simp only [mapIso3, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  simp only [Pseudofunctor.OverCell, LegsComm, Pseudofunctor.compOver, sqVPaste, idNat,
    Pseudofunctor.mapComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ F.map f ◁ (F.mapComp g h).inv ⊗≫ (F.mapComp f (g ≫ h)).inv ⊗≫
          F.map₂ X.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F.map f ◁ (F.mapComp g h).inv ⊗≫ (F.mapComp f (g ≫ h)).inv ⊗≫
          F.map₂ X.hom ⊗≫ ((F.mapComp f' (g' ≫ h')).hom ≫ (F.map f' ◁ ((F.mapComp g' h').hom ≫
            (F.mapComp g' h').inv)) ≫ (F.mapComp f' (g' ≫ h')).inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id (F.mapComp g' h'), whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
      bicategory
    _ = _ := by bicategory

/-- A cancelling pair under a pseudofunctor lies over the pair. -/
theorem overCell_mapCounit {a b : B}
    {f : a ⟶ b} {g : b ⟶ a} (e : f ≫ g ≅ 𝟙 a) :
    F.OverCell (F.compOver (idNat (F.map f)) (idNat (F.map g))) (F.idOver (𝟙 (F.obj a)))
      (F.mapUnitIso e.symm).inv e.hom := by
  have h := ((F.overCell_mapComp f g).inv (s := Iso.refl (f ≫ g))).comp
    ((F.overCell_map₂ e.hom).comp (F.overCell_mapId a))
  refine LegsComm.of_eq h ?_ ?_
  · simp only [Pseudofunctor.mapUnitIso, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
      Category.assoc]
  · simp

/-- Joining along a comparison and cancelling a pair lies over the cancelled pair. -/
theorem overCell_joinCore {z t w : D} {X W : B} {x : z ⟶ t} {y : t ⟶ F.obj X} {i : z ⟶ w}
    {l : w ⟶ F.obj W} {a : X ⟶ W} {b : W ⟶ X} (κ : (x ≫ y) ≫ F.map a ≅ i ≫ l)
    (c : a ≫ b ≅ 𝟙 X) :
    F.OverCell (F.compOver κ.symm (F.compOver (endOver F l) (idNat (F.map b))))
      (F.compOver (frameOver F x y) (endOver F y))
      ((α_ i l (F.map b)).symm ≪≫ whiskerRightIso κ.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (F.mapUnitIso c.symm).symm ≪≫ ρ_ _).hom
      (a ◁ (λ_ b).hom ≫ c.hom ≫ (λ_ (𝟙 X)).inv) := by
  have h := (Pseudofunctor.OverCell.associator_inv κ.symm (endOver F l) (idNat (F.map b))).comp <|
    ((overCell_square (F := F) κ.symm).whiskerRight (idNat (F.map b))).comp <|
    (Pseudofunctor.OverCell.associator_hom (endOver F (x ≫ y)) (idNat (F.map a))
      (idNat (F.map b))).comp <|
    ((overCell_mapCounit c).whiskerLeft (endOver F (x ≫ y))).comp <|
    (Pseudofunctor.OverCell.rightUnitor_hom (endOver F (x ≫ y))).comp (overCell_endOver_comp x y)
  refine LegsComm.of_eq h ?_ (congrArg F.map₂ ?_)
  · simp
  · bicategory

variable (F) in
/-- A commutation followed by cancelled joins, as a square between ends. -/
abbrev twistSquare {z z' w w' : D} {Z Z' W W' : B} {a : Z ⟶ W} {a' : Z' ⟶ W'} {b' : W' ⟶ Z'}
    {g : W ⟶ W'} {e : z ⟶ F.obj Z} {e' : z' ⟶ F.obj Z'} {t : z ⟶ z'} {i : z ⟶ w}
    {i' : z' ⟶ w'} {h : w ⟶ w'} {l : w ⟶ F.obj W} {l' : w' ⟶ F.obj W'}
    (n₁ : t ≫ i' ≅ i ≫ h) (n₂ : h ≫ l' ≅ l ≫ F.map g) (κ : e ≫ F.map a ≅ i ≫ l)
    (κ' : e' ≫ F.map a' ≅ i' ≫ l') (cu : a' ≫ b' ≅ 𝟙 Z') :
    t ≫ e' ≅ e ≫ F.map ((a ≫ g) ≫ b') :=
  whiskerLeftIso t ((ρ_ _).symm ≪≫ whiskerLeftIso _ (F.mapUnitIso cu.symm) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso κ' _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (pasteNat n₁ n₂ ≪≫ whiskerRightIso κ.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (F.mapComp a g).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (F.mapComp (a ≫ g) b').symm

/-- The commutation of a join lies over the cancelled join. -/
theorem overCell_twistSquare {z z' w w' : D} {Z Z' W W' : B} {a : Z ⟶ W} {a' : Z' ⟶ W'}
    {b' : W' ⟶ Z'} {g : W ⟶ W'} {e : z ⟶ F.obj Z} {e' : z' ⟶ F.obj Z'} {t : z ⟶ z'}
    {i : z ⟶ w} {i' : z' ⟶ w'} {h : w ⟶ w'} {l : w ⟶ F.obj W} {l' : w' ⟶ F.obj W'}
    (n₁ : t ≫ i' ≅ i ≫ h) (n₂ : h ≫ l' ≅ l ≫ F.map g) (κ : e ≫ F.map a ≅ i ≫ l)
    (κ' : e' ≫ F.map a' ≅ i' ≫ l') (cu : a' ≫ b' ≅ 𝟙 Z') (un : 𝟙 W' ≅ b' ≫ a')
    (tri : (F.mapUnitIso cu.symm).hom ▷ F.map a' ⊗≫ F.map a' ◁ (F.mapUnitIso un).inv =
      𝟙 (𝟙 (F.obj Z') ≫ F.map a') ⊗≫ 𝟙 (F.map a' ≫ 𝟙 (F.obj W'))) :
    F.OverCell (F.compOver (twistSquare F n₁ n₂ κ κ' cu) κ'.symm) (F.compOver κ.symm n₂) n₁.hom
      ((α_ (a ≫ g) b' a').hom ≫ (a ≫ g) ◁ un.inv ≫ (ρ_ (a ≫ g)).hom) := by
  let U := (F.mapUnitIso cu.symm).hom
  let V := (F.mapUnitIso un).inv
  let X : (t ≫ i' ≫ l' : z ⟶ F.obj W') ⟶ e ≫ F.map (a ≫ g) :=
    𝟙 _ ⊗≫ n₁.hom ▷ l' ⊗≫ i ◁ n₂.hom ⊗≫ κ.inv ▷ F.map g ⊗≫
      e ◁ (F.mapComp a g).inv ⊗≫ 𝟙 _
  have hm : F.map₂ ((α_ (a ≫ g) b' a').hom ≫ (a ≫ g) ◁ un.inv ≫ (ρ_ (a ≫ g)).hom) =
      (F.mapComp ((a ≫ g) ≫ b') a').hom ≫
        (F.mapComp (a ≫ g) b').hom ▷ F.map a' ≫ (α_ _ _ _).hom ≫
        F.map (a ≫ g) ◁ V ≫ (ρ_ _).hom := by
    simp only [V, Pseudofunctor.mapUnitIso, Iso.trans_inv, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_inv, F.map₂_comp, F.map₂_associator, F.map₂_whisker_left,
      F.map₂_right_unitor, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
  unfold Pseudofunctor.OverCell LegsComm
  rw [hm]
  simp only [Pseudofunctor.compOver, sqVPaste, twistSquare, pasteNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ t ◁ κ'.inv ⊗≫ t ◁ e' ◁ (U ▷ F.map a') ⊗≫
          t ◁ κ'.hom ▷ (F.map b' ≫ F.map a') ⊗≫
          (X ▷ (F.map b' ≫ F.map a')) ⊗≫
          e ◁ (((F.mapComp (a ≫ g) b').inv ▷ F.map a' ≫ ((F.mapComp ((a ≫ g) ≫ b') a').inv ≫
            (F.mapComp ((a ≫ g) ≫ b') a').hom)) ≫ (F.mapComp (a ≫ g) b').hom ▷ F.map a') ⊗≫
          (e ≫ F.map (a ≫ g)) ◁ V ⊗≫ 𝟙 _ := by
      dsimp only [U, V, X]; bicategory
    _ = 𝟙 _ ⊗≫ t ◁ κ'.inv ⊗≫ t ◁ e' ◁ (U ▷ F.map a') ⊗≫
          t ◁ κ'.hom ▷ (F.map b' ≫ F.map a') ⊗≫
          (X ▷ (F.map b' ≫ F.map a') ≫ (e ≫ F.map (a ≫ g)) ◁ V) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Category.comp_id, inv_hom_whiskerRight]
      bicategory
    _ = 𝟙 _ ⊗≫ t ◁ κ'.inv ⊗≫ t ◁ e' ◁ (U ▷ F.map a') ⊗≫
          t ◁ (κ'.hom ▷ (F.map b' ≫ F.map a') ≫ (i' ≫ l') ◁ V) ⊗≫ X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ t ◁ κ'.inv ⊗≫ (t ≫ e') ◁ (U ▷ F.map a' ⊗≫ F.map a' ◁ V) ⊗≫
          t ◁ κ'.hom ⊗≫ X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ t ◁ (κ'.inv ≫ κ'.hom) ⊗≫ X ⊗≫ 𝟙 _ := by
      rw [show U ▷ F.map a' ⊗≫ F.map a' ◁ V = _ from tri]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; dsimp only [X]; bicategory

/-- The image of a triangle. -/
theorem map_triangle {Z W : B} {a : Z ⟶ W} {b : W ⟶ Z} (cu : a ≫ b ≅ 𝟙 Z) (un : 𝟙 W ≅ b ≫ a)
    (adj : Bicategory.Adjunction a b) (hu : adj.unit = cu.inv) (hc : adj.counit = un.inv) :
    (F.mapUnitIso cu.symm).hom ▷ F.map a ⊗≫ F.map a ◁ (F.mapUnitIso un).inv =
      𝟙 (𝟙 (F.obj Z) ≫ F.map a) ⊗≫ 𝟙 (F.map a ≫ 𝟙 (F.obj W)) := by
  have h := (F.mapAdjunction adj).left_triangle
  simp only [leftZigzag, Pseudofunctor.mapAdjunction, hu, hc] at h
  simp only [Pseudofunctor.mapUnitIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rw [h]
  bicategory

end Plain

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- Two nested inverse associativities read bracketed to the right. -/
abbrev overNested (p q r : C) (m : M) :=
  frameOver (A.freePseudofunctor m) (A.actHom (𝟙 p) (actInvApp A q r m))
    (actInvApp A p (MC.tensorObj q r) m)

/-- The square of the two commutations followed by joining. -/
abbrev overPairSource (β : Braiding MC.toTensorAssociator) (c x y : C) (m : M) :=
  (A.freePseudofunctor m).compOver
    ((A.freePseudofunctor m).compOver (overTwistFirst A β c x y m)
      (overActBy x (overTwist A β c y m)))
    (overJoin A x y c m)

/-- The square of joining followed by the commutation. -/
abbrev overPairTarget (β : Braiding MC.toTensorAssociator) (c x y : C) (m : M) :=
  (A.freePseudofunctor m).compOver (overNested A c x y m)
    (overTwist A β c (MC.tensorObj x y) m)

/-- The hexagonator solved for the braiding at `(c, x ⊗ y)`. -/
def pairBase (c x y : C) :
    ((((MC.assocInvApp c x y ≫ MC.tensorHom (β.bApp c x) (𝟙 y)) ≫ MC.assocApp x c y) ≫
        MC.tensorHom (𝟙 x) (β.bApp c y)) ≫ MC.assocInvApp x y c) ⟶
      𝟙 _ ≫ β.bApp c (MC.tensorObj x y) :=
  𝟙 _ ⊗≫ (H.hexR₁ c x y).inv ⊗≫ 𝟙 _

/-- The square over the source of both sides of the first hexagon law. -/
abbrev overHexagonSource (β : Braiding MC.toTensorAssociator) (a b d : C) (m : M) :=
  (A.freePseudofunctor m).compOver (overJoin A a b d m)
    ((A.freePseudofunctor m).compOver
      (endOver (A.freePseudofunctor m) (actInvApp A (MC.tensorObj a b) d m))
      ((A.freePseudofunctor m).compOver
        (idNat ((A.freePseudofunctor m).map (MC.tensorHom (β.bApp a b) (𝟙 d))))
        ((A.freePseudofunctor m).compOver
          (idNat ((A.freePseudofunctor m).map (MC.assocApp b a d)))
          (idNat ((A.freePseudofunctor m).map (MC.tensorHom (𝟙 b) (β.bApp a d)))))))

/-- The square of two nested inverse associativities. -/
abbrev overNestedEnd (p q r : C) (m : M) :=
  (A.freePseudofunctor m).compOver (overNested A p q r m)
    (endOver (A.freePseudofunctor m) (actInvApp A p (MC.tensorObj q r) m))

/-- The square of the associator after an inverse associativity. -/
abbrev overPost (b d a : C) (m : M) :=
  (A.freePseudofunctor m).compOver
    (endOver (A.freePseudofunctor m) (actInvApp A (MC.tensorObj b d) a m))
    (idNat ((A.freePseudofunctor m).map (MC.assocApp b d a)))

variable (a b d : C) (m : M)

/-- Joining three lies over cancelling the associator. -/
theorem overCell_joinCell_base :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver (overJoin A a b d m)
        ((A.freePseudofunctor m).compOver
          (endOver (A.freePseudofunctor m) (actInvApp A (MC.tensorObj a b) d m))
          (idNat ((A.freePseudofunctor m).map (MC.assocApp a b d)))))
      (overNestedEnd A a b d m) (joinCell A a b d m).hom
      (MC.assocInvApp a b d ◁ (λ_ _).hom ≫ (MC.assocCounitIso a b d).hom ≫ (λ_ _).inv) :=
  overCell_joinCore (F := A.freePseudofunctor m) (actConj A a b d m) (MC.assocCounitIso a b d)

/-- A commutation lies over its braiding. -/
theorem overCell_commuteJoin_base :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver (overTwist A β a b m)
        (endOver (A.freePseudofunctor m) (actInvApp A b a m)))
      ((A.freePseudofunctor m).compOver
        (endOver (A.freePseudofunctor m) (actInvApp A a b m))
        (idNat ((A.freePseudofunctor m).map (β.bApp a b))))
      (commuteJoin A β a b m).hom ((ρ_ (β.bApp a b)).hom ≫ (λ_ (β.bApp a b)).inv) :=
  overCell_square (F := A.freePseudofunctor m) (overTwist A β a b m)

/-- A commutation of the outer two of three lies over the braiding. -/
theorem overCell_commuteJoin_first :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver (overTwistFirst A β a b d m) (overJoin A b a d m))
      ((A.freePseudofunctor m).compOver (overJoin A a b d m) (overActHom A (β.bApp a b) d m))
      (commuteJoin A β a b (A.actObj d m)).hom
      ((α_ _ _ _).hom ≫ (MC.assocInvApp a b d ≫ MC.tensorHom (β.bApp a b) (𝟙 d)) ◁
        (MC.assocUnitIso b a d).inv ≫ (ρ_ _).hom) :=
  overCell_twistSquare (F := A.freePseudofunctor m) (braidCancel A β a b (A.actObj d m))
    (actInvIdNat A (β.bApp a b) d m)
    (actConj A a b d m) (actConj A b a d m) (MC.assocCounitIso b a d) (MC.assocUnitIso b a d)
    (map_triangle _ _ (MC.assocInvAdjunction b a d) rfl rfl)

/-- A commutation under the action of an object lies over the tensor of the braiding. -/
theorem overCell_actCommuteJoin_base :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver (overActBy b (overTwist A β a d m))
        (overNested A b d a m))
      ((A.freePseudofunctor m).compOver (overNested A b a d m)
        (actInvMidNat A b (β.bApp a d) m))
      (actCommuteJoin A β b a d m).hom
      ((ρ_ (MC.tensorHom (𝟙 b) (β.bApp a d))).hom ≫
        (λ_ (MC.tensorHom (𝟙 b) (β.bApp a d))).inv) :=
  overCell_pasteNat_frame (F := A.freePseudofunctor m) (actCommuteJoin A β b a d m)
    (actInvMidNat A b (β.bApp a d) m)

section Hexagon

-- The squares over identities are bracketed like the other squares.
attribute [local instance 1100] BicategoricalCoherence.refl BicategoricalCoherence.whiskerLeft
  BicategoricalCoherence.whiskerRight BicategoricalCoherence.assoc BicategoricalCoherence.assoc'

-- The coherence of squares over squares is found up to unfolding the ends.
set_option backward.isDefEq.respectTransparency false in
/-- Joining first lies over the hexagonator. -/
theorem overCell_hexagonJoined_base :
    (A.freePseudofunctor m).OverCell (overHexagonSource A β a b d m)
      ((A.freePseudofunctor m).compOver (overPairTarget A β a b d m) (overPost A b d a m))
      (hexagonJoined A H a b d m).hom
      (whiskerLeftIso _ (whiskerLeftIso _ (H.hexR a b d).symm) ≪⊗≫
        whiskerRightIso (whiskerLeftIso _ (λ_ (MC.assocApp a b d)) ≪≫ MC.assocCounitIso a b d ≪≫
            (λ_ (𝟙 (MC.tensorObj a (MC.tensorObj b d)))).symm)
          (β.bApp a (MC.tensorObj b d) ≫ MC.assocApp b d a) ≪⊗≫
        whiskerLeftIso (𝟙 _) (whiskerRightIso
          (ρ_ (β.bApp a (MC.tensorObj b d)) ≪≫ (λ_ (β.bApp a (MC.tensorObj b d))).symm).symm
          (MC.assocApp b d a)) ≪⊗≫ Iso.refl _).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
    (((Pseudofunctor.OverCell.inv (overCell_mapIso3_base (F := A.freePseudofunctor m)
        (H.hexR a b d))).whiskerLeft
      (endOver (A.freePseudofunctor m) (actInvApp A (MC.tensorObj a b) d m))).whiskerLeft
        (F := A.freePseudofunctor m) (overJoin A a b d m))
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      ((overCell_joinCell_base A a b d m).whiskerRight
        ((A.freePseudofunctor m).compOver
          (idNat ((A.freePseudofunctor m).map (β.bApp a (MC.tensorObj b d))))
          (idNat ((A.freePseudofunctor m).map (MC.assocApp b d a)))))
      (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
        (((Pseudofunctor.OverCell.inv (t := commuteJoin A β a (MC.tensorObj b d) m)
          (s := ρ_ _ ≪≫ (λ_ _).symm)
          (overCell_commuteJoin_base A a (MC.tensorObj b d) m)).whiskerRight
            (idNat ((A.freePseudofunctor m).map (MC.assocApp b d a)))).whiskerLeft
              (F := A.freePseudofunctor m) (overNested A a b d m))
        (Pseudofunctor.OverCell.refl _)))

-- The coherence of squares over squares is found up to unfolding the ends.
set_option backward.isDefEq.respectTransparency false in
/-- Commuting twice lies over the two braidings. -/
theorem overCell_hexagonSplit_of
    {P₁ : MC.tensorObj a (MC.tensorObj b d) ⟶ MC.tensorObj b (MC.tensorObj a d)}
    (T₁ : moduleActApp A β b a (A.actObj d m) ≫ frameRight A b a d m ≅
      frameRight A a b d m ≫ (A.freePseudofunctor m).map P₁)
    (S₁ : P₁ ≫ MC.assocInvApp b a d ≅
      MC.assocInvApp a b d ≫ MC.tensorHom (β.bApp a b) (𝟙 d))
    (h₁ : (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver T₁ (overJoin A b a d m))
      ((A.freePseudofunctor m).compOver (overJoin A a b d m) (overActHom A (β.bApp a b) d m))
      (commuteJoin A β a b (A.actObj d m)).hom S₁.hom) :
    (A.freePseudofunctor m).OverCell (overHexagonSource A β a b d m)
      ((A.freePseudofunctor m).compOver
        ((A.freePseudofunctor m).compOver T₁
          (overActBy b (overTwist A β a d m)))
        (overNestedEnd A b d a m))
      (hexagonSplit A β a b d m).hom
      (Iso.refl _ ≪⊗≫
        whiskerRightIso (whiskerLeftIso (MC.assocInvApp a b d)
            (ρ_ (MC.tensorHom (β.bApp a b) (𝟙 d)) ≪≫ (λ_ _).symm).symm)
          (MC.assocApp b a d ≫ MC.tensorHom (𝟙 b) (β.bApp a d)) ≪⊗≫
        whiskerRightIso S₁.symm
          (𝟙 _ ≫ MC.assocApp b a d ≫ MC.tensorHom (𝟙 b) (β.bApp a d)) ≪⊗≫
        whiskerLeftIso P₁ (whiskerRightIso
          (whiskerLeftIso _ (λ_ (MC.assocApp b a d)) ≪≫ MC.assocCounitIso b a d ≪≫
            (λ_ (𝟙 (MC.tensorObj b (MC.tensorObj a d)))).symm)
          (MC.tensorHom (𝟙 b) (β.bApp a d))) ≪⊗≫
        whiskerLeftIso (P₁ ≫ 𝟙 _)
          (ρ_ (MC.tensorHom (𝟙 b) (β.bApp a d)) ≪≫ (λ_ _).symm).symm ≪⊗≫
        whiskerRightIso (whiskerLeftIso P₁
            (ρ_ (MC.tensorHom (𝟙 b) (β.bApp a d)) ≪≫ (λ_ _).symm).symm)
          (𝟙 (MC.tensorObj b (MC.tensorObj d a))) ≪⊗≫ Iso.refl _).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
    (Pseudofunctor.OverCell.refl _)
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      (((Pseudofunctor.OverCell.inv (t := actInvIdNat A (β.bApp a b) d m)
        (s := ρ_ _ ≪≫ (λ_ _).symm)
        (overCell_square (F := A.freePseudofunctor m)
          (overActHom A (β.bApp a b) d m))).whiskerLeft
            (F := A.freePseudofunctor m) (overJoin A a b d m)).whiskerRight
          ((A.freePseudofunctor m).compOver
            (idNat ((A.freePseudofunctor m).map (MC.assocApp b a d)))
            (idNat ((A.freePseudofunctor m).map (MC.tensorHom (𝟙 b) (β.bApp a d))))))
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      ((Pseudofunctor.OverCell.inv (t := commuteJoin A β a b (A.actObj d m))
        (s := S₁) h₁).whiskerRight
          ((A.freePseudofunctor m).compOver
            (endOver (A.freePseudofunctor m) (actInvApp A (MC.tensorObj b a) d m))
            ((A.freePseudofunctor m).compOver
              (idNat ((A.freePseudofunctor m).map (MC.assocApp b a d)))
              (idNat ((A.freePseudofunctor m).map (MC.tensorHom (𝟙 b) (β.bApp a d)))))))
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      (((overCell_joinCell_base A b a d m).whiskerRight
        (idNat ((A.freePseudofunctor m).map (MC.tensorHom (𝟙 b) (β.bApp a d))))).whiskerLeft
          (F := A.freePseudofunctor m) T₁)
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      ((Pseudofunctor.OverCell.inv (t := actInvMidNat A b (β.bApp a d) m)
        (s := ρ_ _ ≪≫ (λ_ _).symm)
        (overCell_square (F := A.freePseudofunctor m)
          (actInvMidNat A b (β.bApp a d) m))).whiskerLeft
            (F := A.freePseudofunctor m)
            ((A.freePseudofunctor m).compOver T₁
              (overNested A b a d m)))
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      (((Pseudofunctor.OverCell.inv (t := actCommuteJoin A β b a d m)
        (s := ρ_ _ ≪≫ (λ_ _).symm)
        (overCell_actCommuteJoin_base A a b d m)).whiskerLeft
          (F := A.freePseudofunctor m) T₁).whiskerRight
            (endOver (A.freePseudofunctor m) (actInvApp A b (MC.tensorObj d a) m)))
      (Pseudofunctor.OverCell.refl _))))))

end Hexagon

/-- **The comparison lies over the hexagonator.** -/
theorem overCell_pairComparison_base (c x y : C) :
    (A.freePseudofunctor m).OverCell (overPairSource A β c x y m) (overPairTarget A β c x y m)
      (pairComparison A H c x y m).hom (pairBase H c x y) := by
  have hX : Bicategory.IsEquivalence
      (𝟙 (MC.tensorObj (MC.tensorObj x y) c) ≫ MC.assocApp x y c) :=
    ⟨MC.assocInvApp x y c, ⟨MC.assocUnitIso x y c ≪≫ whiskerRightIso (λ_ _).symm _⟩,
      ⟨whiskerLeftIso _ (λ_ _) ≪≫ MC.assocCounitIso x y c⟩⟩
  refine Pseudofunctor.OverCell.of_whiskerRight (F := A.freePseudofunctor m)
    (nx' := overPost A x y c m) hX ?_
  have h := (Pseudofunctor.OverCell.associator_hom (F := A.freePseudofunctor m)
      ((A.freePseudofunctor m).compOver (overTwistFirst A β c x y m)
        (overActBy x (overTwist A β c y m)))
      (overJoin A x y c m) (overPost A x y c m)).comp <|
    ((overCell_joinCell_base A x y c m).whiskerLeft (F := A.freePseudofunctor m)
      ((A.freePseudofunctor m).compOver (overTwistFirst A β c x y m)
        (overActBy x (overTwist A β c y m)))).comp <|
    (Pseudofunctor.OverCell.inv
      (overCell_hexagonSplit_of A c x y m (overTwistFirst A β c x y m)
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (MC.assocUnitIso x c y).symm ≪≫ ρ_ _)
        (overCell_commuteJoin_first A c x y m))).comp
      (overCell_hexagonJoined_base A H c x y m)
  refine LegsComm.of_eq h ?_ (congrArg (A.freePseudofunctor m).map₂ ?_)
  · exact (congrArg Iso.hom (pairComparison_whiskerRight A H c x y m)).symm
  · have hd : pairBase H c x y = 𝟙 _ ⊗≫
        MC.assocInvApp c x y ◁ (H.hexR c x y).inv ▷ MC.assocInvApp x y c ⊗≫
        (MC.assocInvApp c x y ≫ MC.assocApp c x y ≫ β.bApp c (MC.tensorObj x y)) ◁
          (MC.assocUnitIso x y c).inv ⊗≫
        (MC.assocCounitIso c x y).hom ▷ β.bApp c (MC.tensorObj x y) ⊗≫ 𝟙 _ := by
      simp only [pairBase, Hexagonators.hexR₁, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv,
        Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
      bicategory
    have tri : ∀ p q r : C, MC.assocApp p q r ◁ (MC.assocCounitIso p q r).inv ⊗≫
        (MC.assocUnitIso p q r).inv ▷ MC.assocApp p q r =
          𝟙 (MC.assocApp p q r ≫ 𝟙 _) ⊗≫ 𝟙 (𝟙 _ ≫ MC.assocApp p q r) := fun p q r => by
      refine Eq.trans ?_ ((MC.assocInvAdjunction p q r).right_triangle.trans ?_)
      · rfl
      · bicategory
    rw [hd]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ (MC.assocInvApp c x y ≫ MC.tensorHom (β.bApp c x) (𝟙 y)) ◁
            (MC.assocApp x c y ≫ MC.tensorHom (𝟙 x) (β.bApp c y)) ◁
              (MC.assocCounitIso x y c).hom ⊗≫
          (MC.assocInvApp c x y ≫ MC.tensorHom (β.bApp c x) (𝟙 y)) ◁
            (MC.assocApp x c y ◁ (MC.assocCounitIso x c y).inv ⊗≫
              (MC.assocUnitIso x c y).inv ▷ MC.assocApp x c y) ▷
            MC.tensorHom (𝟙 x) (β.bApp c y) ⊗≫
          MC.assocInvApp c x y ◁ (H.hexR c x y).inv ⊗≫
          (MC.assocCounitIso c x y).hom ▷
            (β.bApp c (MC.tensorObj x y) ≫ MC.assocApp x y c) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ MC.assocInvApp c x y ◁ ((MC.tensorHom (β.bApp c x) (𝟙 y) ≫
              MC.assocApp x c y ≫ MC.tensorHom (𝟙 x) (β.bApp c y)) ◁
                (MC.assocCounitIso x y c).hom ≫ (H.hexR c x y).inv ▷ 𝟙 _) ⊗≫
          (MC.assocCounitIso c x y).hom ▷
            (β.bApp c (MC.tensorObj x y) ≫ MC.assocApp x y c) ⊗≫ 𝟙 _ := by
        rw [tri]; bicategory
      _ = 𝟙 _ ⊗≫ MC.assocInvApp c x y ◁ ((H.hexR c x y).inv ▷
              (MC.assocInvApp x y c ≫ MC.assocApp x y c)) ⊗≫
          (MC.assocInvApp c x y ≫ MC.assocApp c x y ≫ β.bApp c (MC.tensorObj x y)) ◁
            (MC.assocApp x y c ◁ (MC.assocCounitIso x y c).hom ⊗≫
              (MC.assocApp x y c ◁ (MC.assocCounitIso x y c).inv ⊗≫
                (MC.assocUnitIso x y c).inv ▷ MC.assocApp x y c)) ⊗≫
          (MC.assocCounitIso c x y).hom ▷
            (β.bApp c (MC.tensorObj x y) ≫ MC.assocApp x y c) ⊗≫ 𝟙 _ := by
        rw [tri, whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ MC.assocInvApp c x y ◁ ((H.hexR c x y).inv ▷
              (MC.assocInvApp x y c ≫ MC.assocApp x y c)) ⊗≫
          (MC.assocInvApp c x y ≫ MC.assocApp c x y ≫ β.bApp c (MC.tensorObj x y)) ◁
            (MC.assocApp x y c ◁ ((MC.assocCounitIso x y c).hom ≫
                (MC.assocCounitIso x y c).inv) ⊗≫
              (MC.assocUnitIso x y c).inv ▷ MC.assocApp x y c) ⊗≫
          (MC.assocCounitIso c x y).hom ▷
            (β.bApp c (MC.tensorObj x y) ≫ MC.assocApp x y c) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory

end FarTopology.Fusion

end
