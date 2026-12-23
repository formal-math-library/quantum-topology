/-
Joining three under the action of an object over the acting bicategory.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.JoinAssociahedron
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Frames
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.AtEnd

/-!
# Joining three under an object

Read over the acting bicategory, joining three under the action of an object is the cancelled
associator tensored with the object.

* `FarTopology.Fusion.overActBy_eq_actSquare`: acting on squares.
* `FarTopology.Fusion.baseActJoin`: the 2-cell of the acting bicategory.
* `FarTopology.Fusion.overCell_actJoin`: the cell lies over it.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

section Plain

variable {A₀ : Type u₁} [Bicategory.{w₁, v₁} A₀] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : A₀ ⥤ᵖ D)

/-- An end as the square of itself. -/
theorem endOver_eq_edgeOver {z : D} {X : A₀} (e : z ⟶ F.obj X) :
    endOver F e = edgeOver F (ρ_ e) := by
  ext
  simp [edgeOver, endOver]

/-- Cells over cells may be read on equal squares. -/
theorem overCell_of_eq_squares {z w : D} {X Y : A₀} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}
    {u u₂ : z ⟶ w} {p p₂ : X ⟶ Y} {n n' : u ≫ e' ≅ e ≫ F.map p}
    {m m' : u₂ ≫ e' ≅ e ≫ F.map p₂} {t : u ⟶ u₂} {s : p ⟶ p₂} (h : F.OverCell n m t s)
    (hn : n = n') (hm : m = m') : F.OverCell n' m' t s :=
  hn ▸ hm ▸ h

/-- A change of the last end of three squares. -/
theorem conjSquare_compOver₃ {z₀ z₁ z₂ z₃ : D} {X₀ X₁ X₂ X₃ : A₀} {e₀ : z₀ ⟶ F.obj X₀}
    {e₁ : z₁ ⟶ F.obj X₁} {e₂ e₂' : z₂ ⟶ F.obj X₂} {e₃ e₃' : z₃ ⟶ F.obj X₃} {u₁ : z₀ ⟶ z₁}
    {u₂ : z₁ ⟶ z₂} {u₃ : z₂ ⟶ z₃} {p₁ : X₀ ⟶ X₁} {p₂ : X₁ ⟶ X₂} {p₃ : X₂ ⟶ X₃}
    (n₁ : u₁ ≫ e₁ ≅ e₀ ≫ F.map p₁) (n₂ : u₂ ≫ e₂ ≅ e₁ ≫ F.map p₂)
    (n₃ : u₃ ≫ e₃ ≅ e₂ ≫ F.map p₃) (j : e₂ ≅ e₂') (i : e₃ ≅ e₃') :
    conjSquare (F.compOver n₁ (F.compOver n₂ n₃)) (Iso.refl e₀) i =
      F.compOver n₁ (F.compOver (conjSquare n₂ (Iso.refl e₁) j) (conjSquare n₃ j i)) := by
  rw [compOver_conjSquare]
  conv_rhs => rw [← conjSquare_refl n₁, compOver_conjSquare]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (c x y z : C) (m : M)

variable {A m} in
/-- Acting on a square of a free module 2-functor. -/
theorem overActBy_eq_actSquare {p p' : M} {Q Q' : C} {e : p ⟶ (A.freePseudofunctor m).obj Q}
    {e' : p' ⟶ (A.freePseudofunctor m).obj Q'} {u : p ⟶ p'} {f : Q ⟶ Q'}
    (n : u ≫ e' ≅ e ≫ (A.freePseudofunctor m).map f) :
    overActBy c n = actSquare (A.freeFunctor m) (𝟙 c) n := by
  refine congrArg₂ pasteNat (ModuleTwoCategory.actBy_mapSquare A c _) ?_
  rfl

/-- The square of joining the middle two of four. -/
abbrev overInner :=
  conjSquare
    (frameOver (A.freePseudofunctor m) (A.actHom (𝟙 c) (A.actHom (𝟙 x) (actInvApp A y z m)))
      (A.actHom (𝟙 c) (actInvApp A x (MC.tensorObj y z) m) ≫
        actInvApp A c (MC.tensorObj x (MC.tensorObj y z)) m))
    (endSplit (A.freeFunctor m) c x ((A.freeFunctor m).χApp y z)) (Iso.refl _)

/-- Nested inverse associativities under an object lie over an identity. -/
theorem overCell_actSquare_nested :
    (A.freePseudofunctor m).OverCell
      (actSquare (A.freeFunctor m) (𝟙 c) (overNested A x y z m)) (overInner A c x y z m)
      (𝟙 _) ((regular MC).actIdIso c (MC.tensorObj x (MC.tensorObj y z))).hom :=
  overCell_of_eq_squares _
    (overCell_actSquare_edgeOver (A.freeFunctor m) c
      (Iso.refl (A.actHom (𝟙 x) (actInvApp A y z m) ≫ actInvApp A x (MC.tensorObj y z) m)))
    (congrArg (actSquare (A.freeFunctor m) (𝟙 c)) (frameOver_eq_edgeOver _ _ _).symm)
    (edgeOver_actEdge_refl (A.freeFunctor m) c x ((A.freeFunctor m).χApp y z))

/-- A cancelled associator tensored with an object. -/
def baseActJoin :
    (regular MC).actHom (𝟙 c) (MC.assocInvApp x y z) ≫
        𝟙 (MC.tensorObj c (MC.tensorObj (MC.tensorObj x y) z)) ≫
        (regular MC).actHom (𝟙 c) (MC.assocApp x y z) ⟶
      𝟙 (MC.tensorObj c (MC.tensorObj x (MC.tensorObj y z))) ≫ 𝟙 _ :=
  let T := (regular MC).actBy c
  T.map (MC.assocInvApp x y z) ◁
      ((regular MC).actIdIso c (MC.tensorObj (MC.tensorObj x y) z)).inv ▷ _ ≫
    (T.mapComp₃ (MC.assocInvApp x y z) (𝟙 _) (MC.assocApp x y z)).inv ≫
    T.map₂ (MC.assocInvApp x y z ◁ (λ_ _).hom ≫ (MC.assocCounitIso x y z).hom ≫ (λ_ _).inv) ≫
    (T.mapComp (𝟙 _) (𝟙 _)).hom ≫
    ((regular MC).actIdIso c (MC.tensorObj x (MC.tensorObj y z))).hom ▷ T.map (𝟙 _) ≫
    𝟙 _ ◁ ((regular MC).actIdIso c (MC.tensorObj x (MC.tensorObj y z))).hom

/-- **Joining three under an object lies over the cancelled associator.** -/
theorem overCell_actJoin :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver (actSquare (A.freeFunctor m) (𝟙 c) (overJoin A x y z m))
        ((A.freePseudofunctor m).compOver (overNested A c (MC.tensorObj x y) z m)
          (actInvMidNat A c (MC.assocApp x y z) m)))
      ((A.freePseudofunctor m).compOver (overInner A c x y z m)
        (overNested A c x (MC.tensorObj y z) m))
      (actJoin A c x y z m).hom (baseActJoin c x y z) := by
  let G := A.freeFunctor m
  let P := A.freePseudofunctor m
  let e₁ := actInvApp A (MC.tensorObj x y) z m
  let n₃ := idNat (P.map (MC.assocApp x y z))
  have h := (overCell_actByComp G c (overJoin A x y z m) (P.compOver (endOver P e₁) n₃) |>.comp
      ((overCell_actByComp G c (endOver P e₁) n₃).whiskerLeft (F := P) _)).inv
    (t := ((A.actBy c).mapComp₃ _ _ _)) (s := ((regular MC).actBy c).mapComp₃ _ _ _)
  have h' := (h.comp ((overCell_actByMap₂ G c (overCell_joinCell_base A x y z m)).comp
    (overCell_actByComp G c (overNested A x y z m)
      (endOver P (actInvApp A x (MC.tensorObj y z) m)))))
  have h'' := overCell_conjSquare_ends h' (Iso.refl _) (endPlain G c _)
  have hm : ∀ {z₀ : M} {X : C} (e : z₀ ⟶ P.obj X),
      P.OverCell (conjSquare (actSquare G (𝟙 c) (endOver P e)) (Iso.refl _) (endPlain G c X))
        (frameOver P (A.actHom (𝟙 c) e) (G.χApp c X)) (𝟙 _)
        ((regular MC).actIdIso c X).hom := fun e => by
    rw [endOver_eq_edgeOver]
    exact overCell_of_eq_squares P (overCell_conjSquare_ends
      (overCell_actSquare_edgeOver G c (ρ_ e)) (Iso.refl _) (endPlain G c _)) rfl
        (conjSquare_actEdge_top G c e)
  have hi := overCell_actSquare_nested A c x y z m
  have hs := ((Pseudofunctor.OverCell.inv (F := P) (t := Iso.refl _)
    (s := (regular MC).actIdIso c _) (hm e₁)).whiskerRight (F := P)
      (actInvMidNat A c (MC.assocApp x y z) m)).whiskerLeft (F := P)
        (actSquare G (𝟙 c) (overJoin A x y z m))
  have ht := (hi.whiskerRight (F := P) (conjSquare (actSquare G (𝟙 c)
      (endOver P (actInvApp A x (MC.tensorObj y z) m))) (Iso.refl _) (endPlain G c _))).comp
    ((hm (actInvApp A x (MC.tensorObj y z) m)).whiskerLeft (F := P) (overInner A c x y z m))
  have h₃ := overCell_of_eq_squares P h''
    ((conjSquare_compOver₃ P _ _ _ (endPlain G c _) (endPlain G c _)).trans
      (congrArg (fun k => P.compOver (actSquare G (𝟙 c) (overJoin A x y z m))
        (P.compOver (conjSquare (actSquare G (𝟙 c) (endOver P e₁)) (Iso.refl _) (endPlain G c _))
          k)) (actSquare_idNat G c (MC.assocApp x y z))))
    ((compOver_conjSquare (F := P) _ _ _ _ _).symm.trans
      (congrArg (fun k => P.compOver k (conjSquare (actSquare G (𝟙 c)
        (endOver P (actInvApp A x (MC.tensorObj y z) m))) (Iso.refl _) (endPlain G c _)))
        (conjSquare_refl _)))
  refine LegsComm.of_eq (hs.comp (h₃.comp ht)) ?_ (congrArg P.map₂ ?_)
  · exact ((congrArg (· ≫ _) ((congrArg (_ ◁ ·) (id_whiskerRight _ _)).trans
      (Bicategory.whiskerLeft_id _ _))).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _)
        (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _))).trans (Category.comp_id _))
  · exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

end FarTopology.Fusion

end
