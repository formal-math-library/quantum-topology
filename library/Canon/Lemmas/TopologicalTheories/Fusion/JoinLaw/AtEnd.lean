/-
Naturality of the inverse associativity and of the commutation over squares at ends.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Collapse
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.EdgeSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftLaw
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares

/-!
# Naturality at ends

The naturality of the inverse associativity at a 1-morphism lies over itself between the squares
of the inverse associativities at ends, and the naturality of a commutation at a first factor lies
over the unitors between passing at the end and passing at the point.

* `FarTopology.Fusion.overCell_assocInvIdNat_at`: the inverse associativity.
* `FarTopology.Fusion.overCell_passNatural_at`: the commutation.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {A₀ : Type u₁} [Bicategory.{w₁, v₁} A₀] {D : Type u} [Bicategory.{w, v} D]
  {F : A₀ ⥤ᵖ D}

/-- Cells over cells are kept by changes of the ends. -/
theorem overCell_conjSquare_ends {z z' : D} {X Y : A₀} {e e₂ : z ⟶ F.obj X}
    {e' e₂' : z' ⟶ F.obj Y} {u u₂ : z ⟶ z'} {p p₂ : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p}
    {n₂ : u₂ ≫ e' ≅ e ≫ F.map p₂} {t : u ⟶ u₂} {s : p ⟶ p₂} (h : F.OverCell n n₂ t s)
    (i : e ≅ e₂) (i' : e' ≅ e₂') :
    F.OverCell (conjSquare n i i') (conjSquare n₂ i i') t s := by
  unfold Pseudofunctor.OverCell LegsComm at *
  simp only [conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange, reassoc_of% h]

/-- A nested image of a pasting, split. -/
theorem core_nestedImage {D₁ : Type u₂} [Bicategory.{w₂, v₂} D₁] (T : D ⥤ᵖ D₁)
    {z z' o o' p p' : D} {O O' : D₁} {u : z ⟶ z'} {v : o ⟶ o'} {r : p ⟶ p'} {x : z ⟶ o}
    {x' : z' ⟶ o'} {y : o ⟶ p} {y' : o' ⟶ p'} {χ : T.obj p ⟶ O} {χ' : T.obj p' ⟶ O'}
    {G : O ⟶ O'} (a : u ≫ x' ≅ x ≫ v) (b : v ≫ y' ≅ y ≫ r)
    (c : T.map r ≫ χ' ≅ χ ≫ G) :
    pasteNat (T.mapSquare (pasteNat a b)) c =
      conjSquare (pasteNat (T.mapSquare a) (pasteNat (T.mapSquare b) c))
        (whiskerRightIso (T.mapComp x y) χ ≪≫ α_ _ _ _).symm
        (whiskerRightIso (T.mapComp x' y') χ' ≪≫ α_ _ _ _).symm := by
  rw [eq_conjSquare_of_squareComm (e := (T.mapComp x y).symm) (e' := (T.mapComp x' y').symm)
    (squareComm_mapSquare_pasteNat T a b)]
  ext
  simp only [conjSquare, pasteNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (T.map u ◁ (T.mapComp x' y').hom) ▷ χ' ⊗≫ (T.mapSquare a).hom ▷ T.map y' ▷ χ' ⊗≫
          T.map x ◁ (T.mapSquare b).hom ▷ χ' ⊗≫
          ((T.mapComp x y).inv ▷ (T.map r ≫ χ') ≫ T.map (x ≫ y) ◁ c.hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Plain

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)
  {z z' : N} {X X' : M} {u : z ⟶ z'} {p : X ⟶ X'} {e : z ⟶ F.obj X} {e' : z' ⟶ F.obj X'}
  (n : u ≫ e' ≅ e ≫ F.map p)

/-- Two objects acting on a square, split at the point. -/
theorem actSquare_actSquare_eq (a b : C) :
    actSquare F (𝟙 a) (actSquare F (𝟙 b) n) =
      conjSquare
        (pasteNat (((B.actBy b).comp (B.actBy a)).mapSquare n)
          (pasteNat ((actLeft B a).mapSquare (F.χNat (𝟙 b) p)) (F.χNat (𝟙 a) (A.actHom (𝟙 b) p))))
        (endSplit F a b e) (endSplit F a b e') := by
  have hc : ∀ (d : C) {o₀ o₁ o₂ o₃ : N} {r : o₀ ⟶ o₁} {s : o₁ ⟶ o₃} {r' : o₀ ⟶ o₂}
      {s' : o₂ ⟶ o₃} (σ : r ≫ s ≅ r' ≫ s'),
      (B.actBy d).mapSquare σ = (actLeft B d).mapSquare σ := fun d _ _ _ _ _ _ _ _ σ =>
    (ModuleTwoCategory.actBy_mapSquare B d σ).trans (mapSquare_actLeft d σ).symm
  have e₀ : actSquare F (𝟙 a) (actSquare F (𝟙 b) n) =
      pasteNat ((actLeft B a).mapSquare (pasteNat ((actLeft B b).mapSquare n) (F.χNat (𝟙 b) p)))
        (F.χNat (𝟙 a) (A.actHom (𝟙 b) p)) :=
    congrArg (fun k => pasteNat k (F.χNat (𝟙 a) (A.actHom (𝟙 b) p)))
      ((congrArg (fun k => B.actNat (idNat (𝟙 a)) (pasteNat k (F.χNat (𝟙 b) p)))
        (mapSquare_actLeft b n).symm).trans (mapSquare_actLeft a _).symm)
  have e₁ : ((B.actBy b).comp (B.actBy a)).mapSquare n =
      (actLeft B a).mapSquare ((actLeft B b).mapSquare n) :=
    (SymBicatComp.comp_mapSquare (B.actBy b) (B.actBy a) n).trans
      ((hc a _).trans (congrArg (fun k => (actLeft B a).mapSquare k) (hc b n)))
  rw [e₀, e₁]
  exact core_nestedImage (actLeft B a) ((actLeft B b).mapSquare n) (F.χNat (𝟙 b) p)
    (F.χNat (𝟙 a) (A.actHom (𝟙 b) p))

/-- **The naturality of the inverse associativity lies over itself at ends.** -/
theorem overCell_assocInvIdNat_at (a b : C) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (actSquare F (𝟙 b) n)) (liftAt F a b e'))
      (F.toPseudofunctor.compOver (liftAt F a b e) (actSquare F (𝟙 (MC.tensorObj a b)) n))
      (assocInvIdNat B a b u).hom (assocInvIdNat A a b p).hom := by
  have h₁ : LegsComm
      (sqVPaste (((B.actBy b).comp (B.actBy a)).mapSquare n) (assocInvIdNat B a b e').symm)
      (sqVPaste (assocInvIdNat B a b e).symm ((B.actBy (MC.tensorObj a b)).mapSquare n))
      (assocInvIdNat B a b u).hom (assocInvIdNat B a b (F.map p)).hom :=
    legsComm_of_naturalCell _ _ _ _ (assocInvIdNat B a b e) (assocInvIdNat B a b e')
      ((pairTrans B a b).naturality_squareComm n)
  have h₂ : LegsComm
      (sqVPaste
        (pasteNat ((actLeft B a).mapSquare (F.χNat (𝟙 b) p)) (F.χNat (𝟙 a) (A.actHom (𝟙 b) p)))
        (liftCell F a b X'))
      (sqVPaste (liftCell F a b X) (F.χNat (𝟙 (MC.tensorObj a b)) p))
      (assocInvIdNat B a b (F.map p)).hom
      (F.toPseudofunctor.mapSquare (assocInvIdNat A a b p)).hom :=
    legsComm_of_naturalCell _ _ _ _ (liftCell F a b X).symm (liftCell F a b X').symm
      (SquareComm.inv _ _ (squareComm_liftCell_id F a b p))
  have h := h₁.pasteNat h₂
  replace h := legsComm_of_eq_squares h (pasteNat_sqVPaste _ _ _ _) (pasteNat_sqVPaste _ _ _ _)
  have h' := Pseudofunctor.OverCell.of_legsComm (F := F.toPseudofunctor)
    (s := (assocInvIdNat A a b p).hom) h rfl
  have e₁ : actSquare F (𝟙 (MC.tensorObj a b)) n = conjSquare
      (pasteNat ((B.actBy (MC.tensorObj a b)).mapSquare n) (F.χNat (𝟙 (MC.tensorObj a b)) p))
      (Iso.refl _) (Iso.refl _) := by
    rw [conjSquare_refl, ModuleTwoCategory.actBy_mapSquare]
    rfl
  refine (congrArg₂ (fun s s' => F.toPseudofunctor.OverCell s s' _ _)
    ((congrArg₂ F.toPseudofunctor.compOver (actSquare_actSquare_eq F n a b)
      (liftAt_eq F a b e')).trans (compOver_conjSquare _ _ _ _ _))
    ((congrArg₂ F.toPseudofunctor.compOver (liftAt_eq F a b e) e₁).trans
      (compOver_conjSquare _ _ _ _ _))).mpr ?_
  exact overCell_conjSquare_ends h' (endSplit F a b e) (Iso.refl _)

variable (β : Braiding MC.toTensorAssociator)

/-- **The naturality of a commutation at a first factor** between passing at the end and passing
at the point. -/
theorem overCell_passNatural_at (x c : C) {z : N} {X : M} (e : z ⟶ F.obj X) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (passAt F β x c e)
        (conjSquare (frameOver F.toPseudofunctor (B.actHom (𝟙 x) (B.actHom (𝟙 c) e))
            (B.actHom (𝟙 x) (F.χApp c X) ≫ F.χApp x (A.actObj c X)))
          (endSplit F x c e) (Iso.refl _)))
      (F.toPseudofunctor.compOver
        (conjSquare (frameOver F.toPseudofunctor (B.actHom (𝟙 c) (B.actHom (𝟙 x) e))
            (B.actHom (𝟙 c) (F.χApp x X) ≫ F.χApp c (A.actObj x X)))
          (endSplit F c x e) (Iso.refl _))
        (passSquare F β x c X))
      (moduleActNat B β x (𝟙 c) e).inv
      ((ρ_ (moduleActApp A β x c X)).hom ≫ (λ_ (moduleActApp A β x c X)).inv) := by
  rw [passAt_eq, compOver_conjSquare, ← conjSquare_refl (passSquare F β x c X),
    compOver_conjSquare, conjSquare_refl]
  exact overCell_conjSquare_ends
    (overCell_pasteNat_frame (moduleActNat B β x (𝟙 c) e).symm (passSquare F β x c X)) _ _

end FarTopology.Fusion

end
