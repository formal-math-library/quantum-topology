/-
Commuting two actions past each other by a braiding.
-/
import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Whisker

/-!
# Commuting two actions

For a module 2-category over a monoidal bicategory with a braiding the composites
`c ▷ (b ▷ m) ⟶ (c ⊗ b) ▷ m ⟶ (b ⊗ c) ▷ m ⟶ b ▷ (c ▷ m)` form a transformation in the three
variables.

* `FarTopology.Fusion.Twist.braid`: the action of the braiding.
* `FarTopology.Fusion.Twist.trans`: the transformation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.Twist

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  (β : Braiding MC.toTensorAssociator)

/-- `((c, b), m) ↦ (c ⊗ b) ▷ m`. -/
abbrev pairAct : (C × C) × M ⥤ᵖ M :=
  (MC.tensor.prod (Pseudofunctor.id M)).comp A.act

/-- `((c, b), m) ↦ c ▷ (b ▷ m)`. -/
abbrev iterAct : (C × C) × M ⥤ᵖ M :=
  (Bicategory.Prod.reassoc C C M).toPseudofunctor.comp
      (((Pseudofunctor.id C).prod A.act).comp A.act)

/-- `((c, b), m) ↦ ((b, c), m)`. -/
abbrev swapFst : (C × C) × M ⥤ᵖ (C × C) × M :=
  (Bicategory.Prod.swap C C).toPseudofunctor.prod (Pseudofunctor.id M)

/-- The image of the square of an identity 1-morphism. -/
theorem mapSquare_idLeg {B D : Type*} [Bicategory B] [Bicategory D] (F : B ⥤ᵖ D) {X Y : B}
    (x : X ⟶ Y) :
    LegsComm (F.mapSquare (λ_ x ≪≫ (ρ_ x).symm)) (λ_ (F.map x) ≪≫ (ρ_ (F.map x)).symm)
      (F.mapId X).hom (F.mapId Y).hom := by
  unfold LegsComm
  have h : F.map₂ (ρ_ x).inv ≫ (F.mapComp x (𝟙 Y)).hom ≫ F.map x ◁ (F.mapId Y).hom =
      (ρ_ (F.map x)).inv := by
    rw [← cancel_mono (ρ_ (F.map x)).hom, Category.assoc, Category.assoc,
      ← F.map₂_right_unitor, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id, Iso.inv_hom_id]
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    F.map₂_comp, Category.assoc, h, F.map₂_left_unitor, Iso.inv_hom_id_assoc]

/-- The square of the braiding and an identity, in the product. -/
def braidSquare {p q : (C × C) × M} (f : p ⟶ q) :
    (MC.tensorHom f.1.1 f.1.2 ×ₘ f.2 :
        (MC.tensorObj p.1.1 p.1.2, p.2) ⟶ (MC.tensorObj q.1.1 q.1.2, q.2)) ≫
        (β.bApp q.1.1 q.1.2 ×ₘ 𝟙 q.2 :
          (MC.tensorObj q.1.1 q.1.2, q.2) ⟶ (MC.tensorObj q.1.2 q.1.1, q.2)) ≅
      (β.bApp p.1.1 p.1.2 ×ₘ 𝟙 p.2 :
          (MC.tensorObj p.1.1 p.1.2, p.2) ⟶ (MC.tensorObj p.1.2 p.1.1, p.2)) ≫
        (MC.tensorHom f.1.2 f.1.1 ×ₘ f.2 :
          (MC.tensorObj p.1.2 p.1.1, p.2) ⟶ (MC.tensorObj q.1.2 q.1.1, q.2)) :=
  Iso.prod (β.bNat f.1.1 f.1.2) (idNat f.2)

/-- The squares of the braiding are natural in 2-cells. -/
theorem braidSquare_map {p q : (C × C) × M} {f g : p ⟶ q} (η : f ⟶ g) :
    LegsComm (braidSquare β f) (braidSquare β g)
      (MC.tensor.map₂ (f := f.1.1 ×ₘ f.1.2) (g := g.1.1 ×ₘ g.1.2) η.1 ×ₘ η.2)
      (MC.tensor.map₂ (f := f.1.2 ×ₘ f.1.1) (g := g.1.2 ×ₘ g.1.1) (η.1.2 ×ₘ η.1.1) ×ₘ η.2) :=
  Prod.ext (β.hom.naturality_naturality η.1) (LegsComm.idNat η.2)

/-- The squares of the braiding are compatible with composition. -/
theorem braidSquare_comp {p q r : (C × C) × M} (f : p ⟶ q) (g : q ⟶ r) :
    LegsComm (sqVPaste (braidSquare β f) (braidSquare β g)) (braidSquare β (f ≫ g))
      ((MC.tensor.mapComp (f.1.1 ×ₘ f.1.2) (g.1.1 ×ₘ g.1.2)).inv ×ₘ 𝟙 (f.2 ≫ g.2))
      ((MC.tensor.mapComp (f.1.2 ×ₘ f.1.1) (g.1.2 ×ₘ g.1.1)).inv ×ₘ 𝟙 (f.2 ≫ g.2)) := by
  have hn := β.hom.naturality_sqVPaste f.1 g.1
  have hs : (((Bicategory.Prod.swap C C).toPseudofunctor.comp MC.tensor).mapComp f.1 g.1).inv =
      (MC.tensor.mapComp (f.1.2 ×ₘ f.1.1) (g.1.2 ×ₘ g.1.1)).inv := by
    change (MC.tensor.mapComp _ _).inv ≫ MC.tensor.map₂ (𝟙 _) = _
    rw [PrelaxFunctor.map₂_id]
    exact Category.comp_id _
  rw [hs] at hn
  refine Prod.ext hn ?_
  change 𝟙 (f.2 ≫ g.2) ▷ 𝟙 r.2 ≫ (idNat (f.2 ≫ g.2)).hom =
    (sqVPaste (idNat f.2) (idNat g.2)).hom ≫ 𝟙 p.2 ◁ 𝟙 (f.2 ≫ g.2)
  simp [idNat, sqVPaste]

/-- The square of the braiding at an identity is the trivial square. -/
theorem braidSquare_id (p : (C × C) × M) :
    LegsComm (braidSquare β (𝟙 p))
      (λ_ (β.bApp p.1.1 p.1.2 ×ₘ 𝟙 p.2 :
          (MC.tensorObj p.1.1 p.1.2, p.2) ⟶ (MC.tensorObj p.1.2 p.1.1, p.2)) ≪≫ (ρ_ _).symm)
      ((MC.tensorIdIso p.1.1 p.1.2).hom ×ₘ 𝟙 (𝟙 p.2))
      ((MC.tensorIdIso p.1.2 p.1.1).hom ×ₘ 𝟙 (𝟙 p.2)) := by
  have hn := β.hom.naturality_id p.1
  have hs : (((Bicategory.Prod.swap C C).toPseudofunctor.comp MC.tensor).mapId p.1).hom =
      (MC.tensorIdIso p.1.2 p.1.1).hom := by
    change MC.tensor.map₂ (𝟙 _) ≫ _ = _
    rw [PrelaxFunctor.map₂_id]
    exact Category.id_comp _
  rw [hs] at hn
  refine Prod.ext hn.symm ?_
  change 𝟙 (𝟙 p.2) ▷ 𝟙 p.2 ≫ (λ_ (𝟙 p.2)).hom ≫ (ρ_ (𝟙 p.2)).inv =
    ((ρ_ (𝟙 p.2)).hom ≫ (λ_ (𝟙 p.2)).inv) ≫ 𝟙 p.2 ◁ 𝟙 (𝟙 p.2)
  simp [unitors_equal]

/-- The action of the braiding, as a transformation in the three variables. -/
def braid : pairAct A ⟶ swapFst.comp (pairAct A) where
  app p := A.actHom (β.bApp p.1.1 p.1.2) (𝟙 p.2)
  naturality f := A.act.mapSquare (braidSquare β f)
  naturality_naturality η := A.act.mapSquare_legsComm (braidSquare_map β η)
  naturality_id p := by
    have hF := (A.act.mapSquare_legsComm (braidSquare_id β p)).comp (mapSquare_idLeg A.act _)
    unfold LegsComm at hF
    have e₁ : ((swapFst.comp (pairAct A)).mapId p).hom =
        ((pairAct A).mapId ((p.1.2, p.1.1), p.2)).hom := by
      change (pairAct A).map₂ (𝟙 _) ≫ _ = _
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    rw [e₁]
    exact hF.symm
  naturality_comp {p q r} f g := by
    have hF := LegsComm.comp (A.act.mapSquare_sqVPaste _ _)
      (A.act.mapSquare_legsComm (braidSquare_comp β f g))
    let L : A.actHom (MC.tensorHom f.1.1 f.1.2) f.2 ≫ A.actHom (MC.tensorHom g.1.1 g.1.2) g.2 ≅
        A.actHom (MC.tensorHom (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)) (f.2 ≫ g.2) :=
      (A.act.mapComp _ _).symm ≪≫ A.act.map₂Iso (Iso.prod
        (MC.tensor.mapComp (f.1.1 ×ₘ f.1.2) (g.1.1 ×ₘ g.1.2)).symm (Iso.refl (f.2 ≫ g.2)))
    let R : A.actHom (MC.tensorHom f.1.2 f.1.1) f.2 ≫ A.actHom (MC.tensorHom g.1.2 g.1.1) g.2 ≅
        A.actHom (MC.tensorHom (f.1.2 ≫ g.1.2) (f.1.1 ≫ g.1.1)) (f.2 ≫ g.2) :=
      (A.act.mapComp _ _).symm ≪≫ A.act.map₂Iso (Iso.prod
        (MC.tensor.mapComp (f.1.2 ×ₘ f.1.1) (g.1.2 ×ₘ g.1.1)).symm (Iso.refl (f.2 ≫ g.2)))
    have hG := LegsComm.inv L R hF
    unfold LegsComm at hG
    have e₁ : ((swapFst.comp (pairAct A)).mapComp f g).hom =
        ((pairAct A).mapComp ((f.1.2 ×ₘ f.1.1) ×ₘ f.2) ((g.1.2 ×ₘ g.1.1) ×ₘ g.2)).hom := by
      change (pairAct A).map₂ (𝟙 _) ≫ _ = _
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    rw [e₁]
    refine hG.symm.trans ?_
    simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    rfl

/-- **Commuting two actions past each other**: `c ▷ (b ▷ m) ⟶ b ▷ (c ▷ m)`, in the three
variables. -/
def trans : iterAct A ⟶ swapFst.comp (iterAct A) :=
  A.assoc.inv ≫ braid A β ≫ preHom swapFst A.assoc.hom

/-- Its naturality square is the pasting of the three squares. -/
theorem trans_naturality {c b c' b' : C} {m m' : M} (f : c ⟶ c') (g : b ⟶ b') (x : m ⟶ m') :
    (trans A β).naturality ((f ×ₘ g) ×ₘ x) =
      pasteNat (A.assoc.inv.naturality ((f ×ₘ g) ×ₘ x))
        (pasteNat (A.actNat (β.bNat f g) (idNat x)) (A.assocNat g f x)) :=
  rfl

end FarTopology.Fusion.Twist

end
