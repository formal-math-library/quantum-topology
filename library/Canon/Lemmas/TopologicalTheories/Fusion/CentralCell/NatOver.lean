/-
Actions of 1-morphisms and commutations over the naturality of the braiding.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairOver

/-!
# Commutations over the naturality of the braiding

Read over the acting bicategory along inverse associativities, the commutation of two actions of
1-morphisms is the naturality of the braiding.

* `FarTopology.Fusion.overCell_twistNat`: the general law.
* `FarTopology.Fusion.overCell_comparisonCell_base`: the comparison of an action of a 1-morphism.
* `FarTopology.Fusion.overCell_passTwist_base`: a 1-morphism passed through alpha induction.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A modification law between squares over images is a cell over a cell. -/
theorem overCell_of_squareComm (F : B ⥤ᵖ D) {z z' w w' : D} {W₁ W₁' W₂ W₂' : B} {u : z ⟶ z'}
    {v : w ⟶ w'} {t : z ⟶ w} {t' : z' ⟶ w'} {i : z ⟶ F.obj W₁} {i' : z' ⟶ F.obj W₁'}
    {j : w ⟶ F.obj W₂} {j' : w' ⟶ F.obj W₂'} {p : W₁ ⟶ W₁'} {q : W₂ ⟶ W₂'} {b : W₁ ⟶ W₂}
    {b' : W₁' ⟶ W₂'} {n₁ : u ≫ i' ≅ i ≫ F.map p} {n₂ : v ≫ j' ≅ j ≫ F.map q}
    {c : t ≫ j ≅ i ≫ F.map b} {c' : t' ≫ j' ≅ i' ≫ F.map b'} {N : u ≫ t' ≅ t ≫ v}
    {σ : p ≫ b' ≅ b ≫ q}
    (h : SquareComm (pasteNat N n₂) (pasteNat n₁ (F.mapSquare σ)) c.hom c'.hom) :
    F.OverCell (F.compOver n₁ c') (F.compOver c n₂) N.hom σ.hom := by
  simp only [SquareComm, pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc] at h
  simp only [Pseudofunctor.OverCell, LegsComm, Pseudofunctor.compOver, sqVPaste, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((α_ u t' j').inv ≫ N.hom ▷ j' ≫ (α_ t v j').hom ≫ t ◁ n₂.hom ≫
          (α_ t j (F.map q)).inv ≫ c.hom ▷ F.map q) ⊗≫ i ◁ (F.mapComp b q).inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ u ◁ c'.hom ⊗≫ n₁.hom ▷ F.map b' ⊗≫ i ◁ ((F.mapComp p b').inv ≫ F.map₂ σ.hom) ⊗≫
          i ◁ ((F.mapComp b q).hom ≫ (F.mapComp b q).inv) ⊗≫ 𝟙 _ := by
      rw [← h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An isomorphism put before a square lies over the identity. -/
theorem overCell_whiskerRight_square {F : B ⥤ᵖ D} {z z' : D} {X Y : B} {u u' : z ⟶ z'}
    {e : z ⟶ F.obj X} {e' : z' ⟶ F.obj Y} {p : X ⟶ Y} (i : u ≅ u')
    (n : u' ≫ e' ≅ e ≫ F.map p) :
    F.OverCell (whiskerRightIso i e' ≪≫ n) n i.hom (𝟙 p) := by
  simp [Pseudofunctor.OverCell, LegsComm]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  (β : Braiding MC.toTensorAssociator)

/-- **The commutation of two 1-morphisms lies over the naturality of the braiding.** -/
theorem overCell_twistNat {b x b' x' : C} (f : b ⟶ b') (g : x ⟶ x') (m : M) :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver (actInvNat A f g (𝟙 m)) (overTwist A β b' x' m))
      ((A.freePseudofunctor m).compOver (overTwist A β b x m) (actInvNat A g f (𝟙 m)))
      (Twist.twistNat A β f g (𝟙 m)).hom (β.bNat f g).hom := by
  refine overCell_of_squareComm _ ?_
  rw [A.free_mapSquare m (β.bNat f g)]
  exact braidCancel_squareComm A β f g (𝟙 m)

/-- The comparison of the action of a 1-morphism lies over the naturality of the braiding. -/
theorem overCell_comparisonCell_base {b b' : C} (f : b ⟶ b') (c : C) (m : M) :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver (overTwist A β c b m) (overActHom A f c m))
      ((A.freePseudofunctor m).compOver (actInvMidNat A c f m) (overTwist A β c b' m))
      (Twist.comparisonCell A β f c m).hom (β.bNat (𝟙 c) f).inv := by
  have h₁ := (overCell_whiskerRight_square (F := A.freePseudofunctor m)
    (A.actHomIso (Iso.refl f) (A.actIdIso c m).symm) (actInvNat A f (𝟙 c) (𝟙 m))).whiskerLeft
      (F := A.freePseudofunctor m) (overTwist A β c b m)
  have h₂ := Pseudofunctor.OverCell.inv (t := Twist.twistNat A β (𝟙 c) f (𝟙 m))
    (s := β.bNat (𝟙 c) f) (overCell_twistNat A β (𝟙 c) f m)
  refine LegsComm.of_eq (h₁.comp h₂) ?_ (congrArg (A.freePseudofunctor m).map₂ ?_)
  · rfl
  · simp

/-- A 1-morphism passed through alpha induction lies over the naturality of the braiding. -/
theorem overCell_passTwist_base {c c' : C} (f : c ⟶ c') (x : C) (m : M) :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver (overActHom A f x m) (overTwist A β c' x m))
      ((A.freePseudofunctor m).compOver (overTwist A β c x m) (actInvMidNat A x f m))
      (whiskerRightIso (A.actHomIso (Iso.refl f) (A.actIdIso x m).symm) _ ≪≫
        moduleActNat A β x f (𝟙 m)).hom
      (β.bNat f (𝟙 x)).hom := by
  have h₁ := (overCell_whiskerRight_square (F := A.freePseudofunctor m)
    (A.actHomIso (Iso.refl f) (A.actIdIso x m).symm) (actInvNat A f (𝟙 x) (𝟙 m))).whiskerRight
      (F := A.freePseudofunctor m) (overTwist A β c' x m)
  refine LegsComm.of_eq (h₁.comp (overCell_twistNat A β f (𝟙 x) m)) ?_
    (congrArg (A.freePseudofunctor m).map₂ ?_)
  · rfl
  · simp

end FarTopology.Fusion

end
