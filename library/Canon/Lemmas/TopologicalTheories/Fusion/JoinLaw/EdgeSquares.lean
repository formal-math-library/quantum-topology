/-
Squares over identities and their actions.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairOver
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftNatural

/-!
# Squares over identities

An isomorphism `u ≫ e' ≅ e` is a square over an identity. Such squares are kept by changes of the
ends and by the action of an object, and the action of an object on a square between identity ends
is the naturality square of the comparison.

* `FarTopology.Fusion.edgeOver`, `FarTopology.Fusion.conjSquare_edgeOver`: squares over identities.
* `FarTopology.Fusion.overCell_actSquare_edgeOver`: the action of an object on one.
* `FarTopology.Fusion.endPlain`, `FarTopology.Fusion.actSquare_idNat`: identity ends.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {A₀ : Type u₁} [Bicategory.{w₁, v₁} A₀] {D : Type u} [Bicategory.{w, v} D]
  (F : A₀ ⥤ᵖ D) {z z' : D} {X : A₀} {u : z ⟶ z'} {e : z ⟶ F.obj X} {e' : z' ⟶ F.obj X}

/-- An isomorphism of ends as a square over an identity. -/
abbrev edgeOver (φ : u ≫ e' ≅ e) : u ≫ e' ≅ e ≫ F.map (𝟙 X) :=
  φ ≪≫ (ρ_ e).symm ≪≫ endOver F e

/-- Changing the ends keeps a square over an identity. -/
theorem conjSquare_edgeOver (φ : u ≫ e' ≅ e) {e₂ : z ⟶ F.obj X} {e₂' : z' ⟶ F.obj X}
    (i : e ≅ e₂) (i' : e' ≅ e₂') :
    conjSquare (edgeOver F φ) i i' = edgeOver F (whiskerLeftIso u i'.symm ≪≫ φ ≪≫ i) := by
  ext
  simp [edgeOver, endOver, conjSquare, whisker_exchange]

/-- The square of a first factor is a square over an identity. -/
theorem frameOver_eq_edgeOver {w : D} (x : z ⟶ w) (y : w ⟶ F.obj X) :
    frameOver F x y = edgeOver F (Iso.refl (x ≫ y)) := by
  ext
  simp [edgeOver, frameOver]

variable {D' : Type u₂} [Bicategory.{w₂, v₂} D'] (T : D ⥤ᵖ D')

/-- The image of a square over an identity, pasted with a square of units. -/
theorem core_edgeImage {o : D} {O : D'} {u : z ⟶ z'} {e : z ⟶ o} {e' : z' ⟶ o} {g : o ⟶ o}
    {χ : T.obj o ⟶ O} {G G₁ : O ⟶ O} (φ : u ≫ e' ≅ e) (j : 𝟙 o ≅ g)
    (N : T.map g ≫ χ ≅ χ ≫ G) (i : G ⟶ G₁) (k : 𝟙 O ⟶ G₁)
    (hN : N.hom ≫ χ ◁ i = (T.map₂ j.inv ≫ (T.mapId o).hom) ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv ≫
      χ ◁ k) :
    (pasteNat (T.mapSquare (φ ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e j)) N).hom ≫
        (T.map e ≫ χ) ◁ i =
      ((α_ _ _ _).inv ≫ ((T.mapComp u e').inv ≫ T.map₂ φ.hom) ▷ χ) ≫ (ρ_ _).inv ≫
        (T.map e ≫ χ) ◁ k := by
  have hρ : T.map₂ (ρ_ e).inv =
      (ρ_ (T.map e)).inv ≫ T.map e ◁ (T.mapId o).inv ≫ (T.mapComp e (𝟙 o)).inv := by
    rw [← cancel_mono (T.map₂ (ρ_ e).hom), ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id,
      T.map₂_right_unitor]
    simp
  simp only [pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom, whiskerRightIso_hom, T.map₂_comp,
    Pseudofunctor.map₂_whisker_left, hρ, Category.assoc, comp_whiskerRight,
    inv_hom_whiskerRight_assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((T.mapComp u e').inv ≫ T.map₂ φ.hom) ▷ χ ⊗≫
          T.map e ◁ (((T.mapId o).inv ≫ T.map₂ j.hom) ▷ χ) ⊗≫
          T.map e ◁ (N.hom ≫ χ ◁ i) ⊗≫ 𝟙 _ := by
      simp only [comp_whiskerRight, whiskerLeft_comp]
      bicategory
    _ = 𝟙 _ ⊗≫ ((T.mapComp u e').inv ≫ T.map₂ φ.hom) ▷ χ ⊗≫
          T.map e ◁ (((T.mapId o).inv ≫ (T.map₂ j.hom ≫ T.map₂ j.inv) ≫ (T.mapId o).hom) ▷ χ) ⊗≫
          (T.map e ≫ χ) ◁ k ⊗≫ 𝟙 _ := by
      rw [hN]; bicategory
    _ = _ := by
      rw [← T.map₂_comp, Iso.hom_inv_id, T.map₂_id, Category.id_comp, Iso.inv_hom_id]
      bicategory

/-- The image of an identity square at identity ends, pasted. -/
theorem core_idImage {o o' : D} {O O' : D'} {q : o ⟶ o'} {χ : T.obj o ⟶ O}
    {χ' : T.obj o' ⟶ O'} {G : O ⟶ O'} (N : T.map q ≫ χ' ≅ χ ≫ G) :
    conjSquare (pasteNat (T.mapSquare (idNat q)) N)
        (whiskerRightIso (T.mapId o) χ ≪≫ λ_ χ) (whiskerRightIso (T.mapId o') χ' ≪≫ λ_ χ') =
      N := by
  have hl : T.map₂ (λ_ q).inv = (λ_ (T.map q)).inv ≫ (T.mapId o).inv ▷ T.map q ≫
      (T.mapComp (𝟙 o) q).inv := by
    rw [← cancel_mono (T.map₂ (λ_ q).hom), ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id,
      T.map₂_left_unitor]
    simp
  ext
  simp only [conjSquare, pasteNat, Pseudofunctor.mapSquare, idNat, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_hom, T.map₂_comp, T.map₂_right_unitor, hl, Category.assoc,
    comp_whiskerRight, inv_hom_whiskerRight_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (T.map q ◁ ((T.mapId o').inv ≫ (T.mapId o').hom)) ▷ χ' ⊗≫
          ((T.mapId o).inv ▷ (T.map q ≫ χ') ≫ T.map (𝟙 o) ◁ N.hom) ⊗≫
          (T.mapId o).hom ▷ (χ ≫ G) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ N.hom ⊗≫ ((T.mapId o).inv ≫ (T.mapId o).hom) ▷ (χ ≫ G) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An end under a pseudofunctor after its unit. -/
theorem core_edgeTop {o : D} {O : D'} (u : z ⟶ o) (χ : T.obj o ⟶ O) :
    whiskerLeftIso (T.map u) (whiskerRightIso (T.mapId o) χ ≪≫ λ_ χ).symm ≪≫
        ((α_ _ _ _).symm ≪≫
          whiskerRightIso ((T.mapComp u (𝟙 o)).symm ≪≫ T.map₂Iso (ρ_ u)) χ) ≪≫ Iso.refl _ =
      Iso.refl (T.map u ≫ χ) := by
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, T.map₂_right_unitor,
    Iso.inv_hom_id_assoc, Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ (T.map u ◁ ((T.mapId o).inv ≫ (T.mapId o).hom)) ▷ χ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A split image as a conjugate. -/
theorem core_edgeSplit {o o' : D} {O : D'} (u : z ⟶ o) (v : o ⟶ o') (χ : T.obj o' ⟶ O) :
    (α_ (T.map u) (T.map v) χ).symm ≪≫
        whiskerRightIso ((T.mapComp u v).symm ≪≫ T.map₂Iso (Iso.refl (u ≫ v))) χ =
      whiskerLeftIso (T.map u) (Iso.refl (T.map v ≫ χ)).symm ≪≫ Iso.refl _ ≪≫
        (whiskerRightIso (T.mapComp u v) χ ≪≫ α_ _ _ _).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id, Category.comp_id, Category.id_comp]

end Plain

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B) (c : C)

/-- An isomorphism of ends under the action of an object. -/
abbrev actEdge {z z' : N} {X : M} {u : z ⟶ z'} {e : z ⟶ F.obj X} {e' : z' ⟶ F.obj X}
    (φ : u ≫ e' ≅ e) : B.actHom (𝟙 c) u ≫ actEnd F c e' ≅ actEnd F c e :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (((actLeft B c).mapComp u e').symm ≪≫ (actLeft B c).map₂Iso φ) (F.χApp c X)

/-- **An object carries a square over an identity to one over an identity.** -/
theorem overCell_actSquare_edgeOver {z z' : N} {X : M} {u : z ⟶ z'} {e : z ⟶ F.obj X}
    {e' : z' ⟶ F.obj X} (φ : u ≫ e' ≅ e) :
    F.toPseudofunctor.OverCell (actSquare F (𝟙 c) (edgeOver F.toPseudofunctor φ))
      (edgeOver F.toPseudofunctor (actEdge F c φ)) (𝟙 _) (A.actIdIso c X).hom := by
  have h := overCell_chiId F c X
  simp only [Pseudofunctor.OverCell, LegsComm, Pseudofunctor.idOver, Iso.trans_hom,
    whiskerLeftIso_hom, Iso.symm_hom] at h
  unfold Pseudofunctor.OverCell LegsComm actSquare
  rw [id_whiskerRight, Category.id_comp, ← mapSquare_actLeft]
  symm
  refine Eq.trans (core_edgeImage (actLeft B c) φ (F.toPseudofunctor.mapId X).symm
    (F.χNat (𝟙 c) (𝟙 X)) _ (F.toPseudofunctor.mapId _).inv ?_) ?_
  · refine h.symm.trans ?_
    refine congrArg (fun t => t ▷ F.χApp c X ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ _) ?_
    exact congrArg (_ ≫ ·) (actLeft_mapId_hom B c _).symm
  · simp only [edgeOver, endOver, actEdge, actEnd, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, Category.assoc]
    exact (Category.assoc _ _ _).symm

/-- The end of an object acting at an image is the comparison. -/
abbrev endPlain (X : M) : actEnd F c (𝟙 (F.obj X)) ≅ F.χApp c X :=
  whiskerRightIso ((actLeft B c).mapId (F.obj X)) (F.χApp c X) ≪≫ λ_ _

/-- **An object carries the identity square at identity ends to the comparison's square.** -/
theorem actSquare_idNat {X X' : M} (p : X ⟶ X') :
    conjSquare (actSquare F (𝟙 c) (idNat (F.map p))) (endPlain F c X) (endPlain F c X') =
      F.χNat (𝟙 c) p := by
  unfold actSquare
  rw [← mapSquare_actLeft]
  exact core_idImage (actLeft B c) (F.χNat (𝟙 c) p)

/-- An end as the square of itself, acted on by an object, is the square of a first factor. -/
theorem conjSquare_actEdge_top {z : N} {X : M} (u : z ⟶ F.obj X) :
    conjSquare (edgeOver F.toPseudofunctor (actEdge F c (ρ_ u))) (Iso.refl _) (endPlain F c X) =
      frameOver F.toPseudofunctor (B.actHom (𝟙 c) u) (F.χApp c X) := by
  rw [conjSquare_edgeOver, frameOver_eq_edgeOver]
  refine congrArg (edgeOver F.toPseudofunctor) ?_
  exact core_edgeTop (actLeft B c) u (F.χApp c X)

/-- A first factor acted on by an object is a square at a split end. -/
theorem edgeOver_actEdge_refl {z : N} {X : M} (b : C) (e : z ⟶ F.obj X) :
    edgeOver F.toPseudofunctor (actEdge F c (Iso.refl (B.actHom (𝟙 b) e ≫ F.χApp b X))) =
      conjSquare (frameOver F.toPseudofunctor (B.actHom (𝟙 c) (B.actHom (𝟙 b) e))
          (B.actHom (𝟙 c) (F.χApp b X) ≫ F.χApp c (A.actObj b X)))
        (endSplit F c b e) (Iso.refl _) := by
  rw [frameOver_eq_edgeOver, conjSquare_edgeOver]
  refine congrArg (edgeOver F.toPseudofunctor) ?_
  exact core_edgeSplit (actLeft B c) (B.actHom (𝟙 b) e) (F.χApp b X) (F.χApp c (A.actObj b X))

end FarTopology.Fusion

end
