/-
Readings of the structure cells of the opposite tensor product.
-/
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.AssociatorNat
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OppEnd

/-!
# Structure cells of the opposite tensor product at an object

The naturality squares of the associators and of their inverses at a 1-morphism and two
identities read as identity squares.

* `FarTopology.Fusion.OppEnd.readRightPair`, `FarTopology.Fusion.OppEnd.readLeftPair`: the
  readings of `f ⊗ (1 ⊗ 1)` and `(1 ⊗ 1) ⊗ g`.
* `FarTopology.Fusion.OppEnd.reads_assocNat_right`,
  `FarTopology.Fusion.OppEnd.reads_assocNat_middle`,
  `FarTopology.Fusion.OppEnd.reads_assocNat_left`: the associators.
* `FarTopology.Fusion.OppEnd.reads_assocInvNat_right`,
  `FarTopology.Fusion.OppEnd.reads_assocInvNat_middle`,
  `FarTopology.Fusion.OppEnd.reads_assocInvNat_left`: their inverses.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {P Q : Type u₂} [Bicategory.{w₂, v₂} P] [Bicategory.{w₂, v₂} Q]

/-- The naturality of associativity at `f`, between its readings. -/
theorem core_assocNat_right (H : P ⥤ᵖ P) (G : P ⥤ᵖ Q) {p : P} {c : Q}
    {u : G.obj (H.obj p) ⟶ c} (eG : G.map (H.map (𝟙 p)) ≅ 𝟙 (G.obj (H.obj p)))
    (he : eG.hom = G.map₂ (H.mapId p).hom ≫ (G.mapId _).hom) :
    Reads ((ρ_ (G.map (H.map (𝟙 p)) ≫ G.map (𝟙 (H.obj p)) ≫ u)).hom ≫
        ((α_ _ _ _).inv ≫ (G.mapComp (H.map (𝟙 p)) (𝟙 (H.obj p))).inv ▷ u) ≫ (λ_ _).inv)
      (readComp ((whiskerRightIso eG (G.map (𝟙 (H.obj p)) ≫ u) ≪≫ λ_ _) ≪≫
        (whiskerRightIso (G.mapId _) u ≪≫ λ_ u)) (Iso.refl (𝟙 c)))
      (readComp (Iso.refl (𝟙 _))
        (whiskerRightIso (G.map₂Iso (ρ_ (H.map (𝟙 p)) ≪≫ H.mapId p)) u ≪≫
          whiskerRightIso (G.mapId _) u ≪≫ λ_ u))
      ((ρ_ u).hom ≫ (λ_ u).inv) := by
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, PrelaxFunctor.map₂Iso_hom, he,
    Pseudofunctor.mapComp_id_right_inv, PrelaxFunctor.map₂_comp, comp_whiskerRight,
    Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ G.map (H.map (𝟙 p)) ◁ (G.mapId (H.obj p)).hom ▷ u ⊗≫
          (G.map₂ (ρ_ (H.map (𝟙 p))).inv ≫ G.map₂ (ρ_ (H.map (𝟙 p))).hom) ▷ u ⊗≫
          G.map₂ (H.mapId p).hom ▷ u ⊗≫ (G.mapId (H.obj p)).hom ▷ u ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (G.map (H.map (𝟙 p)) ◁ (G.mapId (H.obj p)).hom ≫
          G.map₂ (H.mapId p).hom ▷ 𝟙 _) ▷ u ⊗≫ (G.mapId (H.obj p)).hom ▷ u ⊗≫ 𝟙 _ := by
      rw [← G.map₂_comp, Iso.inv_hom_id, G.map₂_id]; bicategory
    _ = 𝟙 _ ⊗≫ (G.map₂ (H.mapId p).hom ▷ G.map (𝟙 (H.obj p))) ▷ u ⊗≫
          G.map (𝟙 (H.obj p)) ◁ (G.mapId (H.obj p)).hom ▷ u ⊗≫
          (G.mapId (H.obj p)).hom ▷ u ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (G.map₂ (H.mapId p).hom ▷ G.map (𝟙 (H.obj p))) ▷ u ⊗≫
          ((G.map (𝟙 (H.obj p)) ◁ (G.mapId (H.obj p)).hom ≫
            (G.mapId (H.obj p)).hom ▷ 𝟙 _)) ▷ u ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The naturality of associativity at `g`, between its readings. -/
theorem core_assocNat_left (H : P ⥤ᵖ P) (G : P ⥤ᵖ Q) {p p' : P} {g : p ⟶ p'} :
    Reads ((ρ_ (G.map (H.map g) ≫ G.map (𝟙 (H.obj p')) ≫ 𝟙 _)).hom ≫
        ((α_ _ _ _).inv ≫ (G.mapComp (H.map g) (𝟙 (H.obj p'))).inv ▷ 𝟙 _) ≫ (λ_ _).inv)
      (readComp (whiskerLeftIso (G.map (H.map g)) (ρ_ _ ≪≫ G.mapId _) ≪≫ ρ_ _)
        (Iso.refl (𝟙 _)))
      (readComp (Iso.refl (𝟙 _)) (ρ_ _ ≪≫ G.map₂Iso (ρ_ (H.map g))))
      ((ρ_ (G.map (H.map g))).hom ≫ (λ_ (G.map (H.map g))).inv) := by
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, PrelaxFunctor.map₂Iso_hom, Pseudofunctor.mapComp_id_right_inv,
    comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ G.map (H.map g) ◁ (G.mapId (H.obj p')).hom ⊗≫
          (G.map₂ (ρ_ (H.map g)).inv ≫ G.map₂ (ρ_ (H.map g)).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← G.map₂_comp, Iso.inv_hom_id, G.map₂_id]; bicategory

/-- The naturality of associativity at a middle `g`, between its readings. -/
theorem core_assocNat_middle (H : P ⥤ᵖ P) (G : P ⥤ᵖ Q) {p q : P} (e : H.obj p ⟶ q)
    (eH : H.map (𝟙 p) ≅ 𝟙 (H.obj p)) (eG : (G.map (H.map (𝟙 p))) ≅ 𝟙 (G.obj (H.obj p)))
    (he : eG.hom = G.map₂ eH.hom ≫ (G.mapId _).hom) :
    Reads ((ρ_ (G.map (H.map (𝟙 p)) ≫ G.map e ≫ 𝟙 _)).hom ≫
        ((α_ _ _ _).inv ≫ (G.mapComp (H.map (𝟙 p)) e).inv ▷ 𝟙 _) ≫ (λ_ _).inv)
      (readComp ((whiskerRightIso eG (G.map e ≫ 𝟙 _) ≪≫ λ_ _) ≪≫ ρ_ _) (Iso.refl (𝟙 _)))
      (readComp (Iso.refl (𝟙 _))
        (ρ_ _ ≪≫ G.map₂Iso (whiskerRightIso eH e ≪≫ λ_ e)))
      ((ρ_ (G.map e)).hom ≫ (λ_ (G.map e)).inv) := by
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, comp_whiskerRight,
    G.map₂_whisker_right, G.map₂_left_unitor, he, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((G.mapComp (H.map (𝟙 p)) e).inv ≫ (G.mapComp (H.map (𝟙 p)) e).hom) ⊗≫
          G.map₂ eH.hom ▷ G.map e ⊗≫ ((G.mapComp (𝟙 _) e).inv ≫ (G.mapComp (𝟙 _) e).hom) ⊗≫
          (G.mapId (H.obj p)).hom ▷ G.map e ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory

/-- An opposite naturality reads as an opposite unit square when the squares cancel along units
read as unitors. -/
theorem core_invNat {a b : Q} {L L' u : a ⟶ b} {A I : a ⟶ a} {A' I' : b ⟶ b}
    (N : L ≫ A' ≅ A ≫ L') (N' : L' ≫ I' ≅ I ≫ L) (η : 𝟙 a ≅ A ≫ I) (η' : 𝟙 b ≅ A' ≫ I')
    (hM : SquareComm (idNat L) (pasteNat N N') η.hom η'.hom)
    (eA : A ≅ 𝟙 a) (eI : I ≅ 𝟙 a) (eA' : A' ≅ 𝟙 b) (eI' : I' ≅ 𝟙 b) (eL : L ≅ u) (eL' : L' ≅ u)
    (hN : Reads N.hom (readComp eL eA') (readComp eA eL') ((ρ_ u).hom ≫ (λ_ u).inv))
    (hη : Reads η.hom (Iso.refl _) (readComp eA eI) (λ_ (𝟙 a)).inv)
    (hη' : Reads η'.hom (Iso.refl _) (readComp eA' eI') (λ_ (𝟙 b)).inv) :
    Reads N'.hom (readComp eL' eI') (readComp eI eL) ((ρ_ u).hom ≫ (λ_ u).inv) := by
  obtain ⟨ν, hν⟩ : ∃ ν, Reads N'.hom (readComp eL' eI') (readComp eI eL) ν :=
    ⟨_, Reads.mk _ _ _⟩
  refine hν.of_eq rfl ?_
  have hc : Reads (pasteNat N N').hom (readComp eL (readComp eA' eI'))
      (readComp (readComp eA eI) eL)
      ((α_ _ _ _).inv ≫ ((ρ_ u).hom ≫ (λ_ u).inv) ▷ 𝟙 b ≫ (α_ _ _ _).hom ≫ 𝟙 a ◁ ν ≫
        (α_ _ _ _).inv) := by
    simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    exact Reads.associator_inv.comp (hN.whiskerRight.comp (Reads.associator.comp
      (hν.whiskerLeft.comp Reads.associator_inv)))
  have hid : Reads (idNat L).hom (readComp eL (Iso.refl (𝟙 b))) (readComp (Iso.refl (𝟙 a)) eL)
      ((ρ_ u).hom ≫ (λ_ u).inv) := by
    simp [Reads, readComp, idNat]
  unfold SquareComm at hM
  have h := (cancel_epi (readComp eL (Iso.refl (𝟙 b))).hom).1
    (((hη'.whiskerLeft (ep := eL)).comp hc).symm.trans
      ((hid.comp (hη.whiskerRight (ep := eL))).of_eq hM rfl))
  calc
    ν = 𝟙 _ ⊗≫ (u ◁ (λ_ (𝟙 b)).inv ≫ (α_ _ _ _).inv ≫ ((ρ_ u).hom ≫ (λ_ u).inv) ▷ 𝟙 b ≫
          (α_ _ _ _).hom ≫ 𝟙 a ◁ ν ≫ (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X X' Y Y' Z Z' : LinearModuleEnd k A}

/-- `f ⊗ (1 ⊗ 1)` at an object. -/
def readRightPair (f : X ⟶ X') (Y Z : LinearModuleEnd k A) (m : M) :
    ((tensorAssociator k A).tensorHom f
        ((tensorAssociator k A).tensorHom (𝟙 Y) (𝟙 Z))).hom.trans.app m ≅
      f.hom.trans.app (Y.1.obj (Z.1.obj m)) :=
  cellIso k A ((tensorAssociator k A).tensorHomIso (Iso.refl f)
      ((tensorAssociator k A).tensorIdIso Y Z)) m ≪≫
    readRight k A f ((tensorAssociator k A).tensorObj Y Z) m

/-- `(1 ⊗ 1) ⊗ g` at an object. -/
def readLeftPair (X Y : LinearModuleEnd k A) (g : Z ⟶ Z') (m : M) :
    ((tensorAssociator k A).tensorHom ((tensorAssociator k A).tensorHom (𝟙 X) (𝟙 Y))
        g).hom.trans.app m ≅ X.1.map (Y.1.map (g.hom.trans.app m)) :=
  cellIso k A ((tensorAssociator k A).tensorHomIso ((tensorAssociator k A).tensorIdIso X Y)
      (Iso.refl g)) m ≪≫
    readLeft k A ((tensorAssociator k A).tensorObj X Y) g m

/-- **The naturality of associativity at `f` reads as an identity square.** -/
theorem reads_assocNat_right (f : X ⟶ X') (Y Z : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocNat f (𝟙 Y) (𝟙 Z)).hom m)
      (readComp (readRight k A ((tensorAssociator k A).tensorHom f (𝟙 Y)) Z m ≪≫
        readRight k A f Y (Z.1.obj m)) (readAssoc k A X' Y Z m))
      (readComp (readAssoc k A X Y Z m) (readRightPair k A f Y Z m))
      ((ρ_ _).hom ≫ (λ_ _).inv) := by
  have e : readRightPair k A f Y Z m =
      whiskerRightIso (X.1.toPseudofunctor.map₂Iso
          (ρ_ (Y.1.map (𝟙 (Z.1.obj m))) ≪≫ Y.1.mapId (Z.1.obj m))) _ ≪≫
        whiskerRightIso (X.1.mapId _) _ ≪≫ λ_ (f.hom.trans.app (Y.1.obj (Z.1.obj m))) :=
    Iso.ext (by
      change (X.1.map₂ (cellApp k A ((tensorAssociator k A).tensorIdIso Y Z).hom m) ▷
          f.hom.trans.app (Y.1.obj (Z.1.obj m)) ≫ X.1.map (𝟙 _) ◁ 𝟙 _) ≫
        (X.1.mapId _).hom ▷ f.hom.trans.app (Y.1.obj (Z.1.obj m)) ≫ (λ_ _).hom = _
      erw [cellApp_tensorIdIso, Bicategory.whiskerLeft_id, Category.comp_id]
      simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
      rfl)
  rw [cellApp_assocNat_eq, e]
  exact core_assocNat_right Y.1.toPseudofunctor X.1.toPseudofunctor
    ((Y.1.toPseudofunctor.comp X.1.toPseudofunctor).mapId (Z.1.obj m)) rfl

/-- **The naturality of associativity at a middle `g` reads as an identity square.** -/
theorem reads_assocNat_middle (X : LinearModuleEnd k A) (g : Y ⟶ Y') (Z : LinearModuleEnd k A)
    (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocNat (𝟙 X) g (𝟙 Z)).hom m)
      (readComp (readRight k A ((tensorAssociator k A).tensorHom (𝟙 X) g) Z m ≪≫
        readLeft k A X g (Z.1.obj m)) (readAssoc k A X Y' Z m))
      (readComp (readAssoc k A X Y Z m)
        (readLeft k A X ((tensorAssociator k A).tensorHom g (𝟙 Z)) m ≪≫
          X.1.toPseudofunctor.map₂Iso (readRight k A g Z m)))
      ((ρ_ _).hom ≫ (λ_ _).inv) := by
  rw [cellApp_assocNat_eq]
  exact core_assocNat_middle Y.1.toPseudofunctor X.1.toPseudofunctor
    (g.hom.trans.app (Z.1.obj m)) (Y.1.mapId (Z.1.obj m))
    ((Y.1.toPseudofunctor.comp X.1.toPseudofunctor).mapId (Z.1.obj m))
    rfl

/-- **The naturality of associativity at a right `g` reads as an identity square.** -/
theorem reads_assocNat_left (X Y : LinearModuleEnd k A) (g : Z ⟶ Z') (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocNat (𝟙 X) (𝟙 Y) g).hom m)
      (readComp (readLeftPair k A X Y g m) (readAssoc k A X Y Z' m))
      (readComp (readAssoc k A X Y Z m)
        (readLeft k A X ((tensorAssociator k A).tensorHom (𝟙 Y) g) m ≪≫
          X.1.toPseudofunctor.map₂Iso (readLeft k A Y g m)))
      ((ρ_ _).hom ≫ (λ_ _).inv) := by
  have e : readLeftPair k A X Y g m =
      whiskerLeftIso (X.1.map (Y.1.map (g.hom.trans.app m))) (ρ_ _ ≪≫ X.1.mapId _) ≪≫
        ρ_ _ := Iso.ext (by
      change (X.1.map₂ (Y.1.map₂ (𝟙 (g.hom.trans.app m))) ▷ (X.1.map (𝟙 _) ≫ 𝟙 _) ≫
          X.1.map (Y.1.map (g.hom.trans.app m)) ◁
            cellApp k A ((tensorAssociator k A).tensorIdIso X Y).hom (Z'.1.obj m)) ≫
        (ρ_ _).hom = _
      rw [cellApp_tensorIdIso]
      simp only [Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂_id, id_whiskerRight,
        Category.id_comp]
      rfl)
  rw [cellApp_assocNat_eq, e]
  exact core_assocNat_left Y.1.toPseudofunctor X.1.toPseudofunctor

/-- The components of the modification law of the units of the associators. -/
theorem squareComm_assocUnit_cellIso (u : X ⟶ X') (v : Y ⟶ Y') (x : Z ⟶ Z') (m : M) :
    SquareComm (idNat (((tensorAssociator k A).tensorHom
        ((tensorAssociator k A).tensorHom u v) x).hom.trans.app m))
      (pasteNat (cellIso k A ((tensorAssociator k A).assocNat u v x) m)
        (cellIso k A ((tensorAssociator k A).assocInvNat u v x) m))
      (cellIso k A ((tensorAssociator k A).assocUnitIso X Y Z) m).hom
      (cellIso k A ((tensorAssociator k A).assocUnitIso X' Y' Z') m).hom :=
  congrArg (fun z => cellApp k A z m) ((tensorAssociator k A).assocUnitIso_squareComm u v x)

/-- **The naturality of the inverse associativity at `f` reads as an identity square.** -/
theorem reads_assocInvNat_right (f : X ⟶ X') (Y Z : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocInvNat f (𝟙 Y) (𝟙 Z)).hom m)
      (readComp (readRightPair k A f Y Z m) (readAssocInv k A X' Y Z m))
      (readComp (readAssocInv k A X Y Z m)
        (readRight k A ((tensorAssociator k A).tensorHom f (𝟙 Y)) Z m ≪≫
          readRight k A f Y (Z.1.obj m)))
      ((ρ_ _).hom ≫ (λ_ _).inv) :=
  core_invNat _ (cellIso k A ((tensorAssociator k A).assocInvNat f (𝟙 Y) (𝟙 Z)) m) _ _
    (squareComm_assocUnit_cellIso k A f (𝟙 Y) (𝟙 Z) m) _ _ _ _ _ _
    (reads_assocNat_right k A f Y Z m) (reads_assocUnitIso k A X Y Z m)
    (reads_assocUnitIso k A X' Y Z m)

/-- **The naturality of the inverse associativity at a middle `g` reads as an identity square.** -/
theorem reads_assocInvNat_middle (X : LinearModuleEnd k A) (g : Y ⟶ Y') (Z : LinearModuleEnd k A)
    (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocInvNat (𝟙 X) g (𝟙 Z)).hom m)
      (readComp (readLeft k A X ((tensorAssociator k A).tensorHom g (𝟙 Z)) m ≪≫
        X.1.toPseudofunctor.map₂Iso (readRight k A g Z m)) (readAssocInv k A X Y' Z m))
      (readComp (readAssocInv k A X Y Z m)
        (readRight k A ((tensorAssociator k A).tensorHom (𝟙 X) g) Z m ≪≫
          readLeft k A X g (Z.1.obj m)))
      ((ρ_ _).hom ≫ (λ_ _).inv) :=
  core_invNat _ (cellIso k A ((tensorAssociator k A).assocInvNat (𝟙 X) g (𝟙 Z)) m) _ _
    (squareComm_assocUnit_cellIso k A (𝟙 X) g (𝟙 Z) m) _ _ _ _ _ _
    (reads_assocNat_middle k A X g Z m) (reads_assocUnitIso k A X Y Z m)
    (reads_assocUnitIso k A X Y' Z m)

/-- **The naturality of the inverse associativity at a right `g` reads as an identity square.** -/
theorem reads_assocInvNat_left (X Y : LinearModuleEnd k A) (g : Z ⟶ Z') (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocInvNat (𝟙 X) (𝟙 Y) g).hom m)
      (readComp (readLeft k A X ((tensorAssociator k A).tensorHom (𝟙 Y) g) m ≪≫
        X.1.toPseudofunctor.map₂Iso (readLeft k A Y g m)) (readAssocInv k A X Y Z' m))
      (readComp (readAssocInv k A X Y Z m) (readLeftPair k A X Y g m))
      ((ρ_ _).hom ≫ (λ_ _).inv) :=
  core_invNat _ (cellIso k A ((tensorAssociator k A).assocInvNat (𝟙 X) (𝟙 Y) g) m) _ _
    (squareComm_assocUnit_cellIso k A (𝟙 X) (𝟙 Y) g m) _ _ _ _ _ _
    (reads_assocNat_left k A X Y g m) (reads_assocUnitIso k A X Y Z m)
    (reads_assocUnitIso k A X Y Z' m)

end FarTopology.Fusion.OppEnd

end
