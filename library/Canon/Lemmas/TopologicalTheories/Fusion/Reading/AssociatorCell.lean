/-
The cell of an associator as a square over endofunctors.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.AssociatorCellCore
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Pentagon
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Structure

/-!
# The associator cell as a square over endofunctors

The two bracketings of a threefold composite family read, at an endofunctor `X` and an object `m`,
as one composite `E`. The cell over the associator reads as the identity square over `E`.

* `FarTopology.Fusion.OppEnd.readFamilyRight`, `FarTopology.Fusion.OppEnd.readFamilyLeft`: the
  readings of the two bracketings.
* `FarTopology.Fusion.OppEnd.cellSquare_associatorCell`: the law.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The coherence between three identities and two, as an isomorphism. -/
def cohIso (o : Q) : 𝟙 o ≫ 𝟙 o ≫ 𝟙 o ≅ 𝟙 o ≫ 𝟙 o := Iso.refl _ ≪⊗≫ Iso.refl _

/-- Its inverse is coherence. -/
theorem cohIso_inv (o : Q) : (cohIso o).inv = cohTwoThree o := by
  simp only [cohIso, cohTwoThree, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b c : LinearModuleEnd k A}

/-- The constraint of a composite tensored on the left reads along further readings. -/
theorem reads_leftComp_via {a a' a'' : LinearModuleEnd k A} (X : LinearModuleEnd k A) (f : a ⟶ a')
    (g : a' ⟶ a'') (m : M) {u : a.1.obj m ⟶ a'.1.obj m} {v : a'.1.obj m ⟶ a''.1.obj m}
    (ef : f.hom.trans.app m ≅ u) (eg : g.hom.trans.app m ≅ v) :
    Reads (cellApp k A (leftComp (S := (monoidal k A).toTensorAssociator) X f g).hom m)
      (readLeft k A X (f ≫ g) m ≪≫ X.1.map₂Iso (readComp ef eg))
      (readComp (readLeft k A X f m ≪≫ X.1.map₂Iso ef) (readLeft k A X g m ≪≫ X.1.map₂Iso eg))
      (X.1.mapComp u v).hom :=
  (readComp_trans (Q := M) (readLeft k A X f m) (X.1.map₂Iso ef) (readLeft k A X g m)
    (X.1.map₂Iso eg)).symm ▸
    Reads.trans (Q := M) (reads_leftComp k A X f g m)
      (core_reads_mapComp (Q := M) (P := M) X.1.toPseudofunctor ef eg)

/-- The constraint of a composite tensored on the right reads along further readings. -/
theorem reads_rightComp_via {a a' a'' : LinearModuleEnd k A} (f : a ⟶ a') (g : a' ⟶ a'')
    (X : LinearModuleEnd k A) (m : M) {u : a.1.obj (X.1.obj m) ⟶ a'.1.obj (X.1.obj m)}
    {v : a'.1.obj (X.1.obj m) ⟶ a''.1.obj (X.1.obj m)} (ef : f.hom.trans.app (X.1.obj m) ≅ u)
    (eg : g.hom.trans.app (X.1.obj m) ≅ v) :
    Reads (cellApp k A (rightComp (S := (monoidal k A).toTensorAssociator) f g X).hom m)
      (readRight k A (f ≫ g) X m ≪≫ readComp ef eg)
      (readComp (readRight k A f X m ≪≫ ef) (readRight k A g X m ≪≫ eg)) (𝟙 (u ≫ v)) :=
  (readComp_trans (Q := M) (readRight k A f X m) ef (readRight k A g X m) eg).symm ▸
    core_reads_id_trans (Q := M) (reads_rightComp k A f g X m) (readComp ef eg)

variable (h : BraidFamily (monoidal k A).toTensorAssociator a)
  (g : BraidFamily (monoidal k A).toTensorAssociator b)
  (l : BraidFamily (monoidal k A).toTensorAssociator c)
  (X : LinearModuleEnd k A) (m : M)

/-- The threefold composite half-braiding bracketed to the right, at an object. -/
def readFamilyRight :
    (tensorFamily h (tensorFamily g l) X).hom.trans.app m ≅
      a.1.map (b.1.map ((l X).hom.trans.app m) ≫ (g X).hom.trans.app (c.1.obj m)) ≫
        (h X).hom.trans.app (b.1.obj (c.1.obj m)) :=
  readTensorFamily k A h (tensorFamily g l) X m ≪≫
    whiskerRightIso (a.1.map₂Iso (readTensorFamily k A g l X m)) _

/-- The threefold composite half-braiding bracketed to the left, at an object. -/
def readFamilyLeft :
    (tensorFamily (tensorFamily h g) l X).hom.trans.app m ≅
      a.1.map (b.1.map ((l X).hom.trans.app m) ≫ (g X).hom.trans.app (c.1.obj m)) ≫
        (h X).hom.trans.app (b.1.obj (c.1.obj m)) :=
  readTensorFamily k A (tensorFamily h g) l X m ≪≫
    whiskerLeftIso _ (readTensorFamily k A h g X (c.1.obj m)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (a.1.mapComp _ _).symm _

set_option maxHeartbeats 1000000 in
/-- **The associator cell as a square**: it is the identity square between the readings of the
two bracketings. -/
theorem cellSquare_associatorCell :
    cellSquare k A (associatorCell (monoidal k A).pentagonator h g l) X m =
      Bicategory.conjSquare
        (X.1.toPseudofunctor.idOver
          (a.1.map (b.1.map ((l X).hom.trans.app m) ≫ (g X).hom.trans.app (c.1.obj m)) ≫
            (h X).hom.trans.app (b.1.obj (c.1.obj m))))
        (readFamilyLeft k A h g l X m).symm (readFamilyRight k A h g l X m).symm := by
  let cm := c.1.obj m
  let ν := a.1.mapComp (b.1.map ((l X).hom.trans.app m)) ((g X).hom.trans.app cm)
  let S := (monoidal k A).toTensorAssociator
  let f₁ := readAssoc k A b c X m
  let f₂ := readLeft k A b (l X) m
  let f₃ := readAssocInv k A b X c m
  let f₄ := readRight k A (g X) c m
  let f₅ := readAssoc k A X b c m
  have hL₀ := (reads_leftComp_via k A a (S.assocApp b c X)
      (S.tensorHom (𝟙 b) (l X) ≫ S.assocInvApp b X c ≫ S.tensorHom (g X) (𝟙 c) ≫
        S.assocApp X b c) m f₁ (readComp f₂ (readComp f₃ (readComp f₄ f₅)))).comp
    (Reads.whiskerLeft ((reads_leftComp_via k A a (S.tensorHom (𝟙 b) (l X))
        (S.assocInvApp b X c ≫ S.tensorHom (g X) (𝟙 c) ≫ S.assocApp X b c) m f₂
        (readComp f₃ (readComp f₄ f₅))).comp
      (Reads.whiskerLeft ((reads_leftComp_via k A a (S.assocInvApp b X c)
          (S.tensorHom (g X) (𝟙 c) ≫ S.assocApp X b c) m f₃ (readComp f₄ f₅)).comp
        (Reads.whiskerLeft (reads_leftComp_via k A a (S.tensorHom (g X) (𝟙 c))
          (S.assocApp X b c) m f₄ f₅))))))
  have hL₁ := core_imageFactors (Q := M) (P := M) a.1.toPseudofunctor hL₀
  have hL := core_reads_congr (Q := M) hL₁ rfl
    (congrArg₂ readComp
      (show (readLeft k A a (S.assocApp b c X) m ≪≫ a.1.map₂Iso f₁) ≪≫ a.1.mapId _ =
          readLeft k A a (S.assocApp b c X) m ≪≫ a.1.mapId _ from
        core_refl_map₂ (Q := M) (P := M) a.1.toPseudofunctor _ _ rfl)
      (congrArg₂ readComp rfl (congrArg₂ readComp (Iso.trans_assoc _ _ _)
        (congrArg₂ readComp rfl
          (show (readLeft k A a (S.assocApp X b c) m ≪≫ a.1.map₂Iso f₅) ≪≫ a.1.mapId _ =
              readLeft k A a (S.assocApp X b c) m ≪≫ a.1.mapId _ from
            core_refl_map₂ (Q := M) (P := M) a.1.toPseudofunctor _ _ rfl)))))
  let g₁ := readAssoc k A a b X cm
  let g₂ := readLeft k A a (g X) cm
  let g₃ := readAssocInv k A a X b cm
  let g₄ := readRight k A (h X) b cm
  let g₅ := readAssoc k A X a b cm
  have hR₀ := (reads_rightComp_via k A (S.assocApp a b X)
      (S.tensorHom (𝟙 a) (g X) ≫ S.assocInvApp a X b ≫ S.tensorHom (h X) (𝟙 b) ≫
        S.assocApp X a b) c m g₁ (readComp g₂ (readComp g₃ (readComp g₄ g₅)))).comp
    (Reads.whiskerLeft ((reads_rightComp_via k A (S.tensorHom (𝟙 a) (g X))
        (S.assocInvApp a X b ≫ S.tensorHom (h X) (𝟙 b) ≫ S.assocApp X a b) c m g₂
        (readComp g₃ (readComp g₄ g₅))).comp
      (Reads.whiskerLeft ((reads_rightComp_via k A (S.assocInvApp a X b)
          (S.tensorHom (h X) (𝟙 b) ≫ S.assocApp X a b) c m g₃ (readComp g₄ g₅)).comp
        (Reads.whiskerLeft (reads_rightComp_via k A (S.tensorHom (h X) (𝟙 b))
          (S.assocApp X a b) c m g₄ g₅))))))
  have hR₁ := core_reads_post (Q := M) (Reads.inv (η := cellIso k A
      (rightComp (S := S) (S.assocApp a b X) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) (S.tensorHom (𝟙 a) (g X)) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) (S.assocInvApp a X b) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) (S.tensorHom (h X) (𝟙 b))
        (S.assocApp X a b) c)))) m) (η' := Iso.refl _)
      (hR₀.of_eq rfl (core_idChain (Q := M))))
    (λ_ _ ≪≫ whiskerLeftIso (a.1.map ((g X).hom.trans.app cm))
      (λ_ _ ≪≫ ρ_ ((h X).hom.trans.app (b.1.obj cm))))
  have hR := (core_reads_congr (Q := M) hR₁ rfl (Iso.trans_assoc _ _ _)).of_eq rfl
    (core_coherenceTail (Q := M) (a.1.map ((g X).hom.trans.app cm))
      ((h X).hom.trans.app (b.1.obj cm)))
  have key := core_associatorCell (Q := M)
    (eT₀ := readRight k A ((tensorAssociator k A).assocApp a b c) X m ≪≫
      readAssoc k A a b c (X.1.obj m))
    (eA₁ := readAssoc k A a ((tensorAssociator k A).tensorObj b c) X m)
    (eL₁ := readLeft k A a ((tensorAssociator k A).assocApp b c X) m ≪≫
      a.1.mapId (b.1.obj (c.1.obj (X.1.obj m))))
    (eB₁ := readAssoc k A ((tensorAssociator k A).tensorObj a b) c X m)
    (eB₂ := readAssoc k A a b ((tensorAssociator k A).tensorObj c X) m)
    (eC₁ := readAssoc k A a b ((tensorAssociator k A).tensorObj X c) m)
    (eC₂ := readAssocInv k A ((tensorAssociator k A).tensorObj a b) X c m)
    (eC₃ := readRight k A ((tensorAssociator k A).assocApp a b X) c m ≪≫
      readAssoc k A a b X cm)
    (eC₄ := readAssoc k A a ((tensorAssociator k A).tensorObj b X) c m)
    (eL₃ := readLeft k A a ((tensorAssociator k A).assocInvApp b X c) m ≪≫
      a.1.map₂Iso (readAssocInv k A b X c m) ≪≫ a.1.mapId _)
    (eC₅ := readAssoc k A a ((tensorAssociator k A).tensorObj X b) c m)
    (eL₅ := readLeft k A a ((tensorAssociator k A).assocApp X b c) m ≪≫ a.1.mapId _)
    (eB := readAssocInv k A a X ((tensorAssociator k A).tensorObj b c) m)
    (eC₆ := readRight k A ((tensorAssociator k A).assocInvApp a X b) c m ≪≫
      readAssocInv k A a X b cm)
    (eC₇ := readAssoc k A ((tensorAssociator k A).tensorObj a X) b c m)
    (eC₈ := readAssoc k A ((tensorAssociator k A).tensorObj X a) b c m)
    (eA₃ := readAssoc k A X a ((tensorAssociator k A).tensorObj b c) m)
    (eD₁ := readRight k A ((tensorAssociator k A).assocApp X a b) c m ≪≫
      readAssoc k A X a b cm)
    (eD₂ := readAssoc k A X ((tensorAssociator k A).tensorObj a b) c m)
    (eT' := readLeft k A X ((tensorAssociator k A).assocApp a b c) m ≪≫ X.1.mapId _)
    (eL₂ := readLeft k A a ((tensorAssociator k A).tensorHom (𝟙 b) (l X)) m ≪≫
      a.1.map₂Iso (readLeft k A b (l X) m))
    (eL₂' := readLeft k A ((tensorAssociator k A).tensorObj a b) (l X) m)
    (eL₄ := readLeft k A a ((tensorAssociator k A).tensorHom (g X) (𝟙 c)) m ≪≫
      a.1.map₂Iso (readRight k A (g X) c m))
    (eL₄' := readRight k A ((tensorAssociator k A).tensorHom (𝟙 a) (g X)) c m ≪≫
      readLeft k A a (g X) cm)
    (eR := readRight k A (h X) ((tensorAssociator k A).tensorObj b c) m)
    (eR' := readRight k A ((tensorAssociator k A).tensorHom (h X) (𝟙 b)) c m ≪≫
      readRight k A (h X) b cm)
    (eL := readLeft k A a (tensorFamily g l X) m ≪≫
      a.1.map₂Iso (readTensorFamily k A g l X m))
    (eN := readRight k A (tensorFamily h g X) c m ≪≫ readTensorFamily k A h g X cm)
    ν
    (cellIso k A (leftComp (S := S) a _ _ ≪≫ whiskerLeftIso _ (leftComp (S := S) a _ _ ≪≫
      whiskerLeftIso _ (leftComp (S := S) a _ _ ≪≫
        whiskerLeftIso _ (leftComp (S := S) a _ _)))) m)
    (cellIso k A ((monoidal k A).pentagonator.app a b c X) m)
    (cellIso k A (((tensorAssociator k A).assocNat (𝟙 a) (𝟙 b) (l X)).symm ≪≫
      whiskerRightIso ((tensorAssociator k A).tensorHomIso ((tensorAssociator k A).tensorIdIso a b)
        (Iso.refl (l X))) _) m)
    (cellIso k A (pentagonRightIso (monoidal k A).pentagonator a b X c) m)
    (cellIso k A ((tensorAssociator k A).assocNat (𝟙 a) (g X) (𝟙 c)).symm m)
    (cellIso k A (pentagonLeftIso (monoidal k A).pentagonator a X b c).symm m)
    (cellIso k A (whiskerLeftIso _ ((tensorAssociator k A).tensorHomIso (Iso.refl (h X))
        ((tensorAssociator k A).tensorIdIso b c).symm) ≪≫
      ((tensorAssociator k A).assocNat (h X) (𝟙 b) (𝟙 c)).symm) m)
    (cellIso k A ((monoidal k A).pentagonator.app X a b c).symm m)
    (cellIso k A (rightComp (S := S) ((tensorAssociator k A).assocApp a b X) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) ((tensorAssociator k A).tensorHom (𝟙 a) (g X)) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) ((tensorAssociator k A).assocInvApp a X b) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) ((tensorAssociator k A).tensorHom (h X) (𝟙 b))
        ((tensorAssociator k A).assocApp X a b) c)))).symm m)
    hL
    (reads_pentagonator k A m a b c X)
    (core_natChange (Q := M)
      (T := cellIso k A ((tensorAssociator k A).tensorHomIso
        ((tensorAssociator k A).tensorIdIso a b) (Iso.refl (l X))) m)
      (N := cellIso k A ((tensorAssociator k A).assocNat (𝟙 a) (𝟙 b) (l X)) m)
      (reads_assocNat_left k A a b (l X) m))
    (reads_pentagonRightIso k A m a b X c)
    (Reads.inv (η := cellIso k A ((tensorAssociator k A).assocNat (𝟙 a) (g X) (𝟙 c)) m)
      (η' := ρ_ (a.1.map ((g X).hom.trans.app cm)) ≪≫ (λ_ _).symm)
      (reads_assocNat_middle k A a (g X) c m))
    (reads_pentagonLeftIso k A m a X b c)
    (core_natChangeRight (Q := M)
      (T := cellIso k A ((tensorAssociator k A).tensorHomIso (Iso.refl (h X))
        ((tensorAssociator k A).tensorIdIso b c)) m)
      (T₀ := cellIso k A ((tensorAssociator k A).tensorHomIso (Iso.refl (h X))
        ((tensorAssociator k A).tensorIdIso b c).symm) m) rfl
      (N := cellIso k A ((tensorAssociator k A).assocNat (h X) (𝟙 b) (𝟙 c)) m)
      (reads_assocNat_right k A (h X) b c m))
    ((Reads.inv (η := cellIso k A ((monoidal k A).pentagonator.app X a b c) m)
      (η' := cohIso (Q := M) (X.1.obj (a.1.obj (b.1.obj (c.1.obj m)))))
      (reads_pentagonator k A m X a b c)).of_eq rfl (cohIso_inv (Q := M) _))
    hR
  exact core_associatorSquare (Q := M) (readRight k A _ X m) _ (X.1.mapId _) _ _
    (λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ ((h X).hom.trans.app (b.1.obj cm))))
    (λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ν.symm ((h X).hom.trans.app (b.1.obj cm)))
    (core_familyFirst (Q := M) _ _ (a.1.map₂Iso (readTensorFamily k A g l X m)) _ _ _)
    (core_familyTail (Q := M) _ _ _ _ (readTensorFamily k A h g X cm) _
      ((α_ _ _ _).symm ≪≫ whiskerRightIso ν.symm ((h X).hom.trans.app (b.1.obj cm))))
    (cellIso k A (associatorCell (monoidal k A).pentagonator h g l X) m)
    (Iso.ext (Category.comp_id _)) key (core_associatorEta (Q := M) _ ν)

end FarTopology.Fusion.OppEnd
