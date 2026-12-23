/-
The monoidality cell of a composite half-braiding, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.AssociatorCell
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidalityCore
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Threefold
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Interchange

/-!
# The monoidality cell of a composite half-braiding, read at an object

In the opposite tensor product the monoidality cell of a composite half-braiding reads as unitors
when those of the factors do, the composite family at `X ⊗ Y` being read along the interchange of
its two middle factors.

* `FarTopology.Fusion.OppEnd.readTensorMonoidal`: the composite family at `X ⊗ Y`, read as the
  composite of those at `X` and at `Y`.
* `FarTopology.Fusion.OppEnd.reads_tensorMonoidality`: the law.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b : LinearModuleEnd k A}
  (h : BraidFamily (monoidal k A).toTensorAssociator a)
  (g : BraidFamily (monoidal k A).toTensorAssociator b) (X Y : LinearModuleEnd k A) (m : M)

/-- The interchange of the passing at `X` of the left factor with that at `Y` of the right
factor. -/
def readMiddle :
    a.1.map (X.1.map ((g Y).hom.trans.app m)) ≫ (h X).hom.trans.app (Y.1.obj (b.1.obj m)) ≅
      (h X).hom.trans.app (b.1.obj (Y.1.obj m)) ≫ X.1.map (a.1.map ((g Y).hom.trans.app m)) :=
  (h X).hom.trans.naturality ((g Y).hom.trans.app m)

/-- The interchange past a pentagonator reads as the inverse naturality square. -/
theorem reads_interchangePast :
    Reads (cellApp k A (interchangePast (monoidal k A).pentagonator h g X Y).hom m)
      (readComp (readRight k A ((tensorAssociator k A).tensorHom (h X) (𝟙 b)) Y m ≪≫
          readRight k A (h X) b (Y.1.obj m))
        (readComp (readRight k A ((tensorAssociator k A).assocApp X a b) Y m ≪≫
            readAssoc k A X a b (Y.1.obj m))
          (readComp (readAssoc k A X ((tensorAssociator k A).tensorObj a b) Y m)
            (readComp (readLeft k A X ((tensorAssociator k A).assocApp a b Y) m ≪≫ X.1.mapId _)
              (readLeft k A X ((tensorAssociator k A).tensorHom (𝟙 a) (g Y)) m ≪≫
                X.1.toPseudofunctor.map₂Iso (readLeft k A a (g Y) m))))))
      (readComp (readAssoc k A ((tensorAssociator k A).tensorObj a X) b Y m)
        (readComp (readLeft k A ((tensorAssociator k A).tensorObj a X) (g Y) m)
          (readComp (readRight k A (h X) ((tensorAssociator k A).tensorObj Y b) m)
            (readAssoc k A X a ((tensorAssociator k A).tensorObj Y b) m))))
      (interchangeCell (readMiddle k A h g X Y m)) := by
  exact core_interchangePast (Q := M)
    (q₀ := readRight k A (h X) ((tensorAssociator k A).tensorObj b Y) m)
    (p₀ := readLeft k A ((tensorAssociator k A).tensorObj X a) (g Y) m)
    (b₁ := readAssoc k A ((tensorAssociator k A).tensorObj X a) b Y m)
    (b₂ := readAssoc k A X a ((tensorAssociator k A).tensorObj b Y) m)
    (readMiddle k A h g X Y m)
    (cellIso k A ((monoidal k A).pentagonator.app X a b Y) m)
    (cellIso k A ((tensorAssociator k A).assocNat (h X) (𝟙 b) (𝟙 Y) ≪≫ whiskerLeftIso _
      ((tensorAssociator k A).tensorHomIso (Iso.refl (h X))
        ((tensorAssociator k A).tensorIdIso b Y))) m)
    (cellIso k A (((tensorAssociator k A).assocNat (𝟙 X) (𝟙 a) (g Y)).symm ≪≫
      whiskerRightIso ((tensorAssociator k A).tensorHomIso ((tensorAssociator k A).tensorIdIso X a)
        (Iso.refl (g Y))) _) m)
    (cellIso k A ((tensorAssociator k A).tensorInterchange (h X) (g Y)) m)
    (reads_pentagonator k A m X a b Y)
    (core_natStep (Q := M)
      (T := cellIso k A ((tensorAssociator k A).tensorHomIso (Iso.refl (h X))
        ((tensorAssociator k A).tensorIdIso b Y)) m)
      (N := cellIso k A ((tensorAssociator k A).assocNat (h X) (𝟙 b) (𝟙 Y)) m)
      (reads_assocNat_right k A (h X) b Y m))
    (core_natChange (Q := M)
      (T := cellIso k A ((tensorAssociator k A).tensorHomIso
        ((tensorAssociator k A).tensorIdIso X a) (Iso.refl (g Y))) m)
      (N := cellIso k A ((tensorAssociator k A).assocNat (𝟙 X) (𝟙 a) (g Y)) m)
      (reads_assocNat_left k A X a (g Y) m))
    (reads_tensorInterchange k A (h X) (g Y) m)

/-- The two passings of the right factor brought together read as coherence. -/
theorem reads_gatherRight :
    Reads (cellApp k A (gatherRight (monoidal k A).pentagonator (a := a) g X Y).hom m)
      (readComp (readRight k A ((tensorAssociator k A).tensorHom (𝟙 a) (g X)) Y m ≪≫
          readLeft k A a (g X) (Y.1.obj m))
        (readComp (readRight k A ((tensorAssociator k A).assocInvApp a X b) Y m ≪≫
            readAssocInv k A a X b (Y.1.obj m))
          (readComp (readAssoc k A ((tensorAssociator k A).tensorObj a X) b Y m)
            (readLeft k A ((tensorAssociator k A).tensorObj a X) (g Y) m))))
      (readComp (readAssoc k A a ((tensorAssociator k A).tensorObj b X) Y m)
        (readComp (readLeft k A a ((tensorAssociator k A).tensorHom (g X) (𝟙 Y)) m ≪≫
            a.1.toPseudofunctor.map₂Iso (readRight k A (g X) Y m))
          (readComp (readLeft k A a ((tensorAssociator k A).assocApp X b Y) m ≪≫ a.1.mapId _)
            (readComp (readLeft k A a ((tensorAssociator k A).tensorHom (𝟙 X) (g Y)) m ≪≫
                a.1.toPseudofunctor.map₂Iso (readLeft k A X (g Y) m))
              (readAssocInv k A a X ((tensorAssociator k A).tensorObj Y b) m)))))
      (gatherCell (a.1.map ((g X).hom.trans.app (Y.1.obj m)))
        (a.1.map (X.1.map ((g Y).hom.trans.app m)))) := by
  exact core_gatherRight (Q := M)
    (a₁ := readAssoc k A a ((tensorAssociator k A).tensorObj X b) Y m)
    (bi := readAssocInv k A a X ((tensorAssociator k A).tensorObj b Y) m)
    (cellIso k A (pentagonLeftIso (monoidal k A).pentagonator a X b Y) m)
    (cellIso k A (whiskerLeftIso _ ((tensorAssociator k A).tensorHomIso
        ((tensorAssociator k A).tensorIdIso a X).symm (Iso.refl (g Y))) ≪≫
      ((tensorAssociator k A).assocInvNat (𝟙 a) (𝟙 X) (g Y)).symm) m)
    (cellIso k A ((tensorAssociator k A).assocNat (𝟙 a) (g X) (𝟙 Y)) m)
    ((Reads.inv (η := (cellIso k A (pentagonLeftIso (monoidal k A).pentagonator a X b Y) m).symm)
      (η' := cohIso (Q := M) (a.1.obj (X.1.obj (b.1.obj (Y.1.obj m)))))
      (reads_pentagonLeftIso k A m a X b Y)).of_eq rfl (cohIso_inv (Q := M) _))
    (core_natChangeRight (Q := M)
      (T := cellIso k A ((tensorAssociator k A).tensorHomIso
        ((tensorAssociator k A).tensorIdIso a X) (Iso.refl (g Y))) m)
      (T₀ := cellIso k A ((tensorAssociator k A).tensorHomIso
        ((tensorAssociator k A).tensorIdIso a X).symm (Iso.refl (g Y))) m) rfl
      (N := cellIso k A ((tensorAssociator k A).assocInvNat (𝟙 a) (𝟙 X) (g Y)) m)
      (reads_assocInvNat_left k A a X (g Y) m))
    (reads_assocNat_middle k A a (g X) Y m)

/-- The two passings of the left factor brought together read as coherence. -/
theorem reads_gatherLeft :
    Reads (cellApp k A (gatherLeft (monoidal k A).pentagonator (b := b) h X Y).hom m)
      (readComp (readRight k A (h X) ((tensorAssociator k A).tensorObj Y b) m)
        (readComp (readAssoc k A X a ((tensorAssociator k A).tensorObj Y b) m)
          (readComp (readLeft k A X ((tensorAssociator k A).assocInvApp a Y b) m ≪≫
              X.1.map₂Iso (readAssocInv k A a Y b m) ≪≫ X.1.mapId _)
            (readLeft k A X ((tensorAssociator k A).tensorHom (h Y) (𝟙 b)) m ≪≫
              X.1.toPseudofunctor.map₂Iso (readRight k A (h Y) b m)))))
      (readComp (readAssocInv k A ((tensorAssociator k A).tensorObj a X) Y b m)
        (readComp (readRight k A ((tensorAssociator k A).tensorHom (h X) (𝟙 Y)) b m ≪≫
            readRight k A (h X) Y (b.1.obj m))
          (readComp (readRight k A ((tensorAssociator k A).assocApp X a Y) b m ≪≫
              readAssoc k A X a Y (b.1.obj m))
            (readComp (readRight k A ((tensorAssociator k A).tensorHom (𝟙 X) (h Y)) b m ≪≫
                readLeft k A X (h Y) (b.1.obj m))
              (readAssoc k A X ((tensorAssociator k A).tensorObj Y a) b m)))))
      (gatherCell ((h X).hom.trans.app (Y.1.obj (b.1.obj m)))
        (X.1.map ((h Y).hom.trans.app (b.1.obj m)))) := by
  exact core_gatherLeft (Q := M)
    (bi := readAssocInv k A ((tensorAssociator k A).tensorObj X a) Y b m)
    (d := readAssoc k A X ((tensorAssociator k A).tensorObj a Y) b m)
    (cellIso k A (pentagonRightIso (monoidal k A).pentagonator X a Y b) m)
    (cellIso k A ((tensorAssociator k A).assocNat (𝟙 X) (h Y) (𝟙 b)).symm m)
    (cellIso k A (whiskerRightIso ((tensorAssociator k A).tensorHomIso (Iso.refl (h X))
        ((tensorAssociator k A).tensorIdIso Y b).symm) _ ≪≫
      (tensorAssociator k A).assocInvNat (h X) (𝟙 Y) (𝟙 b)) m)
    (reads_pentagonRightIso k A m X a Y b)
    ((Reads.inv (η := cellIso k A ((tensorAssociator k A).assocNat (𝟙 X) (h Y) (𝟙 b)) m)
      (η' := ρ_ (X.1.map ((h Y).hom.trans.app (b.1.obj m))) ≪≫ (λ_ _).symm)
      (reads_assocNat_middle k A X (h Y) b m)))
    (core_natStepLeft (Q := M)
      (T := cellIso k A ((tensorAssociator k A).tensorHomIso (Iso.refl (h X))
        ((tensorAssociator k A).tensorIdIso Y b)) m)
      (T₀ := cellIso k A ((tensorAssociator k A).tensorHomIso (Iso.refl (h X))
        ((tensorAssociator k A).tensorIdIso Y b).symm) m) rfl
      (N := cellIso k A ((tensorAssociator k A).assocInvNat (h X) (𝟙 Y) (𝟙 b)) m)
      (reads_assocInvNat_right k A (h X) Y b m))

/-- The associators between the two passings read as coherence. -/
theorem reads_middleAssociators :
    Reads (cellApp k A (middleAssociators (monoidal k A).pentagonator (a := a) (b := b) X Y).hom m)
      (readComp (readLeft k A a ((tensorAssociator k A).assocApp X Y b) m ≪≫ a.1.mapId _)
        (readComp (readAssocInv k A a X ((tensorAssociator k A).tensorObj Y b) m)
          (readAssocInv k A ((tensorAssociator k A).tensorObj a X) Y b m)))
      (readComp (readAssocInv k A a ((tensorAssociator k A).tensorObj X Y) b m)
        (readRight k A ((tensorAssociator k A).assocInvApp a X Y) b m ≪≫
          readAssocInv k A a X Y (b.1.obj m)))
      (cohThreeTwo (Q := M) (a.1.obj (X.1.obj (Y.1.obj (b.1.obj m))))) := by
  exact core_middleAssociators (Q := M)
    (a₀ := readAssoc k A a ((tensorAssociator k A).tensorObj X Y) b m)
    (a₃ := readAssoc k A ((tensorAssociator k A).tensorObj a X) Y b m)
    (cellIso k A ((tensorAssociator k A).assocCounitIso a
      ((tensorAssociator k A).tensorObj X Y) b).symm m)
    (cellIso k A (pentagonLeftIso (monoidal k A).pentagonator a X Y b).symm m)
    (cellIso k A ((tensorAssociator k A).assocUnitIso
      ((tensorAssociator k A).tensorObj a X) Y b).symm m)
    (reads_assocCounitIso_inv k A a ((tensorAssociator k A).tensorObj X Y) b m)
    (reads_pentagonLeftIso k A m a X Y b)
    (Reads.inv (η := cellIso k A ((tensorAssociator k A).assocUnitIso
        ((tensorAssociator k A).tensorObj a X) Y b) m)
      (η' := (λ_ (𝟙 (a.1.obj (X.1.obj (Y.1.obj (b.1.obj m)))))).symm)
      (reads_assocUnitIso k A ((tensorAssociator k A).tensorObj a X) Y b m))

variable {k A h g X Y m}

/-- The monoidality cell of the right factor, tensored on the left, reads as unitors. -/
theorem reads_tensorLeftIso3_monoidality
    (Rg : MonoidalityCell (monoidal k A).toTensorAssociator g X Y)
    (rg : (g ((tensorAssociator k A).tensorObj X Y)).hom.trans.app m ≅
      (g X).hom.trans.app (Y.1.obj m) ≫ X.1.map ((g Y).hom.trans.app m))
    (hg : Reads (cellApp k A Rg.hom m)
      (readComp (readAssoc k A b X Y m) (readComp rg (readAssoc k A X Y b m)))
      (readComp (readRight k A (g X) Y m)
        (readComp (readAssoc k A X b Y m) (readLeft k A X (g Y) m)))
      (passTensorCell ((g X).hom.trans.app (Y.1.obj m)) (X.1.map ((g Y).hom.trans.app m)))) :
    Reads (cellApp k A ((tensorAssociator k A).tensorLeftIso3 a Rg.symm).hom m)
      (readComp (readLeft k A a ((tensorAssociator k A).tensorHom (g X) (𝟙 Y)) m ≪≫
            a.1.toPseudofunctor.map₂Iso (readRight k A (g X) Y m))
        (readComp (readLeft k A a ((tensorAssociator k A).assocApp X b Y) m ≪≫ a.1.mapId _)
          (readLeft k A a ((tensorAssociator k A).tensorHom (𝟙 X) (g Y)) m ≪≫
            a.1.toPseudofunctor.map₂Iso (readLeft k A X (g Y) m))))
      (readComp (readLeft k A a ((tensorAssociator k A).assocApp b X Y) m ≪≫ a.1.mapId _)
        (readComp (readLeft k A a (g ((tensorAssociator k A).tensorObj X Y)) m ≪≫
            (a.1.toPseudofunctor.map₂Iso rg ≪≫ a.1.mapComp _ _))
          (readLeft k A a ((tensorAssociator k A).assocApp X Y b) m ≪≫ a.1.mapId _)))
      (passTensorCellIso (a.1.map ((g X).hom.trans.app (Y.1.obj m)))
        (a.1.map (X.1.map ((g Y).hom.trans.app m)))).inv := by
  have h₀ := core_imageThree (Q := M) (P := M) a.1.toPseudofunctor
    (Reads.inv (η := cellIso k A Rg m)
      (η' := passTensorCellIso (Q := M) ((g X).hom.trans.app (Y.1.obj m))
        (X.1.map ((g Y).hom.trans.app m))) hg)
  have h₁ := Reads.transComp₃ (Q := M) (reads_tensorLeftIso3 k A a Rg.symm m) h₀
  refine core_reads_congr (Q := M) h₁
    (congrArg₂ readComp rfl (congrArg₂ readComp ?_ rfl))
    (congrArg₂ readComp ?_ (congrArg₂ readComp rfl ?_)) <;>
  exact core_refl_map₂' (Q := M) (P := M) a.1.toPseudofunctor _ _ rfl

/-- The monoidality cell of the left factor, tensored on the right, reads as unitors. -/
theorem reads_tensorRightIso3_monoidality
    (Rh : MonoidalityCell (monoidal k A).toTensorAssociator h X Y)
    (rh : (h ((tensorAssociator k A).tensorObj X Y)).hom.trans.app (b.1.obj m) ≅
      (h X).hom.trans.app (Y.1.obj (b.1.obj m)) ≫ X.1.map ((h Y).hom.trans.app (b.1.obj m)))
    (hh : Reads (cellApp k A Rh.hom (b.1.obj m))
      (readComp (readAssoc k A a X Y (b.1.obj m))
        (readComp rh (readAssoc k A X Y a (b.1.obj m))))
      (readComp (readRight k A (h X) Y (b.1.obj m))
        (readComp (readAssoc k A X a Y (b.1.obj m)) (readLeft k A X (h Y) (b.1.obj m))))
      (passTensorCell ((h X).hom.trans.app (Y.1.obj (b.1.obj m)))
        (X.1.map ((h Y).hom.trans.app (b.1.obj m))))) :
    Reads (cellApp k A ((tensorAssociator k A).tensorRightIso3 Rh.symm b).hom m)
      (readComp (readRight k A ((tensorAssociator k A).tensorHom (h X) (𝟙 Y)) b m ≪≫
            readRight k A (h X) Y (b.1.obj m))
        (readComp (readRight k A ((tensorAssociator k A).assocApp X a Y) b m ≪≫
              readAssoc k A X a Y (b.1.obj m))
          (readRight k A ((tensorAssociator k A).tensorHom (𝟙 X) (h Y)) b m ≪≫
                readLeft k A X (h Y) (b.1.obj m))))
      (readComp (readRight k A ((tensorAssociator k A).assocApp a X Y) b m ≪≫
          readAssoc k A a X Y (b.1.obj m))
        (readComp (readRight k A (h ((tensorAssociator k A).tensorObj X Y)) b m ≪≫ rh)
          (readRight k A ((tensorAssociator k A).assocApp X Y a) b m ≪≫
            readAssoc k A X Y a (b.1.obj m))))
      (passTensorCellIso ((h X).hom.trans.app (Y.1.obj (b.1.obj m)))
        (X.1.map ((h Y).hom.trans.app (b.1.obj m)))).inv := by
  exact Reads.transComp₃ (Q := M) (reads_tensorRightIso3 k A Rh.symm b m)
    (Reads.inv (η := cellIso k A Rh (b.1.obj m))
      (η' := passTensorCellIso (Q := M) ((h X).hom.trans.app (Y.1.obj (b.1.obj m)))
        (X.1.map ((h Y).hom.trans.app (b.1.obj m)))) hh)

variable (k A h g X Y m)

/-- The composite family at `X ⊗ Y` read as the composite of those at `X` and at `Y`, along
readings of the families of the factors. -/
def readTensorMonoidal
    (rh : (h ((tensorAssociator k A).tensorObj X Y)).hom.trans.app (b.1.obj m) ≅
      (h X).hom.trans.app (Y.1.obj (b.1.obj m)) ≫ X.1.map ((h Y).hom.trans.app (b.1.obj m)))
    (rg : (g ((tensorAssociator k A).tensorObj X Y)).hom.trans.app m ≅
      (g X).hom.trans.app (Y.1.obj m) ≫ X.1.map ((g Y).hom.trans.app m)) :
    (tensorFamily h g ((tensorAssociator k A).tensorObj X Y)).hom.trans.app m ≅
      (a.1.map ((g X).hom.trans.app (Y.1.obj m)) ≫ (h X).hom.trans.app (b.1.obj (Y.1.obj m))) ≫
        X.1.map (a.1.map ((g Y).hom.trans.app m) ≫ (h Y).hom.trans.app (b.1.obj m)) :=
  readTensorFamily k A h g ((tensorAssociator k A).tensorObj X Y) m ≪≫
    readComp (a.1.toPseudofunctor.map₂Iso rg ≪≫ a.1.mapComp _ _) rh ≪≫
      mergeIso (readMiddle k A h g X Y m) (X.1.mapComp _ _)

set_option maxHeartbeats 1000000 in
/-- **The monoidality cell of a composite half-braiding reads as unitors.** -/
theorem reads_tensorMonoidality
    (Rh : ∀ X Y, MonoidalityCell (monoidal k A).toTensorAssociator h X Y)
    (Rg : ∀ X Y, MonoidalityCell (monoidal k A).toTensorAssociator g X Y)
    (rh : (h ((tensorAssociator k A).tensorObj X Y)).hom.trans.app (b.1.obj m) ≅
      (h X).hom.trans.app (Y.1.obj (b.1.obj m)) ≫ X.1.map ((h Y).hom.trans.app (b.1.obj m)))
    (rg : (g ((tensorAssociator k A).tensorObj X Y)).hom.trans.app m ≅
      (g X).hom.trans.app (Y.1.obj m) ≫ X.1.map ((g Y).hom.trans.app m))
    (hh : Reads (cellApp k A (Rh X Y).hom (b.1.obj m))
      (readComp (readAssoc k A a X Y (b.1.obj m))
        (readComp rh (readAssoc k A X Y a (b.1.obj m))))
      (readComp (readRight k A (h X) Y (b.1.obj m))
        (readComp (readAssoc k A X a Y (b.1.obj m)) (readLeft k A X (h Y) (b.1.obj m))))
      (passTensorCell ((h X).hom.trans.app (Y.1.obj (b.1.obj m)))
        (X.1.map ((h Y).hom.trans.app (b.1.obj m)))))
    (hg : Reads (cellApp k A (Rg X Y).hom m)
      (readComp (readAssoc k A b X Y m) (readComp rg (readAssoc k A X Y b m)))
      (readComp (readRight k A (g X) Y m)
        (readComp (readAssoc k A X b Y m) (readLeft k A X (g Y) m)))
      (passTensorCell ((g X).hom.trans.app (Y.1.obj m)) (X.1.map ((g Y).hom.trans.app m)))) :
    Reads (cellApp k A (tensorMonoidality (monoidal k A).pentagonator Rh Rg X Y).hom m)
      (readComp (readAssoc k A ((tensorAssociator k A).tensorObj a b) X Y m)
        (readComp (readTensorMonoidal k A h g X Y m rh rg)
          (readAssoc k A X Y ((tensorAssociator k A).tensorObj a b) m)))
      (readComp (readRight k A (tensorFamily h g X) Y m ≪≫
          readTensorFamily k A h g X (Y.1.obj m))
        (readComp (readAssoc k A X ((tensorAssociator k A).tensorObj a b) Y m)
          (readLeft k A X (tensorFamily h g Y) m ≪≫
            X.1.toPseudofunctor.map₂Iso (readTensorFamily k A h g Y m))))
      (passTensorCell
        (a.1.map ((g X).hom.trans.app (Y.1.obj m)) ≫ (h X).hom.trans.app (b.1.obj (Y.1.obj m)))
        (X.1.map (a.1.map ((g Y).hom.trans.app m) ≫ (h Y).hom.trans.app (b.1.obj m)))) := by
  let S := (monoidal k A).toTensorAssociator
  let ym := Y.1.obj m
  let f₁ := readAssoc k A a b Y m
  let f₂ := readLeft k A a (g Y) m
  let f₃ := readAssocInv k A a Y b m
  let f₄ := readRight k A (h Y) b m
  let f₅ := readAssoc k A Y a b m
  have hL₀ := (reads_leftComp_via k A X (S.assocApp a b Y)
      (S.tensorHom (𝟙 a) (g Y) ≫ S.assocInvApp a Y b ≫ S.tensorHom (h Y) (𝟙 b) ≫
        S.assocApp Y a b) m f₁ (readComp f₂ (readComp f₃ (readComp f₄ f₅)))).comp
    (Reads.whiskerLeft ((reads_leftComp_via k A X (S.tensorHom (𝟙 a) (g Y))
        (S.assocInvApp a Y b ≫ S.tensorHom (h Y) (𝟙 b) ≫ S.assocApp Y a b) m f₂
        (readComp f₃ (readComp f₄ f₅))).comp
      (Reads.whiskerLeft ((reads_leftComp_via k A X (S.assocInvApp a Y b)
          (S.tensorHom (h Y) (𝟙 b) ≫ S.assocApp Y a b) m f₃ (readComp f₄ f₅)).comp
        (Reads.whiskerLeft (reads_leftComp_via k A X (S.tensorHom (h Y) (𝟙 b))
          (S.assocApp Y a b) m f₄ f₅))))))
  have hL₁ := core_imageFactors (Q := M) (P := M) X.1.toPseudofunctor hL₀
  have hL := core_reads_congr (Q := M) hL₁ rfl
    (congrArg₂ readComp
      (show (readLeft k A X (S.assocApp a b Y) m ≪≫ X.1.map₂Iso f₁) ≪≫ X.1.mapId _ =
          readLeft k A X (S.assocApp a b Y) m ≪≫ X.1.mapId _ from
        core_refl_map₂ (Q := M) (P := M) X.1.toPseudofunctor _ _ rfl)
      (congrArg₂ readComp rfl (congrArg₂ readComp (Iso.trans_assoc _ _ _)
        (congrArg₂ readComp rfl
          (show (readLeft k A X (S.assocApp Y a b) m ≪≫ X.1.map₂Iso f₅) ≪≫ X.1.mapId _ =
              readLeft k A X (S.assocApp Y a b) m ≪≫ X.1.mapId _ from
            core_refl_map₂ (Q := M) (P := M) X.1.toPseudofunctor _ _ rfl)))))
  let g₁ := readAssoc k A a b X ym
  let g₂ := readLeft k A a (g X) ym
  let g₃ := readAssocInv k A a X b ym
  let g₄ := readRight k A (h X) b ym
  let g₅ := readAssoc k A X a b ym
  have hR₀ := (reads_rightComp_via k A (S.assocApp a b X)
      (S.tensorHom (𝟙 a) (g X) ≫ S.assocInvApp a X b ≫ S.tensorHom (h X) (𝟙 b) ≫
        S.assocApp X a b) Y m g₁ (readComp g₂ (readComp g₃ (readComp g₄ g₅)))).comp
    (Reads.whiskerLeft ((reads_rightComp_via k A (S.tensorHom (𝟙 a) (g X))
        (S.assocInvApp a X b ≫ S.tensorHom (h X) (𝟙 b) ≫ S.assocApp X a b) Y m g₂
        (readComp g₃ (readComp g₄ g₅))).comp
      (Reads.whiskerLeft ((reads_rightComp_via k A (S.assocInvApp a X b)
          (S.tensorHom (h X) (𝟙 b) ≫ S.assocApp X a b) Y m g₃ (readComp g₄ g₅)).comp
        (Reads.whiskerLeft (reads_rightComp_via k A (S.tensorHom (h X) (𝟙 b))
          (S.assocApp X a b) Y m g₄ g₅))))))
  have hR₁ := core_reads_pre (Q := M) (hR₀.of_eq rfl (core_idChain (Q := M)))
    (readDrop (a.1.map ((g X).hom.trans.app ym)) ((h X).hom.trans.app (b.1.obj ym)))
  have hR := (core_reads_congr (Q := M) hR₁ (Iso.trans_assoc _ _ _) rfl).of_eq rfl
    (core_readDrop_inv (Q := M) (a.1.map ((g X).hom.trans.app ym))
      ((h X).hom.trans.app (b.1.obj ym)))
  have hw : Reads (cellApp k A ((tensorAssociator k A).whiskerTensorRight
      ((tensorAssociator k A).assocCounitIso a X Y).symm b).symm.hom m)
      (readComp (readRight k A ((tensorAssociator k A).assocInvApp a X Y) b m ≪≫
          readAssocInv k A a X Y (b.1.obj m))
        (readRight k A ((tensorAssociator k A).assocApp a X Y) b m ≪≫
          readAssoc k A a X Y (b.1.obj m)))
      (Iso.refl (𝟙 _)) (λ_ (𝟙 (a.1.obj (X.1.obj (Y.1.obj (b.1.obj m)))))).hom :=
    core_reads_cancel (Q := M)
      (η := cellIso k A ((tensorAssociator k A).whiskerTensorRight
        ((tensorAssociator k A).assocCounitIso a X Y).symm b) m)
      (core_isTriv_congr (Q := M) (isTriv_whiskerTensorRight k A m a X Y b) rfl
        (congrArg₂ trivComp (readRight_assocInv_eq k A m a X Y b).symm
          (readRight_assoc_eq k A m a X Y b).symm))
  have key := core_tensorMonoidality (Q := M)
    (eF := readRight k A (tensorFamily h g X) Y m ≪≫ readTensorFamily k A h g X ym)
    (eG := readLeft k A X (tensorFamily h g Y) m ≪≫
      X.1.toPseudofunctor.map₂Iso (readTensorFamily k A h g Y m))
    (readMiddle k A h g X Y m) (X.1.mapComp _ _)
    (cellIso k A (rightComp (S := S) ((tensorAssociator k A).assocApp a b X) _ Y ≪≫
      whiskerLeftIso _ (rightComp (S := S) ((tensorAssociator k A).tensorHom (𝟙 a) (g X)) _ Y ≪≫
      whiskerLeftIso _ (rightComp (S := S) ((tensorAssociator k A).assocInvApp a X b) _ Y ≪≫
      whiskerLeftIso _ (rightComp (S := S) ((tensorAssociator k A).tensorHom (h X) (𝟙 b))
        ((tensorAssociator k A).assocApp X a b) Y)))) m)
    (cellIso k A (leftComp (S := S) X _ _ ≪≫ whiskerLeftIso _ (leftComp (S := S) X _ _ ≪≫
      whiskerLeftIso _ (leftComp (S := S) X _ _ ≪≫
        whiskerLeftIso _ (leftComp (S := S) X _ _)))) m)
    (cellIso k A (interchangePast (monoidal k A).pentagonator h g X Y) m)
    (cellIso k A (gatherRight (monoidal k A).pentagonator g X Y) m)
    (cellIso k A ((tensorAssociator k A).tensorLeftIso3 a (Rg X Y).symm) m)
    (cellIso k A ((monoidal k A).pentagonator.app a b X Y) m)
    (cellIso k A (gatherLeft (monoidal k A).pentagonator h X Y) m)
    (cellIso k A (middleAssociators (monoidal k A).pentagonator X Y) m)
    (cellIso k A ((tensorAssociator k A).tensorRightIso3 (Rh X Y).symm b) m)
    (cellIso k A ((tensorAssociator k A).whiskerTensorRight
      ((tensorAssociator k A).assocCounitIso a X Y).symm b).symm m)
    (cellIso k A ((monoidal k A).pentagonator.app X Y a b) m)
    hR hL (reads_interchangePast k A h g X Y m) (reads_gatherRight k A g X Y m)
    (reads_tensorLeftIso3_monoidality (Rg X Y) rg hg) (reads_pentagonator k A m a b X Y)
    (reads_gatherLeft k A h X Y m) (reads_middleAssociators k A X Y m)
    (reads_tensorRightIso3_monoidality (Rh X Y) rh hh) hw (reads_pentagonator k A m X Y a b)
  have e := core_readDropFurther (Q := M)
    (readAssoc k A a b ((tensorAssociator k A).tensorObj X Y) m)
    (readLeft k A a (g ((tensorAssociator k A).tensorObj X Y)) m)
    (readAssocInv k A a ((tensorAssociator k A).tensorObj X Y) b m)
    (readRight k A (h ((tensorAssociator k A).tensorObj X Y)) b m)
    (readAssoc k A ((tensorAssociator k A).tensorObj X Y) a b m)
    (a.1.toPseudofunctor.map₂Iso rg ≪≫ a.1.mapComp _ _) rh
  have et : readTensorMonoidal k A h g X Y m rh rg = _ := (Iso.trans_assoc _ _ _).symm.trans
    ((congrArg (· ≪≫ mergeIso (readMiddle k A h g X Y m) (X.1.mapComp _ _)) e).trans
      (Iso.trans_assoc _ _ _))
  rw [et]
  exact Reads.inv (η' := (passTensorCellIso (Q := M) _ _).symm) key

end FarTopology.Fusion.OppEnd

end
