/-
The first axiom of a monoidal homomorphism for alpha induction.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.JoinAssociahedron
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.JoinReadings
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaNatural
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.HTA1

/-!
# (HTA1) for alpha induction

A comparison of alpha induction that joins two actions by inverse associativities, with
associativity cells that read as joining three, satisfies (HTA1): read at an object this is the
associahedron between joining cells.

* `FarTopology.Fusion.hta1_alphaPseudo`: the law.
-/

universe w₀ w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {d : e ⟶ e}
  {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)] [∀ p q : B, Linear k (p ⟶ q)]
  {hlin : MB.IsLinear k}
  {χ : ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
    MB.tensor.comp (alphaPseudo H k hlin)}

set_option backward.isDefEq.respectTransparency false in
/-- The square of the comparison at an associator and an identity, read. -/
theorem reads_joinShift (hχ : JoinSquares H k hlin χ) (a b c p : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    Reads (cellApp k (algModule MB μ η)
        ((TensorComparison.χNat (S := MB.toTensorAssociator)
            (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χ (MB.assocApp a b c) (𝟙 p)).inv ≫
          ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHomIso (Iso.refl _)
            ((alphaPseudo H k hlin).mapId p)).hom ▷
            χ.app (MB.tensorObj a (MB.tensorObj b c), p)) m)
      (readComp (hχ.appIso (MB.tensorObj (MB.tensorObj a b) c) p m)
        (Iso.refl (((alphaPseudo H k hlin).map
          (MB.tensorHom (MB.assocApp a b c) (𝟙 p))).hom.trans.app m)))
      (readComp (OppEnd.readRight k (algModule MB μ η)
          ((alphaPseudo H k hlin).map (MB.assocApp a b c)) ((alphaPseudo H k hlin).obj p) m)
        (hχ.appIso (MB.tensorObj a (MB.tensorObj b c)) p m))
      (joinShift (algModule MB μ η) a b c p m).hom := by
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  have h := core_shiftReads (hχ.squareComm (MB.assocApp a b c) (𝟙 p) m)
    (cellApp k A ((OppEnd.tensorAssociator k A).tensorHomIso (Iso.refl _) (α.mapId p)).hom m)
    (OppEnd.readRight k A (α.map (MB.assocApp a b c)) (α.obj p) m)
  have hι : cellApp k A (α.mapId p).hom m = (A.actIdIso p m).hom := curryPseudo_mapId_app p m
  refine h.of_eq rfl ?_
  rw [← core_joinShift, ← core_splitNat_inner]
  erw [OppEnd.cellApp_tensorHomIso, hι, Bicategory.whiskerLeft_id, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The square of the comparison at an identity and an associator, read. -/
theorem reads_joinSlide (hχ : JoinSquares H k hlin χ) (a b c p : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    Reads (cellApp k (algModule MB μ η)
        ((TensorComparison.χNat (S := MB.toTensorAssociator)
            (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χ (𝟙 a) (MB.assocApp b c p)).inv ≫
          ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHomIso
            ((alphaPseudo H k hlin).mapId a) (Iso.refl _)).hom ▷
            χ.app (a, MB.tensorObj b (MB.tensorObj c p))) m)
      (readComp (hχ.appIso a (MB.tensorObj (MB.tensorObj b c) p) m)
        (Iso.refl (((alphaPseudo H k hlin).map
          (MB.tensorHom (𝟙 a) (MB.assocApp b c p))).hom.trans.app m)))
      (readComp (OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo H k hlin).obj a)
          ((alphaPseudo H k hlin).map (MB.assocApp b c p)) m)
        (hχ.appIso a (MB.tensorObj b (MB.tensorObj c p)) m))
      (joinSlide (algModule MB μ η) a b c p m).hom := by
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  have h := core_shiftReads (hχ.squareComm (𝟙 a) (MB.assocApp b c p) m)
    (cellApp k A ((OppEnd.tensorAssociator k A).tensorHomIso (α.mapId a) (Iso.refl _)).hom m)
    (OppEnd.readLeft k A (α.obj a) (α.map (MB.assocApp b c p)) m)
  have hι : ∀ n, cellApp k A (α.mapId a).hom n = (A.actIdIso a n).hom :=
    fun n => curryPseudo_mapId_app a n
  refine h.of_eq rfl ?_
  rw [← core_joinSlide, ← core_splitNat_outer]
  erw [OppEnd.cellApp_tensorHomIso, hι, (α.obj a).1.map₂_id, id_whiskerRight, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- **(HTA1) for alpha induction.** -/
theorem hta1_alphaPseudo (hχ : JoinSquares H k hlin χ)
    (ω : ∀ x y z, TensorComparison.AssocCell (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χ x y z)
    (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
      (hχ.readSource x y z m) (hχ.readTarget x y z m)
      (joinCell (algModule MB μ η) x y z m).hom) :
    TensorComparison.HTA1 χ ω MB.pentagonator
      (OppEnd.pentagonator k (algModule MB μ η)) := by
  intro a b c p
  let A := algModule MB μ η
  exact OppEnd.hta1_of_readings k A χ MB.pentagonator ω (fun x y n => actInvApp A x y n)
    (fun x y n => hχ.appIso x y n) (fun x y z n => joinCell A x y z n)
    (fun x y z n => core_readsUnitor (hω x y z n)) a b c p
    (fun m => (joinShift A a b c p m).hom) (reads_joinShift hχ a b c p)
    (fun m => (joinSlide A a b c p m).hom) (reads_joinSlide hχ a b c p)
    (fun m => (joinPentagon A a b c p m).hom) (fun m => core_readsRefl rfl)
    (fun m => (joinPass A a b (actInvApp A c p m)).hom)
    (fun m => core_transReads (hχ.trans_eq a b) (hχ.appIso c p m))
    (fun m => joinCell_associahedron A a b c p m)

end FarTopology.Fusion

end
