/-
The open triangle of alpha induction, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.OpenUnitAxiom
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.TriangleMiddle
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.TriangleOuter
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellNatural
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence

/-!
# The open triangle at an object

The two middle 2-unitors read as a unitor and as the image of the one of the source, so the open
triangle of alpha induction holds at an object exactly when the values of the two unit cells
satisfy the open triangle of cancellations.

* `FarTopology.Fusion.JoinSquares.unitTriangleRel_of_triangle`: the law at every object.
* `FarTopology.Fusion.JoinSquares.triangle_of_unitTriangleRel`: the converse at a detecting one.
-/

universe w₀ w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u} [Bicategory.{w, v} Q] {a b c : Q}

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] (K : P ⥤ᵖ Q) {n : P}

/-- The comparison of the two sides of a middle triangle over identities reads as a unitor. -/
theorem core_middleUnitor {g : K.obj n ⟶ K.obj n} (v : g ≅ 𝟙 _) :
    Reads (trivComp (trivMap K (Iso.refl (𝟙 n))) (Iso.refl (𝟙 _)) ≪≫
        (trivComp (Iso.refl (𝟙 _)) (trivComp v (Iso.refl (𝟙 _)))).symm).hom
      ((whiskerRightIso (K.mapId n) (𝟙 _) ≪≫ λ_ (𝟙 _)) ≪≫ Iso.refl (𝟙 _))
      (readComp (Iso.refl (𝟙 _)) (ρ_ g ≪≫ v))
      (λ_ (𝟙 _)).inv := by
  simp only [Reads, readComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.refl_hom,
    Iso.refl_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_id, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, Category.assoc, Category.id_comp, Category.comp_id,
    id_whiskerRight]
  calc
    _ = (K.mapId n).hom ▷ 𝟙 _ ⊗≫ (v.inv ≫ v.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {d : e ⟶ e}
  {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)] [∀ p q : B, Linear k (p ⟶ q)]
  {hlin : MB.IsLinear k}
  {χe : Bicategory.Equivalence
    (((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor)
    (MB.tensor.comp (alphaPseudo H k hlin))}
  (hχ : JoinSquares H k hlin χe.hom)
  {ω : ∀ x y z, TensorComparison.AssocCell (S := MB.toTensorAssociator)
    (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χe.hom x y z}
  (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
    (hχ.readSource x y z m) (hχ.readTarget x y z m) (joinCell (algModule MB μ η) x y z m).hom)
  {J : (endMonad MB.toTensorAssociator μ η).Alg}
  (hJ : ∀ (X Y : LinearModuleEnd k (algModule MB μ η)) (t t' : X ⟶ Y),
    Function.Bijective ((endEval X Y J).map : (t ⟶ t') → _))
  (a c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg)

/-- The middle 2-unitor of the opposite tensor product reads as a unitor. -/
theorem reads_middleApp :
    Reads (cellApp k (algModule MB μ η)
        ((OppEnd.twoUnitors k (algModule MB μ η)).middleApp
          ((alphaPseudo (μ := μ) (η := η) H k hlin).obj a) ((alphaPseudo H k hlin).obj c)).hom m)
      (readComp (OppEnd.readAssoc k (algModule MB μ η) ((alphaPseudo H k hlin).obj a)
        (OppEnd.tensorUnit k (algModule MB μ η)).unit ((alphaPseudo H k hlin).obj c) m)
        (JoinSquares.readLastLeg a c m))
      (JoinSquares.readRightLeg a c m)
      (λ_ (𝟙 ((algModule MB μ η).actObj a ((algModule MB μ η).actObj c m)))).hom := by
  let A := algModule MB μ η
  let X := (alphaPseudo (μ := μ) (η := η) H k hlin).obj a
  let Y := (alphaPseudo (μ := μ) (η := η) H k hlin).obj c
  have h : Reads (cellIso k A (OppEnd.muIso k A X Y) m).hom
      (JoinSquares.readRightLeg (μ := μ) (η := η) (H := H) (k := k) (hlin := hlin) a c m)
      (readComp (OppEnd.readAssoc k A X (OppEnd.tensorUnit k A).unit Y m)
        (JoinSquares.readLastLeg a c m)) (λ_ _).symm.hom :=
    (core_middleUnitor ((ModuleTwoFunctor.id A).comp X.1).toPseudofunctor _).of_eq
      (OppEnd.muIso_cellApp k A X Y m) rfl
  exact Reads.inv h

/-- The image of the middle 2-unitor of the source reads as that image. -/
theorem reads_middleImage :
    Reads (cellApp k (algModule MB μ η)
        (((alphaPseudo (μ := μ) (η := η) H k hlin).mapComp
            (MB.assocApp a MB.tensorUnit.unit c) (MB.tensorHom (𝟙 a) (MB.tensorUnit.lApp c))).inv ≫
          (alphaPseudo H k hlin).map₂ (MB.twoUnitors.middleApp a c).hom) m)
      (readComp
        (Iso.refl ((algModule MB μ η).actHom (MB.assocApp a MB.tensorUnit.unit c) (𝟙 m)))
        (Iso.refl ((algModule MB μ η).actHom
          (MB.tensorHom (𝟙 a) (MB.tensorUnit.lApp c)) (𝟙 m))))
      (Iso.refl ((algModule MB μ η).actHom
        (MB.tensorHom (MB.tensorUnit.rApp a) (𝟙 c)) (𝟙 m)))
      (middleImage (algModule MB μ η) a c m).hom :=
  core_readsSame rfl

namespace JoinSquares

/-- The open triangle of alpha induction at `a` and `c`. -/
abbrev Triangle : Prop :=
  LegsComm (Bicategory.sqVPaste ((hχ.unitData hω hJ).unitMiddle a c)
      ((hχ.unitData hω hJ).unitLast a c))
    ((hχ.unitData hω hJ).unitRight a c)
    ((OppEnd.twoUnitors k (algModule MB μ η)).middleApp
      ((alphaPseudo H k hlin).obj a) ((alphaPseudo H k hlin).obj c)).hom
    (((alphaPseudo H k hlin).mapComp _ _).inv ≫
      (alphaPseudo H k hlin).map₂ (MB.twoUnitors.middleApp a c).hom)

/-- The squares of the open triangle at an object commute exactly when the values of the unit
cells satisfy the open triangle of cancellations. -/
theorem triangleAt_iff :
    LegsComm (cellIso k (algModule MB μ η) (Bicategory.sqVPaste
          ((hχ.unitData hω hJ).unitMiddle a c) ((hχ.unitData hω hJ).unitLast a c)) m)
        (cellIso k (algModule MB μ η) ((hχ.unitData hω hJ).unitRight a c) m)
        (cellApp k (algModule MB μ η) ((OppEnd.twoUnitors k (algModule MB μ η)).middleApp
          ((alphaPseudo H k hlin).obj a) ((alphaPseudo H k hlin).obj c)).hom m)
        (cellApp k (algModule MB μ η) (((alphaPseudo H k hlin).mapComp _ _).inv ≫
          (alphaPseudo H k hlin).map₂ (MB.twoUnitors.middleApp a c).hom) m) ↔
      UnitTriangleRel (algModule MB μ η) a c m
        (hχ.rightCancelAt hJ a ((algModule MB μ η).actObj c m)) (hχ.leftCancelAt hJ a c m) :=
  legsComm_iff_of_reads
    ((hχ.reads_unitMiddle hω hJ a c m).sqVPaste (hχ.reads_unitLast hω hJ a c m))
    (hχ.reads_unitRight hω hJ a c m) (reads_middleApp a c m) (reads_middleImage a c m)

/-- The open triangle gives that of cancellations at every object. -/
theorem unitTriangleRel_of_triangle (h : hχ.Triangle hω hJ a c) :
    UnitTriangleRel (algModule MB μ η) a c m
      (hχ.rightCancelAt hJ a ((algModule MB μ η).actObj c m)) (hχ.leftCancelAt hJ a c m) :=
  (hχ.triangleAt_iff hω hJ a c m).1 (congrArg (fun θ => cellApp k (algModule MB μ η) θ m) h)

/-- The open triangle holds when that of cancellations does at a detecting object. -/
theorem triangle_of_unitTriangleRel
    (h : UnitTriangleRel (algModule MB μ η) a c J
      (hχ.rightCancelAt hJ a ((algModule MB μ η).actObj c J)) (hχ.leftCancelAt hJ a c J)) :
    hχ.Triangle hω hJ a c :=
  detect_ext hJ ((hχ.triangleAt_iff hω hJ a c J).2 h)

end JoinSquares

end FarTopology.Fusion

end
