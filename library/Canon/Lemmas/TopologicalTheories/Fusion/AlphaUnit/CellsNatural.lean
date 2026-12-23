/-
The unit cells of alpha induction are natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.SplitNatural
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.UnitCellsDef

/-!
# The unit cells of alpha induction are natural

At a detecting object the unit cells read as the two cancellations, which are natural along
successive 1-morphisms.

* `FarTopology.Fusion.JoinSquares.leftUnitCellNatural`,
  `FarTopology.Fusion.JoinSquares.rightUnitCellNatural`: the laws.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u} [Bicategory.{w, v} Q] {a b : Q}

/-- A unit square is an identity square along its isomorphism of legs. -/
theorem squareComm_of_isUnitSquare {u g : a ⟶ b} (n : u ≫ 𝟙 b ≅ 𝟙 a ≫ g) (κ : u ≅ g)
    (h : IsUnitSquare n.hom κ.hom (Iso.refl (𝟙 a)) (Iso.refl (𝟙 b))) :
    SquareComm n (ρ_ u ≪≫ κ ≪≫ (λ_ g).symm) (𝟙 _) (𝟙 _) := by
  unfold IsUnitSquare at h
  simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id] at h
  simp only [SquareComm, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_id,
    Category.id_comp, id_whiskerRight, Category.comp_id]
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {d : e ⟶ e}
  {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)] [∀ p q : B, Linear k (p ⟶ q)]
  {hlin : MB.IsLinear k}
  {χ : ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
    MB.tensor.comp (alphaPseudo H k hlin)}
  (hχ : JoinSquares H k hlin χ)

namespace JoinSquares

/-- The square of the unit reads as the square of the section at an identity. -/
theorem cellIso_unitSquare (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    cellIso k (algModule MB μ η) (λ_ hχ.unitHom ≪≫ (ρ_ hχ.unitHom).symm ≪≫
      whiskerLeftIso hχ.unitHom
        ((alphaPseudo (μ := μ) (η := η) H k hlin).mapId MB.tensorUnit.unit).symm) m =
      unitSectionNat (algModule MB μ η) (𝟙 m) := by
  have hi : cellIso k (algModule MB μ η)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).mapId MB.tensorUnit.unit) m =
      (algModule MB μ η).actIdIso MB.tensorUnit.unit m :=
    Iso.ext (curryPseudo_mapId_app MB.tensorUnit.unit m)
  refine Iso.ext (Eq.trans ?_ (congrArg Iso.hom (unitSectionNat_id (algModule MB μ η) m)).symm)
  exact congrArg (fun z => (λ_ (unitSection (algModule MB μ η) m)).hom ≫
    (ρ_ (unitSection (algModule MB μ η) m)).inv ≫ unitSection (algModule MB μ η) m ◁ z)
    (congrArg Iso.inv hi)

variable {J : (endMonad MB.toTensorAssociator μ η).Alg}
  (hJ : ∀ (X Y : LinearModuleEnd k (algModule MB μ η)) (t t' : X ⟶ Y),
    Function.Bijective ((endEval X Y J).map : (t ⟶ t') → _))

/-- **The left unit cells are natural.** -/
theorem leftUnitCellNatural :
    TensorComparison.LeftUnitCellNatural (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η)) (U := MB.tensorUnit)
      (U' := OppEnd.tensorUnit k (algModule MB μ η)) χ hχ.unitHom
      (fun c => hχ.leftUnitCellAt hJ c) := by
  intro c c' f
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  let U' := OppEnd.tensorUnit k A
  refine detect_ext hJ ?_
  have hn : SquareComm (cellIso k A (U'.lNat (α.map f)) J)
      (ρ_ _ ≪≫ ρ_ (A.actHom f (𝟙 J)) ≪≫ (λ_ (A.actHom f (𝟙 J))).symm)
      (readLeftUnitor (α.obj c) J).hom (readLeftUnitor (α.obj c') J).hom :=
    squareComm_of_isUnitSquare (cellIso k A (U'.lNat (α.map f)) J) (ρ_ _)
      (OppEnd.cellApp_lNat k A (α.map f) J)
  let ιn := λ_ hχ.unitHom ≪≫ (ρ_ hχ.unitHom).symm ≪≫
    whiskerLeftIso hχ.unitHom (α.mapId MB.tensorUnit.unit).symm
  have a₁ : SquareComm
      (cellIso k A ((OppEnd.tensorAssociator k A).tensorNat ιn (idNat (α.map f))) J)
      (sqVPaste (unitSectionNat A (A.actHom f (𝟙 J))) (unitSectionNat A (𝟙 (A.actObj c' J))))
      (OppEnd.readRight k A hχ.unitHom (α.obj c) J).hom
      (OppEnd.readRight k A hχ.unitHom (α.obj c') J).hom := by
    rw [← hχ.cellIso_unitSquare (A.actObj c' J)]
    exact squareComm_of_reads
      (n := cellIso k A ((OppEnd.tensorAssociator k A).tensorNat ιn (idNat (α.map f))) J)
      (OppEnd.reads_tensorNat_idRight k A ιn (α.map f) J)
  have a₄ : SquareComm (cellIso k A (α.mapSquare (MB.tensorUnit.lNat f)) J)
      (A.actNat (MB.tensorUnit.lNat f) (idNat (𝟙 J))) (𝟙 _) (𝟙 _) := by
    rw [← A.free_mapSquare]
    exact SquareComm.refl _
  have hm := squareComm_readPaste a₁
    (squareComm_readPaste (hχ.squareComm (𝟙 MB.tensorUnit.unit) f J) (i := Iso.refl _)
      (i' := Iso.refl _) a₄)
  exact squareComm_conj hn hm (hχ.reads_leftUnitCellAt hJ c) (hχ.reads_leftUnitCellAt hJ c')
    (SquareComm.inv _ _ (unitLeftCell_squareComm_split A f J))

/-- **The right unit cells are natural.** -/
theorem rightUnitCellNatural :
    TensorComparison.RightUnitCellNatural (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η)) (U := MB.tensorUnit)
      (U' := OppEnd.tensorUnit k (algModule MB μ η)) χ hχ.unitHom
      (fun a => hχ.rightUnitCellAt hJ a) := by
  intro a a' f
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  let U' := OppEnd.tensorUnit k A
  refine detect_ext hJ ?_
  have hn : SquareComm (cellIso k A (U'.rNat (α.map f)) J)
      (ρ_ _ ≪≫ splitAt A f (𝟙 J) ≪≫ (λ_ (A.actHom f (𝟙 J))).symm)
      (readRightUnitor (α.obj a) J).hom (readRightUnitor (α.obj a') J).hom := by
    refine squareComm_of_isUnitSquare (cellIso k A (U'.rNat (α.map f)) J) (splitAt A f (𝟙 J)) ?_
    refine (OppEnd.cellApp_rNat k A (α.map f) J).of_eq rfl ?_
    rw [splitAt_id]
    exact congrArg (fun z => z ▷ A.actHom f (𝟙 J) ≫ (λ_ (A.actHom f (𝟙 J))).hom)
      (actBy_mapId A a J)
  let ιn := λ_ hχ.unitHom ≪≫ (ρ_ hχ.unitHom).symm ≪≫
    whiskerLeftIso hχ.unitHom (α.mapId MB.tensorUnit.unit).symm
  have b₁ : SquareComm
      (cellIso k A ((OppEnd.tensorAssociator k A).tensorNat (idNat (α.map f)) ιn) J)
      (sqVPaste ((A.actBy a).mapSquare (unitSectionNat A (𝟙 J)))
        ((actTrans A f).naturality (unitSection A J)).symm)
      (OppEnd.readLeft k A (α.obj a) hχ.unitHom J).hom
      (OppEnd.readLeft k A (α.obj a') hχ.unitHom J).hom := by
    rw [← hχ.cellIso_unitSquare J]
    exact squareComm_of_reads
      (n := cellIso k A ((OppEnd.tensorAssociator k A).tensorNat (idNat (α.map f)) ιn) J)
      (OppEnd.reads_tensorNat_idLeft k A (α.map f) ιn J)
  have a₄ : SquareComm (cellIso k A (α.mapSquare (MB.tensorUnit.rNat f)) J)
      (A.actNat (MB.tensorUnit.rNat f) (idNat (𝟙 J))) (𝟙 _) (𝟙 _) := by
    rw [← A.free_mapSquare]
    exact SquareComm.refl _
  have hm := squareComm_readPaste b₁
    (squareComm_readPaste (hχ.squareComm f (𝟙 MB.tensorUnit.unit) J) (i := Iso.refl _)
      (i' := Iso.refl _) a₄)
  exact squareComm_conj hm hn (hχ.reads_rightUnitCellAt hJ a) (hχ.reads_rightUnitCellAt hJ a')
    (unitRightCell_squareComm_split A f J)

end JoinSquares

end FarTopology.Fusion

end
