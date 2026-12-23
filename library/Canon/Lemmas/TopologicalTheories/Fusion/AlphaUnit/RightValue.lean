/-
The squares of the source of a right unit cell of alpha induction.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.UnitCellsDef

/-!
# The values of the right unit cells

The transformation underlying the source of a right unit cell reads, with its naturality, as the
section, the join and the right unitor. Hence a right unit cell with the middle cancellation as
value at an object has it at every object equivalent to that one, and the right unit cell of the
unit has it everywhere.

* `FarTopology.Fusion.JoinSquares.readUnitRight_squareComm`: the naturality.
* `FarTopology.Fusion.JoinSquares.reads_rightUnit_of_retraction`: transport of the value.
* `FarTopology.Fusion.JoinSquares.reads_rightUnitCellAt_unit`: the value at the unit.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u} [Bicategory.{w, v} Q] {a b c a' b' c' : Q} {u : a ⟶ a'} {v : b ⟶ b'}

/-- Cells agree at an object when they agree at an object retracting onto it. -/
theorem eq_of_squareComm_retraction {o o' : Q} {p : a ⟶ o} {x : a ⟶ b} {x' : o ⟶ o'}
    {y : a ⟶ b} {y' : o ⟶ o'} {q : b ⟶ o'} {s : o ⟶ a} (e : s ≫ p ≅ 𝟙 o)
    {n : p ≫ x' ≅ x ≫ q} {m : p ≫ y' ≅ y ≫ q} {σ τ : x ⟶ y} {σ' τ' : x' ⟶ y'}
    (hσ : SquareComm n m σ σ') (hτ : SquareComm n m τ τ') (h : σ = τ) : σ' = τ' := by
  refine whiskerLeft_cancel_of_retract e ?_
  unfold SquareComm at hσ hτ
  exact (cancel_mono m.hom).1 (hσ.trans (h ▸ hτ.symm))

/-- A reading gives the read cell. -/
theorem conj_of_reads {f g f' g' : a ⟶ b} {θ : f ⟶ g} {ef : f ≅ f'} {eg : g ≅ g'} {τ : f' ⟶ g'}
    (h : Reads θ ef eg τ) : (ef.inv ≫ θ) ≫ eg.hom = τ := by
  rw [Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The read cell gives the reading. -/
theorem reads_of_conj_eq {f g f' g' : a ⟶ b} {θ : f ⟶ g} {ef : f ≅ f'} {eg : g ≅ g'}
    {τ : f' ⟶ g'} (h : (ef.inv ≫ θ) ≫ eg.hom = τ) : Reads θ ef eg τ := by
  unfold Reads
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]

/-- The component of a comparison of equal transformations. -/
theorem app_eqToHom {R : Type*} [Bicategory R] {F G : R ⥤ᵖ Q} {σ τ : F ⟶ G} (h : σ = τ) (n : R) :
    (eqToHom h).as.app n = eqToHom (congrArg (fun s => s.app n) h) := by
  subst h
  rfl

/-- The value of the middle triangle after a trivial factor. -/
theorem core_rightUnitValue {o : Q} {x : a ⟶ b} {y : c ⟶ o} {q q' : b ⟶ c} {T : a ⟶ o}
    (h : q = q') (R : x ≫ q' ≫ y ≅ T) {E : q ≫ y ⟶ q' ≫ y}
    (hE : E = eqToHom (congrArg (· ≫ y) h)) :
    (x ◁ 𝟙 (𝟙 b) ≫ (ρ_ x).hom) ▷ (q ≫ y) ≫ (x ◁ E ≫ R.hom) =
      (readComp (ρ_ x) (readComp (eqToIso h) (Iso.refl y)) ≪≫ R ≪≫ (Iso.refl T).symm).hom := by
  subst h hE
  simp

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {d : e ⟶ e}
  {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)] [∀ p q : B, Linear k (p ⟶ q)]
  {hlin : MB.IsLinear k}
  {χ : ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
    MB.tensor.comp (alphaPseudo H k hlin)}
  (hχ : JoinSquares H k hlin χ)

/-- The source of a right unit cell. -/
abbrev rightUnitSource (a : B) :=
  (OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom
      (𝟙 ((alphaPseudo (μ := μ) (η := η) H k hlin).obj a)) hχ.unitHom ≫
    χ.app (a, MB.tensorUnit.unit) ≫ (alphaPseudo H k hlin).map (MB.tensorUnit.rApp a)

namespace JoinSquares

/-- The naturality of the source of a right unit cell, read. -/
theorem readUnitRight_squareComm (a : B) {m m' : (endMonad MB.toTensorAssociator μ η).Alg}
    (x : m ⟶ m') :
    SquareComm ((rightUnitSource hχ a).hom.trans.naturality x)
      (pasteNat ((algModule MB μ η).actNat (idNat (𝟙 a)) (unitSectionNat (algModule MB μ η) x))
        (pasteNat (actInvNat (algModule MB μ η) (𝟙 a) (𝟙 MB.tensorUnit.unit) x)
          ((algModule MB μ η).actNat (MB.tensorUnit.rNat (𝟙 a)) (idNat x))))
      (hχ.readUnitRight a m).hom (hχ.readUnitRight a m').hom := by
  let A := algModule MB μ η
  let X := (alphaPseudo (μ := μ) (η := η) H k hlin).obj a
  have h₁ : (Pseudofunctor.StrongTrans.postWhisker A.unit.inv X.1.toPseudofunctor).naturality x =
      A.actNat (idNat (𝟙 a)) (unitSectionNat A x) := by
    rw [idNat_id_eq_refl, actNat_refl_eq_mapSquare]
    rfl
  refine (congrArg (fun n => SquareComm _ n _ _)
    (congrArg₂ pasteNat h₁ (assocInvIdNat_paste_rApp A a x))).mp ?_
  have ht : ((OppEnd.tensorAssociator k A).tensorHom (𝟙 X) hχ.unitHom).hom.trans =
      Pseudofunctor.StrongTrans.postWhisker A.unit.inv X.1.toPseudofunctor ≫
        ((preTransformation ((alphaPseudo (μ := μ) (η := η) H k hlin).obj MB.tensorUnit.unit).1
          (𝟙 X.1)).trans) := rfl
  have hn : ((rightUnitSource hχ a).hom.trans.naturality x) =
      pasteNat (((OppEnd.tensorAssociator k A).tensorHom (𝟙 X) hχ.unitHom).hom.trans.naturality x)
        (pasteNat ((χ.app (a, MB.tensorUnit.unit)).hom.trans.naturality x)
          (((alphaPseudo (μ := μ) (η := η) H k hlin).map
            (MB.tensorUnit.rApp a)).hom.trans.naturality x)) :=
    (naturality_comp_eq_pasteNat _ _ x).trans
      (congrArg (pasteNat _) (naturality_comp_eq_pasteNat _ _ x))
  refine (congrArg (fun n => SquareComm n _ _ _) hn).mpr ?_
  refine squareComm_readPaste (e := OppEnd.readLeft k A X hχ.unitHom m)
    (e' := OppEnd.readLeft k A X hχ.unitHom m') ?_
    (squareComm_readPaste (squareComm_eqToIso (hχ.trans_eq a MB.tensorUnit.unit) x)
      (i := Iso.refl _) (i' := Iso.refl _) (SquareComm.refl _))
  refine (congrArg (fun n => SquareComm n _ _ _) ((naturality_comp_eq_pasteNat _ _ x).trans
    (congrArg (pasteNat _) ?_))).mpr (SquareComm.rightUnitor_hom _)
  exact naturality_id_eq_idNat' _ _

/-- The right unit cell reads as the middle cancellation at an object retracting onto one where
it does. -/
theorem reads_rightUnit_of_retraction {a : B}
    (δ : rightUnitSource hχ a ≅
      (OppEnd.tensorUnit k (algModule MB μ η)).rApp ((alphaPseudo H k hlin).obj a))
    {m m' : (endMonad MB.toTensorAssociator μ η).Alg} (t : m ⟶ m') (s : m' ⟶ m)
    (ε : s ≫ t ≅ 𝟙 m')
    (h : Reads (cellApp k (algModule MB μ η) δ.hom m) (hχ.readUnitRight a m)
      (readRightUnitor _ m) (unitRightCell (algModule MB μ η) a m).hom) :
    Reads (cellApp k (algModule MB μ η) δ.hom m') (hχ.readUnitRight a m')
      (readRightUnitor _ m') (unitRightCell (algModule MB μ η) a m').hom := by
  let A := algModule MB μ η
  let T := ((OppEnd.tensorUnit k A).rApp ((alphaPseudo (μ := μ) (η := η) H k hlin).obj a))
  have hT : SquareComm (T.hom.trans.naturality t) (idNat (A.actHom (𝟙 a) t))
      (readRightUnitor _ m).hom (readRightUnitor _ m').hom := SquareComm.refl _
  have hσ : SquareComm _ _ (cellApp k A δ.hom m) (cellApp k A δ.hom m') :=
    δ.hom.hom.1.as.naturality t
  have hσ' : SquareComm _ (idNat (A.actHom (𝟙 a) t))
      (((hχ.readUnitRight a m).inv ≫ cellApp k A δ.hom m) ≫ (readRightUnitor _ m).hom)
      (((hχ.readUnitRight a m').inv ≫ cellApp k A δ.hom m') ≫ (readRightUnitor _ m').hom) :=
    ((SquareComm.inv _ _ (hχ.readUnitRight_squareComm a t)).comp hσ).comp hT
  have hm : ((hχ.readUnitRight a m).inv ≫ cellApp k A δ.hom m) ≫ (readRightUnitor _ m).hom =
      (unitRightCell A a m).hom := conj_of_reads h
  have e := eq_of_squareComm_retraction
    ((((alphaPseudo (μ := μ) (η := η) H k hlin).obj a).1.toPseudofunctor.mapCounitIso ε))
    hσ' (unitRightCell_naturality A (𝟙 a) t) hm
  exact reads_of_conj_eq e

variable {J : (endMonad MB.toTensorAssociator μ η).Alg}
  (hJ : ∀ (X Y : LinearModuleEnd k (algModule MB μ η)) (t t' : X ⟶ Y),
    Function.Bijective ((endEval X Y J).map : (t ⟶ t') → _))

/-- The right unit cell of the unit reads as the middle cancellation everywhere. -/
theorem reads_rightUnitCellAt_unit (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    Reads (cellApp k (algModule MB μ η) (hχ.rightUnitCellAt hJ MB.tensorUnit.unit).hom m)
      (hχ.readUnitRight MB.tensorUnit.unit m) (readRightUnitor _ m)
      (unitRightCell (algModule MB μ η) MB.tensorUnit.unit m).hom := by
  let A := algModule MB μ η
  let I := MB.tensorUnit.unit
  let G := algActFunctor (μ := μ) (η := η) H I
  let hI := hχ.trans_eq I I
  let D : rightUnitSource hχ I ≅
      (OppEnd.tensorUnit k A).rApp ((alphaPseudo (μ := μ) (η := η) H k hlin).obj I) :=
    InducedBicategory.isoMk (whiskerRightIso (whiskerLeftIso _ (preWhiskerIdIso G G) ≪≫ ρ_ _) _ ≪≫
      unitComparisonCancel H (unitPairHom (χ := χ)) hI)
  have hD : ∀ n, Reads (cellApp k A D.hom n) (hχ.readUnitRight I n) (readRightUnitor _ n)
      (unitRightCell A I n).hom := fun n => by
    refine reads_of_conj _ (unitRightCell A I n) _ ?_
    change (_ ◁ 𝟙 _ ≫ (ρ_ _).hom) ▷ _ ≫
      (unitComparisonCancel H (unitPairHom (χ := χ)) hI).hom.1.as.app n = _
    refine (congrArg (_ ≫ ·) (congrArg (fun z => z.as.app n)
      (unitComparisonCancel_val H (unitPairHom (χ := χ)) hI))).trans ?_
    exact core_rightUnitValue (congrArg (fun s => s.app n) hI) (unitRightCell A I n)
      (app_eqToHom (unitJoinHom_trans H (unitPairHom (χ := χ)) hI) n)
  have e : (hχ.rightUnitCellAt hJ I).hom = D.hom :=
    detect_ext hJ ((hχ.reads_rightUnitCellAt hJ I).eq (hD J) rfl)
  rw [e]
  exact hD m

end JoinSquares

end FarTopology.Fusion

end
