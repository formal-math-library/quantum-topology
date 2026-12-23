/-
The unit axiom of alpha induction.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.RightValue
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.TriangleIff
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LambdaUnique

/-!
# Alpha induction satisfies (HTA2)

The values of the two unit cells are the cancellations at every object. At the unit the right one
is known everywhere and the left one at a detecting object, so the open triangle holds there, and
it determines the left cells everywhere. The triangles at the unit in the second variable then
determine the right cells, and so the open triangle holds at every pair.

* `FarTopology.Fusion.JoinSquares.leftCancelAt_eq`,
  `FarTopology.Fusion.JoinSquares.rightCancelAt_eq`: the values.
* `FarTopology.Fusion.JoinSquares.hta2_unitData`: the axiom.
-/

universe w₀ w v u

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

namespace JoinSquares

/-- A right unit cell that reads as the middle cancellation has it as value. -/
theorem rightCancelAt_of_reads
    (h : Reads (cellApp k (algModule MB μ η) (hχ.rightUnitCellAt hJ a).hom m)
      (hχ.readUnitRight a m) (readRightUnitor _ m) (unitRightCell (algModule MB μ η) a m).hom) :
    hχ.rightCancelAt hJ a m = unitRightCell (algModule MB μ η) a m :=
  Iso.ext ((Category.assoc _ _ _).symm.trans (conj_of_reads h))

/-- A right unit cell with the middle cancellation as value reads as it. -/
theorem reads_of_rightCancelAt
    (h : hχ.rightCancelAt hJ a m = unitRightCell (algModule MB μ η) a m) :
    Reads (cellApp k (algModule MB μ η) (hχ.rightUnitCellAt hJ a).hom m)
      (hχ.readUnitRight a m) (readRightUnitor _ m) (unitRightCell (algModule MB μ η) a m).hom :=
  reads_of_conj_eq ((Category.assoc _ _ _).trans (congrArg Iso.hom h))

/-- At a detecting object the left unit cells have the left cancellation as value. -/
theorem leftCancelAt_detect :
    hχ.leftCancelAt hJ a c J = actUnitLeftCell (algModule MB μ η) a c J := by
  have h : (hχ.readUnitLeft c J).symm ≪≫
      (cellIso k (algModule MB μ η) (hχ.leftUnitCellAt hJ c) J).symm ≪≫
        readLeftUnitor ((alphaPseudo H k hlin).obj c) J = unitLeftCell (algModule MB μ η) c J :=
    Iso.ext ((Category.assoc _ _ _).symm.trans (conj_of_reads
      (Reads.inv (η := cellIso k (algModule MB μ η) (hχ.leftUnitCellAt hJ c) J)
        (η' := (unitLeftCell (algModule MB μ η) c J).symm) (hχ.reads_leftUnitCellAt hJ c))))
  exact congrArg (fun i => (((algModule MB μ η).actBy a).mapComp₃ _ _ _).symm ≪≫
    ((algModule MB μ η).actBy a).map₂Iso i ≪≫ ((algModule MB μ η).actBy a).mapId _) h

include hω in
/-- **The left unit cells have the left cancellations as values.** -/
theorem leftCancelAt_eq : hχ.leftCancelAt hJ a c m = actUnitLeftCell (algModule MB μ η) a c m := by
  let A := algModule MB μ η
  let I := MB.tensorUnit.unit
  have hR : ∀ z, hχ.rightCancelAt hJ I z = unitRightCell A I z := fun z =>
    hχ.rightCancelAt_of_reads hJ I z (hχ.reads_rightUnitCellAt_unit hJ z)
  have hT : hχ.Triangle hω hJ I c := hχ.triangle_of_unitTriangleRel hω hJ I c <| by
    rw [hR, hχ.leftCancelAt_detect hJ]
    exact unitTriangleRel_canonical A I c J
  have hm := hχ.unitTriangleRel_of_triangle hω hJ I c m hT
  rw [hR] at hm
  have e := hm.left_unique (unitTriangleRel_canonical A I c m)
  have e' : (A.actBy I).map₂Iso ((hχ.readUnitLeft c m).symm ≪≫
      (cellIso k A (hχ.leftUnitCellAt hJ c) m).symm ≪≫
        readLeftUnitor ((alphaPseudo H k hlin).obj c) m) =
      (A.actBy I).map₂Iso (unitLeftCell A c m) := by
    refine Iso.ext ?_
    exact (Iso.cancel_iso_hom_right _ _ _).1 ((Iso.cancel_iso_hom_left _ _ _).1
      (congrArg Iso.hom e))
  have := A.isEquivalence_mapFunctor_unit (A.actObj c m) (A.actObj c m)
  have h := ((A.actBy I).mapFunctor (A.actObj c m) (A.actObj c m)).map_injective
    (congrArg Iso.hom e')
  exact congrArg (fun i => ((A.actBy a).mapComp₃ _ _ _).symm ≪≫
    (A.actBy a).map₂Iso i ≪≫ (A.actBy a).mapId _) (Iso.ext h)

include hω in
/-- **The right unit cells have the middle cancellations as values.** -/
theorem rightCancelAt_eq : hχ.rightCancelAt hJ a m = unitRightCell (algModule MB μ η) a m := by
  let A := algModule MB μ η
  let I := MB.tensorUnit.unit
  have hJI : hχ.rightCancelAt hJ a (A.actObj I J) = unitRightCell A a (A.actObj I J) :=
    hχ.rightCancelAt_of_reads hJ a _ (hχ.reads_rightUnit_of_retraction (hχ.rightUnitCellAt hJ a)
      (unitSection A J) (A.unitApp J) (Reduction.modAppIso A.unit.unit J).symm
      (hχ.reads_rightUnitCellAt hJ a))
  have hT : hχ.Triangle hω hJ a I := hχ.triangle_of_unitTriangleRel hω hJ a I <| by
    rw [hJI, hχ.leftCancelAt_detect hJ]
    exact unitTriangleRel_canonical A a I J
  have hm := hχ.unitTriangleRel_of_triangle hω hJ a I m hT
  rw [hχ.leftCancelAt_eq hω hJ] at hm
  have e := hm.right_unique (unitTriangleRel_canonical A a I m)
  exact hχ.rightCancelAt_of_reads hJ a m (hχ.reads_rightUnit_of_retraction
    (hχ.rightUnitCellAt hJ a) (A.unitApp m) (unitSection A m) (unitCounit A m)
    (hχ.reads_of_rightCancelAt hJ a _ e))

/-- **Alpha induction satisfies (HTA2).** -/
theorem hta2_unitData :
    (hχ.unitData hω hJ).HTA2 MB (OppEnd.monoidal k (algModule MB μ η)) :=
  hta2_of_triangle (MB := MB) (MB' := OppEnd.monoidal k (algModule MB μ η))
    (hχ.unitData hω hJ) fun a c => hχ.triangle_of_unitTriangleRel hω hJ a c <| by
      rw [hχ.rightCancelAt_eq hω hJ, hχ.leftCancelAt_eq hω hJ]
      exact unitTriangleRel_canonical _ a c J

end JoinSquares

end FarTopology.Fusion

end
