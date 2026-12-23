/-
The monoidality cells of a passing obey the laws of a half-braiding.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellMonoidal
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Cocycle
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.MonoidalityNatural

/-!
# The laws of a passing

* `FarTopology.Fusion.passing_monoidalityNatural`: the monoidality cells are natural.
* `FarTopology.Fusion.passing_cocycle`: they obey the cocycle law.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k} {x : B}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The monoidality cells of a passing are natural.** -/
theorem passing_monoidalityNatural (hh : IsPassing H k hlin x h)
    {n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h}
    (hn : HasPassingSquares hh n)
    {R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h X Y}
    (hR : HasPassingMonoidality hh R) {X Y X' Y' : LinearModuleEnd k (algModule MB μ η)}
    (g : X ⟶ X') (g' : Y ⟶ Y') :
    let C := (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    let a₀ := (alphaPseudo (μ := μ) (η := η) H k hlin).obj x
    C.tensorHom (C.tensorHom (𝟙 a₀) g) g' ◁ (R X' Y').hom ≫
        (pasteNat (C.tensorNat (n g) (idNat g'))
          (pasteNat (C.assocNat g (𝟙 a₀) g') (C.tensorNat (idNat g) (n g')))).hom =
      (pasteNat (C.assocNat (𝟙 a₀) g g')
          (pasteNat (n (C.tensorHom g g')) (C.assocNat g g' (𝟙 a₀)))).hom ≫
        (R X Y).hom ▷ C.tensorHom g (C.tensorHom g' (𝟙 a₀)) := by
  intro C a₀
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m => ?_))
  let A := algModule MB μ η
  let τ := postTransformation g'.hom X.1
  let υ := preTransformation Y'.1 g.hom
  exact OppEnd.monoidalityNatural_at k A n g g' m (hh.appIso X _) (hh.appIso X _) (hh.appIso X' _)
    (hh.appIso Y m) (hh.appIso Y' m) (hh.appIso _ m) (hh.appIso _ m)
    (N := X.1.χNat (𝟙 x) (g'.hom.trans.app m))
    (reads_naturality_eq (hh.trans_eq X) (g'.hom.trans.app m))
    (c := g.hom.comparison x (Y'.1.obj m)) (hn g (Y'.1.obj m))
    (c' := g'.hom.comparison x m) (hn g' m)
    (C₀ := (C.tensorHom g g').hom.comparison x m) (hn (C.tensorHom g g') m)
    (hR X Y m) (hR X' Y' m) (τ.comparison x m) (by rfl) (υ.comparison x m) (by rfl)
    ((Transformation.compComparison_hom τ υ x m).trans
      (congrArg (fun z => _ ≫ z ▷ _)
        (actLeft_mapComp_inv A x _ _).symm))

set_option maxHeartbeats 400000 in
-- The law over module endofunctors of augmented objects is matched cell by cell.
omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The monoidality cells of a passing obey the cocycle law.** -/
theorem passing_cocycle (hh : IsPassing H k hlin x h)
    {n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h}
    (hn : HasPassingSquares hh n)
    {R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h X Y}
    (hR : HasPassingMonoidality hh R) (X Y Z : LinearModuleEnd k (algModule MB μ η)) :
    cocycleA (OppEnd.monoidal k (algModule MB μ η)).pentagonator (fun g => n g) R X Y Z =
      cocycleB (OppEnd.monoidal k (algModule MB μ η)).pentagonator R X Y Z := by
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m => ?_))
  let A := algModule MB μ η
  let S := (OppEnd.monoidal k A).toTensorAssociator
  let αx := (alphaPseudo (μ := μ) (η := η) H k hlin).obj x
  have hj : αx.1.mapId (X.1.obj (Y.1.obj (Z.1.obj m))) =
      A.actIdIso x (X.1.obj (Y.1.obj (Z.1.obj m))) :=
    Iso.ext (actBy_mapId A x _)
  have hs := core_assocSquare (X.1.mapComp (Y.1.χApp x (Z.1.obj m)) (Y.1.map (Z.1.χApp x m)))
    (αx.1.mapId (X.1.obj (Y.1.obj (Z.1.obj m)))) (hn (S.assocApp X Y Z) m) (by rw [hj]; rfl)
  exact OppEnd.cocycle_at k A n X Y Z m (hh.appIso X _) (hh.appIso Y _) (hh.appIso Z m)
    (hh.appIso _ _) (hh.appIso _ m) (hh.appIso _ m) (hh.appIso _ m)
    (core_reads_congr hs rfl (congrArg (readComp _) (Iso.trans_refl _).symm))
    (hR X _ m) (hR _ Z m) (hR X Y _) (hR Y Z m)

end FarTopology.Fusion

end
