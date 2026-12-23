/-
The half-braiding of alpha induction, as a pseudonatural transformation.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellNatural
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.BraidLaws
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.PassNatural
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.CellSquare
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual

/-!
# The braid of alpha induction

For an object `x` the transformations passing `x` through the endofunctors of augmented objects
form a pseudonatural equivalence between the two tensors with alpha induction at `x`.

* `FarTopology.Fusion.algBraidApp`: its components.
* `FarTopology.Fusion.algBraidSquare`: its naturality cells.
* `FarTopology.Fusion.algBraid`: the pseudonatural transformation.
* `FarTopology.Fusion.algBraid_isPseudonaturalEquivalence`: it is an equivalence.
-/

universe w₀ w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (hsh : H.ShuffleThreeOne MB.pentagonator)
  (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  (hlin : MB.IsLinear k) (x : B)

/-- Passing `x` through a linear endofunctor, as a 1-morphism. -/
def algBraidApp : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) := fun X =>
  InducedBicategory.mkHom (passTransformation H hsh X.1 x)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its components are passings. -/
theorem isPassing_algBraidApp :
    IsPassing H k hlin x (algBraidApp (μ := μ) (η := η) H hsh k hlin x) where
  trans_eq _ := rfl
  comparison_eq _ _ _ := HEq.rfl

/-- Passing `x` commutes with a 1-morphism of endofunctors. -/
def algBraidSquare : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    (algBraidApp (μ := μ) (η := η) H hsh k hlin x) := fun {X X'} θ =>
  InducedBicategory.isoMk
    (whiskerRightIso (whiskerLeftIso _ (preWhiskerIdIso X'.1 (algActFunctor H x)) ≪≫ ρ_ _)
        (passTransformation H hsh X'.1 x) ≪≫
      passTransformationIso H hsh θ.hom x ≪≫
      whiskerLeftIso (passTransformation H hsh X.1 x)
        (whiskerRightIso (postWhiskerIdIso (algActFunctor H x) X.1) _ ≪≫ λ_ _).symm)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The square reads as the inverse comparison. -/
theorem reads_algBraidSquare {X X' : LinearModuleEnd k (algModule MB μ η)} (θ : X ⟶ X')
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let αx := (alphaPseudo (μ := μ) (η := η) H k hlin).obj x
    Reads (cellApp k A (algBraidSquare (μ := μ) (η := η) H hsh k hlin x θ).hom m)
      (readComp (OppEnd.readLeft k A αx θ m) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readRight k A θ αx m))
      (θ.hom.comparison x m).inv := by
  intro A αx
  let i := OppEnd.readLeft k A αx θ m
  let j := OppEnd.readRight k A θ αx m
  have h := core_reads_conj i j
    (h := (algBraidApp (μ := μ) (η := η) H hsh k hlin x X).hom.trans.app m)
    (h' := (algBraidApp (μ := μ) (η := η) H hsh k hlin x X').hom.trans.app m)
    (θ.hom.comparison x m).inv
    j.inv_hom_id
  refine h.of_eq ?_ rfl
  change ((_ ◁ 𝟙 (𝟙 _) ≫ (ρ_ _).hom) ▷ _ ≫ _ ≫ _) = _
  rw [Bicategory.whiskerLeft_id, Category.id_comp]
  rfl

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The squares pass transformations by their comparisons. -/
theorem hasPassingSquares_algBraidSquare :
    HasPassingSquares (isPassing_algBraidApp (μ := μ) (η := η) H hsh k hlin x)
      (algBraidSquare (μ := μ) (η := η) H hsh k hlin x) :=
  fun θ m => reads_algBraidSquare (η := η) H hsh k hlin x θ m

/-- **The braid of alpha induction.** -/
def algBraid :
    tensorLeftBy (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
        ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) ⟶
      tensorRightBy (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
        ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) where
  app := algBraidApp (μ := μ) (η := η) H hsh k hlin x
  naturality θ := algBraidSquare (μ := μ) (η := η) H hsh k hlin x θ
  naturality_naturality {X X' g g'} δ := by
    refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
    let A := algModule MB μ η
    exact core_braid_natural (reads_algBraidSquare (η := η) H hsh k hlin x g m)
      (reads_algBraidSquare (η := η) H hsh k hlin x g' m) (OppEnd.reads_leftMap₂ k A δ _ m)
      (OppEnd.reads_rightMap₂ k A δ _ m) (core_inv_law (δ.hom.2 x m))
  naturality_id X := by
    refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
    let A := algModule MB μ η
    exact core_braid_id (reads_algBraidSquare (η := η) H hsh k hlin x (𝟙 X) m)
      (i := ((A.actBy x).mapId (X.1.obj m)).hom) (j := 𝟙 _)
      (algTensorIdCell k A (algActEnd H k hlin x) X m)
      ((algTensorIdCell' k A (algActEnd H k hlin x) X m).trans (Category.comp_id _).symm)
      (by
        rw [show (A.actBy x).mapId (X.1.obj m) = A.actIdIso x (X.1.obj m) from
          Iso.ext (actBy_mapId A x (X.1.obj m))]
        exact core_braid_idComparison (A.actIdIso x (X.1.obj m)))
  naturality_comp {X X' X''} g g' := by
    refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
    let A := algModule MB μ η
    exact core_braid_comp (reads_algBraidSquare (η := η) H hsh k hlin x g m)
      (reads_algBraidSquare (η := η) H hsh k hlin x g' m)
      (reads_algBraidSquare (η := η) H hsh k hlin x (g ≫ g') m)
      (OppEnd.reads_leftComp k A _ g g' m) (OppEnd.reads_rightComp k A g g' _ m)
      (by
        have hκ : ((g ≫ g').hom.comparison x m).hom =
            (pasteNat (g.hom.comparison x m) (g'.hom.comparison x m)).hom ≫
              (((A.actBy x).mapComp (g.hom.trans.app m) (g'.hom.trans.app m)).symm).hom ▷
                X''.1.χApp x m := by
          rw [A.actBy_mapComp]
          exact comp_comparison_hom g.hom g'.hom x m
        exact core_braid_compComparison
          ((A.actBy x).mapComp (g.hom.trans.app m) (g'.hom.trans.app m)).symm
          (g.hom.comparison x m) (g'.hom.comparison x m) hκ)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its components are equivalences. -/
theorem algBraid_isPseudonaturalEquivalence :
    (algBraid (μ := μ) (η := η) H hsh k hlin x).IsPseudonaturalEquivalence := fun X => by
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := LinearModuleEnd.isEquivalence_of_app
    (algBraidApp (μ := μ) (η := η) H hsh k hlin x X)
    fun m => by
      obtain ⟨E, hE⟩ := X.1.χ_isEquivalence (x, m)
      have hE' : E.hom = X.1.χApp x m := hE
      exact ⟨E.inv, ⟨E.unit ≪≫ eqToIso (congrArg (· ≫ E.inv) hE')⟩,
        ⟨eqToIso (congrArg (E.inv ≫ ·) hE'.symm) ≪≫ E.counit⟩⟩
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c, rfl⟩

end FarTopology.Fusion

end
