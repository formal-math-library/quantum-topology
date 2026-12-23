/-
The square of a passing at a join of alpha induction, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.BraidingSquare
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Pairing

/-!
# Passing a join

* `FarTopology.Fusion.reads_squares_pairing`: the square of a passing of `x` at a join of `y`
  and `z` reads as the inverse comparison of two successive passings.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k} {x y z : B}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}
  {χ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y)
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj z) ⟶
      (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj y z)}

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The square of a passing at a join** reads as the inverse comparison of two successive
passings. -/
theorem reads_squares_pairing (hh : IsPassing H k hlin x h)
    {n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h}
    (hn : HasPassingSquares hh n) (hχ : IsPairing H k hlin y z χ)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let α := alphaPseudo (μ := μ) (η := η) H k hlin
    Reads (cellApp k A (n χ).hom m)
      (readComp (OppEnd.readLeft k A (α.obj x) χ m ≪≫ (A.actBy x).map₂Iso (hχ.appIso m))
        (hh.appIso (α.obj (MB.tensorObj y z)) m))
      (readComp (hh.appIso ((OppEnd.monoidal k A).tensorObj (α.obj y) (α.obj z)) m)
        (OppEnd.readRight k A χ (α.obj x) m ≪≫ hχ.appIso (A.actObj x m)))
      (pairComparison A H x y z m).inv := by
  intro A α
  refine core_readsTrans (hn χ m) (Reads.inv (η := χ.hom.comparison x m)
    (η' := pairComparison A H x y z m) ?_)
  rw [show (A.actBy x).map₂Iso (hχ.appIso m) = eqToIso _ from
    PrelaxFunctor.map₂Iso_eqToIso _ _ _ _]
  exact core_reads_heq _ _ (hχ.comparison_eq x m)

end FarTopology.Fusion

end
