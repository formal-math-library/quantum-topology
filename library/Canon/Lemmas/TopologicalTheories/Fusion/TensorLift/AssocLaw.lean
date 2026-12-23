/-
The associativity cells of alpha induction against the cells over the tensor comparison.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaNatural
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.AssociatorCell
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.AssocSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.IdentityCell
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.SquareLaw

/-!
# Associativity of the tensor comparison of alpha induction

Cells over the tensor comparisons that read as lift cells are compatible with associativity cells
that read as joining three: at an endofunctor and an object this is that joining three lies over
itself.

* `FarTopology.Fusion.tensorLift_assoc`: the law.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

open OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {o : e ⟶ e}
  {μ : o ≫ o ⟶ o} {η : 𝟙 e ⟶ o} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k}
  {χ : ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
    MB.tensor.comp (alphaPseudo H k hlin)}
  {h : ∀ x, BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
set_option maxHeartbeats 800000 in
/-- **The associativity cells of alpha induction are compatible with the cells**, when the cells
over the comparisons read as lift cells and the associativity cells as joining three. -/
theorem tensorLift_assoc (hh : ∀ x, IsPassing H k hlin x (h x))
    (hχ : JoinSquares H k hlin χ)
    {T : ∀ x y, CellOver (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
      (tensorFamily (h x) (h y)) (h (MB.tensorObj x y)) (χ.app (x, y))}
    (hT : ∀ x y X m, (cellSquare k (algModule MB μ η) (T x y) X m ≪≫ whiskerRightIso
      (readTensorFamily k (algModule MB μ η) (h x) (h y) X m) _).hom ≍ (liftCell X.1 x y m).hom)
    {ω : ∀ x y z, TensorComparison.AssocCell (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χ x y z}
    (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
      (hχ.readSource x y z m) (hχ.readTarget x y z m)
      (joinCell (algModule MB μ η) x y z m).hom) (a b d : B) :
    CellCompatible
      (compCell (tensorCell (T a b) (idCell (h d)))
        (compCell (T (MB.tensorObj a b) d) (alphaCell (hh _) (hh _) (MB.assocApp a b d))))
      (compCell (associatorCell (OppEnd.monoidal k (algModule MB μ η)).pentagonator
          (h a) (h b) (h d))
        (compCell (tensorCell (idCell (h a)) (T b d)) (T a (MB.tensorObj b d))))
      (ω a b d).hom := by
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  refine cellCompatible_of_overCell k A fun X m => ?_
  refine core_overCell_assoc (F := X.1.toPseudofunctor)
    (readTensorFamily k A (tensorFamily (h a) (h b)) (h d) X m) _
    (readTensorFamily k A (h (MB.tensorObj a b)) (h d) X m)
    (readTensorFamily k A (h a) (tensorFamily (h b) (h d)) X m) _
    (readTensorFamily k A (h a) (h (MB.tensorObj b d)) X m)
    (tensorSquare k A (T a b) (idCell (h d)) X m) (cellSquare k A (T (MB.tensorObj a b) d) X m)
    (cellSquare k A (alphaCell (hh _) (hh _) (MB.assocApp a b d)) X m)
    (tensorSquare k A (idCell (h a)) (T b d) X m) (cellSquare k A (T a (MB.tensorObj b d)) X m)
    ((cellSquare_compCell k A _ _ X m).trans (congrArg₂ X.1.toPseudofunctor.compOver
      (cellSquare_tensorCell k A (T a b) (idCell (h d)) X m) (cellSquare_compCell k A _ _ X m)))
    ((cellSquare_compCell k A _ _ X m).trans (congrArg₂ X.1.toPseudofunctor.compOver
      (cellSquare_associatorCell k A (h a) (h b) (h d) X m)
      ((cellSquare_compCell k A _ _ X m).trans (congrArg (X.1.toPseudofunctor.compOver · _)
        (cellSquare_tensorCell k A (idCell (h a)) (T b d) X m))))) ?_
  let F := X.1.toPseudofunctor
  let am := A.actObj d m
  have hcell : ∀ n, cellApp k A (ω a b d).hom n =
      (OppEnd.readRight k A (χ.app (a, b)) (α.obj d) n).hom ▷ _ ≫
        ((readComp (hχ.appIso a b (A.actObj d n)) (readComp (hχ.appIso (MB.tensorObj a b) d n)
            (Iso.refl (A.actHom (MB.assocApp a b d) (𝟙 n))))).hom ≫
          (joinCell A a b d n).hom ≫
          (readComp ((α.obj a).1.map₂Iso (hχ.appIso b d n))
            (hχ.appIso a (MB.tensorObj b d) n)).inv) ≫
        (OppEnd.readLeft k A (α.obj a) (χ.app (b, d)) n).inv ▷ _ ≫ (λ_ _).inv := fun n => by
    have hr : cellApp k A (ω a b d).hom n = (hχ.readSource a b d n).hom ≫
        (joinCell A a b d n).hom ≫ (hχ.readTarget a b d n).inv :=
      ((Iso.eq_comp_inv _).2 (hω a b d n)).trans (Category.assoc _ _ _)
    exact hr.trans (core_splitReading _ _ _ _ _ _ _)
  -- the associativity cell: two readings around joining three
  refine core_overCell_cells (hcell (X.1.obj m)) (hcell m) ?_
  have hA := core_squareIdInner (F := F) (G := ((OppEnd.monoidal k A).tensorObj (α.obj a)
      (α.obj b)).1.toPseudofunctor) (G' := (α.obj (MB.tensorObj a b)).1.toPseudofunctor)
    ((χ.app (a, b)).hom.trans.naturality ((h d X).hom.trans.app m))
    (cellSquare_idCell k A (h d) X m)
    ((tensorFamily (h a) (h b) X).hom.trans.naturality (𝟙 am))
    ((tensorFamily (h a) (h b) X).hom.trans.naturality_id am)
    (cellSquare k A (T a b) X am)
  have hC := core_squareIdOuter (F := F) (G := (α.obj a).1.toPseudofunctor)
    ((h a X).hom.trans.naturality ((χ.app (b, d)).hom.trans.app m))
    (cellSquare k A (T b d) X m)
    (cellSquare_idCell k A (h a) X (A.actObj (MB.tensorObj b d) m))
  refine (Pseudofunctor.OverCell.whiskerRight (core_overCell_post _ hA) _).comp ?_
  refine Pseudofunctor.OverCell.comp ?_
    ((Pseudofunctor.OverCell.whiskerRight (Pseudofunctor.OverCell.inv
      (t := OppEnd.readLeft k A (α.obj a) (χ.app (b, d)) (X.1.obj m))
      (s := OppEnd.readLeft k A (α.obj a) (χ.app (b, d)) m)
      (core_overCell_post _ hC)) _).comp (Pseudofunctor.OverCell.leftUnitor_inv _))
  -- what remains is joining three over itself, at ends equal to those of passing
  have ed := congrArg (fun t => t.app m) ((hh d).trans_eq X)
  have eb := congrArg (fun t => t.app am) ((hh b).trans_eq X)
  have ea := congrArg (fun t => t.app (A.actObj b am)) ((hh a).trans_eq X)
  have eab := congrArg (fun t => t.app am) ((hh (MB.tensorObj a b)).trans_eq X)
  have ebd := congrArg (fun t => t.app m) ((hh (MB.tensorObj b d)).trans_eq X)
  have ea' := congrArg (fun t => t.app (A.actObj (MB.tensorObj b d) m)) ((hh a).trans_eq X)
  have e₁ := congrArg (fun t => t.app m) ((hh (MB.tensorObj (MB.tensorObj a b) d)).trans_eq X)
  have e₂ := congrArg (fun t => t.app m) ((hh (MB.tensorObj a (MB.tensorObj b d))).trans_eq X)
  have cE := congrArg₂ (fun l r => l ≫ r)
    (congrArg₂ (fun r q => A.actHom (𝟙 a) (A.actHom (𝟙 b) r ≫ q)) ed eb) ea
  have c₁ := congrArg₂ (fun r q => A.actHom (𝟙 (MB.tensorObj a b)) r ≫ q) ed eab
  have c₂ := congrArg₂ (fun r q => A.actHom (𝟙 a) r ≫ q) ebd ea'
  have eπ := hχ.trans_eq
  have uab := fun n => congrArg (fun t => t.app n) (eπ a b)
  have uabd := fun n => congrArg (fun t => t.app n) (eπ (MB.tensorObj a b) d)
  have ubd := fun n => congrArg (fun t => A.actHom (𝟙 a) (t.app n)) (eπ b d)
  have ua := fun n => congrArg (fun t => t.app n) (eπ a (MB.tensorObj b d))
  exact core_overCell_congr cE e₂
    (congrArg₂ (fun r q => r ≫ q ≫ _) (uab _) (uabd _)) (congrArg₂ (· ≫ ·) (ubd _) (ua _))
    (congrArg₂ (fun r q => r ≫ q ≫ _) (uab _) (uabd _)) (congrArg₂ (· ≫ ·) (ubd _) (ua _))
    (core_compOver_heq cE c₁ e₂ (uab _) (congrArg (· ≫ _) (uabd _)) (uab _)
      (congrArg (· ≫ _) (uabd _))
      ((core_liftAt_heq X.1 a b _ (eπ a b) eab eb ea
          (readTensorFamily k A (h a) (h b) X am) (cellSquare k A (T a b) X am)
          (hT a b X am)).trans
        (congr_arg_heq (fun r => (liftAt X.1 a b r).hom) ed))
      (core_compOver_heq c₁ e₁ e₂ (uabd _) rfl (uabd _) rfl (hT (MB.tensorObj a b) d X m)
        (cellSquare_alphaCell (hh _) (hh _) (MB.assocApp a b d) X m)))
    (core_compOver_heq cE c₂ e₂ (ubd _) (ua _) (ubd _) (ua _)
      (core_actLift_heq X.1 a b d m ((hh a).trans_eq X)
        (congrArg (fun t => t.app (X.1.obj m)) (eπ b d)) (congrArg (fun t => t.app m) (eπ b d))
        ebd ed eb (readTensorFamily k A (h b) (h d) X m) (cellSquare k A (T b d) X m)
        (hT b d X m))
      (hT a (MB.tensorObj b d) X m))
    (core_eqReadings (G := (α.obj a).1.toPseudofunctor) _ _ _ _ _)
    (core_eqReadings (G := (α.obj a).1.toPseudofunctor) _ _ _ _ _)
    (overCell_joinCell X.1 a b d m)

end FarTopology.Fusion

end
