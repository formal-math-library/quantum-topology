/-
Alpha induction as a central homomorphism.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.AlphaHTA1
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.First
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.Second
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.PairingEquivalence
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.CellsNatural
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.HTA2
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CancelCell
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.UComm
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.UNatural
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.HalfBraiding
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.AssocLaw
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.MonoidalLaw
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.NaturalLaw
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.SquareLaw
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift

/-!
# Alpha induction is a central homomorphism

For pairings `ψ` of alpha induction and associativity cells that read as joining three actions,
alpha induction is a monoidal homomorphism into the endofunctors of augmented objects, and the
braidings that pass objects through endofunctors lift it to the Drinfeld centre.

* `FarTopology.Fusion.alphaHomomorphism`: the monoidal homomorphism.
* `FarTopology.Fusion.alphaCentral`: the central homomorphism; `alphaCentral_toPseudofunctor`:
  its pseudofunctor is alpha induction.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a}
  (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors)
  (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  (hlin : MB.IsLinear k)
  (ψ : ∀ x y : B, (OppEnd.monoidal k (algModule MB μ η)).tensorObj
      ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj x)
      ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj y) ⟶
        (alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj (MB.tensorObj x y))
  (hψ : ∀ x y, IsPairing Br.hexagonators k hlin x y (ψ x y))

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The comparison joins two actions by inverse associativities. -/
theorem joinSquares_pairingEquivalence :
    JoinSquares Br.hexagonators k hlin (pairingEquivalence Br.hexagonators k hlin ψ hψ).hom :=
  joinSquares_pairingComparison Br.hexagonators k hlin ψ hψ

/-- The half-braiding of alpha induction at `x`, for a braided monoidal bicategory. -/
abbrev alphaHalfBraiding (x : B) : TwoHalfBraiding (OppEnd.monoidal k (algModule MB μ η))
    ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj x) :=
  algHalfBraiding Br.hexagonators Br.shuffleThreeOne k hlin x

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its components pass `x` through the endofunctors. -/
theorem isPassing_alphaHalfBraiding (x : B) :
    IsPassing Br.hexagonators k hlin x (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).app :=
  isPassing_algHalfBraiding Br.hexagonators Br.shuffleThreeOne k hlin x

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its naturality cells read as inverse comparisons. -/
theorem hasPassingSquares_alphaHalfBraiding (x : B) :
    HasPassingSquares (isPassing_alphaHalfBraiding (μ := μ) (η := η) Br k hlin x)
      (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).squares :=
  hasPassingSquares_algHalfBraiding Br.hexagonators Br.shuffleThreeOne k hlin x

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its monoidality cells read as unitors. -/
theorem hasPassingMonoidality_alphaHalfBraiding (x : B) :
    HasPassingMonoidality (isPassing_alphaHalfBraiding (μ := μ) (η := η) Br k hlin x)
      (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).monoidality :=
  hasPassingMonoidality_algHalfBraiding Br.hexagonators Br.shuffleThreeOne k hlin x

/-- The cells over the joins of alpha induction. -/
def alphaTensorLift (x y : B) : CellOver (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    (tensorFamily (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).app
      (alphaHalfBraiding (μ := μ) (η := η) Br k hlin y).app)
    (alphaHalfBraiding (μ := μ) (η := η) Br k hlin (MB.tensorObj x y)).app
    ((pairingEquivalence Br.hexagonators k hlin ψ hψ).hom.app (x, y)) :=
  pairCell (isPassing_alphaHalfBraiding Br k hlin x) (isPassing_alphaHalfBraiding Br k hlin y)
    (isPassing_alphaHalfBraiding Br k hlin _) (hψ x y)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The cells over joins read as lift cells. -/
theorem cellSquare_alphaTensorLift (x y : B) (X : LinearModuleEnd k (algModule MB μ η))
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (OppEnd.cellSquare k (algModule MB μ η) (alphaTensorLift Br k hlin ψ hψ x y) X m ≪≫
      whiskerRightIso (OppEnd.readTensorFamily k (algModule MB μ η)
        (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).app
        (alphaHalfBraiding (μ := μ) (η := η) Br k hlin y).app X m) _).hom ≍
      (liftCell X.1 x y m).hom :=
  cellSquare_pairCell (isPassing_alphaHalfBraiding Br k hlin x)
    (isPassing_alphaHalfBraiding Br k hlin y) (isPassing_alphaHalfBraiding Br k hlin _) (hψ x y)
    X m

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The cells over joins are natural. -/
theorem alphaTensorLift_natural (x y : B) : CellNatural
    (tensorFamilySquares (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).squares
      (alphaHalfBraiding (μ := μ) (η := η) Br k hlin y).squares)
    (alphaHalfBraiding (μ := μ) (η := η) Br k hlin (MB.tensorObj x y)).squares
    (alphaTensorLift Br k hlin ψ hψ x y) :=
  pairCell_natural _ _ _ (hψ x y) (hasPassingSquares_alphaHalfBraiding Br k hlin x)
    (hasPassingSquares_alphaHalfBraiding Br k hlin y)
    (hasPassingSquares_alphaHalfBraiding Br k hlin _)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The cells over joins are monoidal. -/
theorem alphaTensorLift_monoidal (x y : B) : CellMonoidal
    (tensorMonoidality (OppEnd.monoidal k (algModule MB μ η)).pentagonator
      (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).monoidality
      (alphaHalfBraiding (μ := μ) (η := η) Br k hlin y).monoidality)
    (alphaHalfBraiding (μ := μ) (η := η) Br k hlin (MB.tensorObj x y)).monoidality
    (alphaTensorLift Br k hlin ψ hψ x y) :=
  pairCell_monoidal _ _ _ (hψ x y) (hasPassingMonoidality_alphaHalfBraiding Br k hlin x)
    (hasPassingMonoidality_alphaHalfBraiding Br k hlin y)
    (hasPassingMonoidality_alphaHalfBraiding Br k hlin _)

/-- The comparison of the half-braidings with the braiding. -/
def alphaBraidingCell (x y : B) :
    (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).app
        ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj y) ≫
      (pairingEquivalence Br.hexagonators k hlin ψ hψ).hom.app (y, x) ≅
    (pairingEquivalence Br.hexagonators k hlin ψ hψ).hom.app (x, y) ≫
      (alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).map (Br.braiding.bApp x y) :=
  braidCancelCell Br.hexagonators Br.breenPolytope Br.shuffleThreeOne x y
    (isPassing_alphaHalfBraiding Br k hlin x) (hψ y x) (hψ x y)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its components commute two actions and join them. -/
theorem cellApp_alphaBraidingCell (x y : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    cellApp k (algModule MB μ η) (alphaBraidingCell Br k hlin ψ hψ x y).hom m ≍
      (commuteJoin (algModule MB μ η) Br.braiding x y m).hom :=
  cellApp_braidCancelCell Br.hexagonators Br.breenPolytope Br.shuffleThreeOne x y
    (isPassing_alphaHalfBraiding Br k hlin x) (hψ y x) (hψ x y) m

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The comparison with the braiding is a 2-morphism of the centre. -/
theorem alphaBraidingCell_comm (x y : B) : CellCompatible
    (compCell (braidingCell (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).squares
      (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).monoidality
      (alphaHalfBraiding (μ := μ) (η := η) Br k hlin y).app)
      (alphaTensorLift Br k hlin ψ hψ y x))
    (compCell (alphaTensorLift Br k hlin ψ hψ x y)
      (alphaCell (isPassing_alphaHalfBraiding Br k hlin _)
        (isPassing_alphaHalfBraiding Br k hlin _) (Br.braiding.bApp x y)))
    (alphaBraidingCell Br k hlin ψ hψ x y).hom :=
  cellCompatible_commuteJoin (isPassing_alphaHalfBraiding Br k hlin x)
    (isPassing_alphaHalfBraiding Br k hlin y) _ _ (hasPassingSquares_alphaHalfBraiding Br k hlin x)
    (hasPassingMonoidality_alphaHalfBraiding Br k hlin x) (hψ y x).trans_eq (hψ x y).trans_eq
    (cellSquare_alphaTensorLift Br k hlin ψ hψ y x)
    (cellSquare_alphaTensorLift Br k hlin ψ hψ x y)
    (cellApp_alphaBraidingCell Br k hlin ψ hψ x y)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The comparison with the braiding is natural. -/
theorem alphaBraidingCell_natural {x y x' y' : B} (f : x ⟶ x') (g : y ⟶ y') :
    let α := alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin
    (OppEnd.monoidal k (algModule MB μ η)).tensorHom (α.map f) (α.map g) ◁
        (alphaBraidingCell Br k hlin ψ hψ x' y').hom ≫
        (pasteNat (tensorComparisonNat (pairingEquivalence Br.hexagonators k hlin ψ hψ).hom f g)
          (α.mapSquare (Br.braiding.bNat f g))).hom =
      (pasteNat (crossSquare (alphaHalfBraiding (μ := μ) (η := η) Br k hlin x).squares
            (alphaCell (isPassing_alphaHalfBraiding Br k hlin x)
              (isPassing_alphaHalfBraiding Br k hlin x') f) (α.map g))
          (tensorComparisonNat (pairingEquivalence Br.hexagonators k hlin ψ hψ).hom g f)).hom ≫
        (alphaBraidingCell Br k hlin ψ hψ x y).hom ▷ α.map (MB.tensorHom g f) :=
  uNatural_commuteJoin (isPassing_alphaHalfBraiding Br k hlin x) _
    (hasPassingSquares_alphaHalfBraiding Br k hlin x)
    (joinSquares_pairingEquivalence Br k hlin ψ hψ)
    (cellApp_alphaBraidingCell Br k hlin ψ hψ x y)
    (cellApp_alphaBraidingCell Br k hlin ψ hψ x' y') f g

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The naturality cells of the tensor comparison are 2-morphisms of the centre. -/
theorem alphaTensorLift_square {x y x' y' : B} (f : x ⟶ x') (g : y ⟶ y') : CellCompatible
    (compCell (tensorCell
        (alphaCell (isPassing_alphaHalfBraiding Br k hlin x)
          (isPassing_alphaHalfBraiding Br k hlin x') f)
        (alphaCell (isPassing_alphaHalfBraiding Br k hlin y)
          (isPassing_alphaHalfBraiding Br k hlin y') g))
      (alphaTensorLift Br k hlin ψ hψ x' y'))
    (compCell (alphaTensorLift Br k hlin ψ hψ x y)
      (alphaCell (isPassing_alphaHalfBraiding Br k hlin _) (isPassing_alphaHalfBraiding Br k hlin _)
        (MB.tensorHom f g)))
    (tensorComparisonNat (pairingEquivalence Br.hexagonators k hlin ψ hψ).hom f g).hom :=
  tensorLift_square _ _ _ _ _ _ (hψ x y).trans_eq (hψ x' y').trans_eq
    (cellSquare_alphaTensorLift Br k hlin ψ hψ x y)
    (cellSquare_alphaTensorLift Br k hlin ψ hψ x' y')
    ((joinSquares_pairingEquivalence Br k hlin ψ hψ).nat_eq f g)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The associativity cells are 2-morphisms of the centre. -/
theorem alphaTensorLift_assoc
    {ω : ∀ x y z, TensorComparison.AssocCell (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η))
      (pairingEquivalence Br.hexagonators k hlin ψ hψ).hom x y z}
  (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
      ((joinSquares_pairingEquivalence Br k hlin ψ hψ).readSource x y z m)
      ((joinSquares_pairingEquivalence Br k hlin ψ hψ).readTarget x y z m)
      (joinCell (algModule MB μ η) x y z m).hom) (p q r : B) :
    CellCompatible
      (compCell (tensorCell (alphaTensorLift Br k hlin ψ hψ p q)
          (idCell (alphaHalfBraiding (μ := μ) (η := η) Br k hlin r).app))
        (compCell (alphaTensorLift Br k hlin ψ hψ (MB.tensorObj p q) r)
          (alphaCell (isPassing_alphaHalfBraiding Br k hlin _)
            (isPassing_alphaHalfBraiding Br k hlin _) (MB.assocApp p q r))))
      (compCell (associatorCell (OppEnd.monoidal k (algModule MB μ η)).pentagonator
          (alphaHalfBraiding (μ := μ) (η := η) Br k hlin p).app
          (alphaHalfBraiding (μ := μ) (η := η) Br k hlin q).app
          (alphaHalfBraiding (μ := μ) (η := η) Br k hlin r).app)
        (compCell (tensorCell (idCell (alphaHalfBraiding (μ := μ) (η := η) Br k hlin p).app)
            (alphaTensorLift Br k hlin ψ hψ q r))
          (alphaTensorLift Br k hlin ψ hψ p (MB.tensorObj q r))))
      (ω p q r).hom :=
  tensorLift_assoc (fun x => isPassing_alphaHalfBraiding Br k hlin x)
    (joinSquares_pairingEquivalence Br k hlin ψ hψ)
    (cellSquare_alphaTensorLift Br k hlin ψ hψ) hω p q r

variable {J : (endMonad MB.toTensorAssociator μ η).Alg}
  (hJ : ∀ (X Y : LinearModuleEnd k (algModule MB μ η)) (t t' : X ⟶ Y),
    Function.Bijective ((endEval X Y J).map : (t ⟶ t') → _))
  {ω : ∀ x y z, TensorComparison.AssocCell (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η))
      (pairingEquivalence Br.hexagonators k hlin ψ hψ).hom x y z}
  (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
      ((joinSquares_pairingEquivalence Br k hlin ψ hψ).readSource x y z m)
      ((joinSquares_pairingEquivalence Br k hlin ψ hψ).readTarget x y z m)
      (joinCell (algModule MB μ η) x y z m).hom)

set_option maxHeartbeats 1500000 in
-- The fields are unified with their statements over alpha induction.
/-- Alpha induction is a monoidal homomorphism. -/
def alphaHomomorphism :
    MonoidalHomomorphism MB (OppEnd.monoidal k (algModule MB μ η)) where
  toPseudofunctor := alphaPseudo Br.hexagonators k hlin
  χ := pairingEquivalence Br.hexagonators k hlin ψ hψ
  ι := (joinSquares_pairingEquivalence Br k hlin ψ hψ).unitEquivalence
  ω := ω
  ω_naturality := assocCellNatural_alphaPseudo _ ω hω
  γ := (joinSquares_pairingEquivalence Br k hlin ψ hψ).leftUnitCellAt hJ
  γ_naturality := (joinSquares_pairingEquivalence Br k hlin ψ hψ).leftUnitCellNatural hJ
  δ := (joinSquares_pairingEquivalence Br k hlin ψ hψ).rightUnitCellAt hJ
  δ_naturality := (joinSquares_pairingEquivalence Br k hlin ψ hψ).rightUnitCellNatural hJ
  hta1 := hta1_alphaPseudo _ ω hω
  hta2 := (joinSquares_pairingEquivalence Br k hlin ψ hψ).hta2_unitData hω hJ

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
set_option maxHeartbeats 1500000 in
-- The fields are unified with their statements over alpha induction.
/-- The cells of alpha induction lift it to half-braided objects. -/
theorem liftLaws_alpha : LiftLaws
    (alphaHomomorphism Br k hlin ψ hψ hJ hω).toMonoidalHomomorphismData
    (alphaHalfBraiding Br k hlin)
    (fun {x y} f => alphaCell (isPassing_alphaHalfBraiding Br k hlin x)
      (isPassing_alphaHalfBraiding Br k hlin y) f) (alphaTensorLift Br k hlin ψ hψ) where
  cell_natural {x y} f := alphaCell_natural _ _ (hasPassingSquares_alphaHalfBraiding Br k hlin x)
    (hasPassingSquares_alphaHalfBraiding Br k hlin y) f
  cell_monoidal {x y} f := alphaCell_monoidal _ _
    (hasPassingMonoidality_alphaHalfBraiding Br k hlin x)
    (hasPassingMonoidality_alphaHalfBraiding Br k hlin y) f
  cell_map₂ θ := alphaCell_map₂ _ _ θ
  cell_id _ := alphaCell_id _
  cell_comp f g := alphaCell_comp _ _ _ f g
  tensorLift_natural := alphaTensorLift_natural Br k hlin ψ hψ
  tensorLift_monoidal := alphaTensorLift_monoidal Br k hlin ψ hψ
  tensorLift_square f g := alphaTensorLift_square Br k hlin ψ hψ f g
  tensorLift_assoc := alphaTensorLift_assoc Br k hlin ψ hψ hω

set_option maxHeartbeats 1500000 in
-- The fields are unified with their statements over alpha induction.
/-- Alpha induction is a central homomorphism. -/
def alphaCentral : CentralHomomorphism Br (OppEnd.monoidal k (algModule MB μ η)) where
  toMonoidalHomomorphism := alphaHomomorphism Br k hlin ψ hψ hJ hω
  halfBraiding := alphaHalfBraiding Br k hlin
  cell {x y} f := alphaCell (isPassing_alphaHalfBraiding Br k hlin x)
    (isPassing_alphaHalfBraiding Br k hlin y) f
  tensorLift := alphaTensorLift Br k hlin ψ hψ
  __ := liftLaws_alpha Br k hlin ψ hψ hJ hω
  liftsUnit := (liftLaws_alpha Br k hlin ψ hψ hJ hω).liftsUnit
  u := alphaBraidingCell Br k hlin ψ hψ
  u_naturality f g := alphaBraidingCell_natural Br k hlin ψ hψ f g
  u_comm := alphaBraidingCell_comm Br k hlin ψ hψ
  hexagon₁ := respectsFirstHexagon_alphaPseudo
    (ωn := (alphaHomomorphism Br k hlin ψ hψ hJ hω).ω_naturality)
    (γn := (alphaHomomorphism Br k hlin ψ hψ hJ hω).γ_naturality)
    (δn := (alphaHomomorphism Br k hlin ψ hψ hJ hω).δ_naturality)
    (joinSquares_pairingEquivalence Br k hlin ψ hψ) hψ hω (alphaHalfBraiding Br k hlin)
    (isPassing_alphaHalfBraiding Br k hlin) (hasPassingSquares_alphaHalfBraiding Br k hlin)
    (hasPassingMonoidality_alphaHalfBraiding Br k hlin)
    (alphaBraidingCell Br k hlin ψ hψ) (cellApp_alphaBraidingCell Br k hlin ψ hψ)
  hexagon₂ := respectsSecondHexagon_alphaPseudo
    (ωn := (alphaHomomorphism Br k hlin ψ hψ hJ hω).ω_naturality)
    (γn := (alphaHomomorphism Br k hlin ψ hψ hJ hω).γ_naturality)
    (δn := (alphaHomomorphism Br k hlin ψ hψ hJ hω).δ_naturality)
    Br.shuffleThreeOne (joinSquares_pairingEquivalence Br k hlin ψ hψ) hψ hω
    (alphaHalfBraiding Br k hlin) (isPassing_alphaHalfBraiding Br k hlin)
    (alphaBraidingCell Br k hlin ψ hψ) (cellApp_alphaBraidingCell Br k hlin ψ hψ)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its pseudofunctor is alpha induction. -/
@[simp]
theorem alphaCentral_toPseudofunctor :
    (alphaCentral Br k hlin ψ hψ hJ hω).toPseudofunctor = alphaPseudo Br.hexagonators k hlin :=
  rfl

end FarTopology.Fusion

end
