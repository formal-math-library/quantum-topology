/-
The associativity cells of alpha induction as a monoidal homomorphism are natural.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Alpha
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.JoinSplit
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.AssociatorNat
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.SquareComm
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorSquare

/-!
# The associativity cells of alpha induction are natural

Let a tensor comparison of alpha induction join two actions by inverse associativities and let
its naturality squares join successive 1-morphisms. Then a family of associativity cells that
reads as joining three is a modification.

* `FarTopology.Fusion.JoinSquares`: the condition on the comparison.
* `FarTopology.Fusion.assocCellNatural_alphaPseudo`: the law.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {d : e ⟶ e}
  {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)] [∀ p q : B, Linear k (p ⟶ q)]
  (hlin : MB.IsLinear k)

variable
  (χ : ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
    MB.tensor.comp (alphaPseudo H k hlin))

/-- The comparison joins two actions by inverse associativities and its squares join successive
1-morphisms. -/
structure JoinSquares : Prop where
  /-- The transformations underlying the components. -/
  trans_eq (x y : B) : (χ.app (x, y)).hom.trans = pairTrans (algModule MB μ η) x y
  /-- The naturality squares. -/
  nat_eq {x y x' y' : B} (f : x ⟶ x') (g : y ⟶ y')
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    cellApp k (algModule MB μ η) (χ.naturality (f ×ₘ g)).hom m ≍
      (joinNat (algModule MB μ η) f g m).hom

variable {H k hlin χ}

/-- A component of the comparison as an inverse associativity. -/
def JoinSquares.appIso (hχ : JoinSquares H k hlin χ) (x y : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (χ.app (x, y)).hom.trans.app m ≅ actInvApp (algModule MB μ η) x y m :=
  eqToIso (congrArg (fun t => t.app m) (hχ.trans_eq x y))

/-- The squares of the comparison, read at an object. -/
theorem JoinSquares.squareComm (hχ : JoinSquares H k hlin χ) {x y x' y' : B} (f : x ⟶ x')
    (g : y ⟶ y') (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    SquareComm (cellIso k (algModule MB μ η)
        (tensorComparisonNat (S := MB.toTensorAssociator)
          (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χ f g) m)
      (joinNat (algModule MB μ η) f g m) (hχ.appIso x y m).hom (hχ.appIso x' y' m).hom :=
  squareComm_eqToIso_of_heq (congrArg (fun t => t.app m) (hχ.trans_eq x y))
    (congrArg (fun t => t.app m) (hχ.trans_eq x' y')) (hχ.nat_eq f g m)

/-- The source of an associativity cell, read at an object. -/
def JoinSquares.readSource (hχ : JoinSquares H k hlin χ) (x y z : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :=
  readComp (OppEnd.readRight k (algModule MB μ η) (χ.app (x, y))
      ((alphaPseudo H k hlin).obj z) m ≪≫ hχ.appIso x y ((algModule MB μ η).actObj z m))
    (readComp (hχ.appIso (MB.tensorObj x y) z m)
      (Iso.refl ((algModule MB μ η).actHom (MB.assocApp x y z) (𝟙 m))))

/-- The target of an associativity cell, read at an object. -/
def JoinSquares.readTarget (hχ : JoinSquares H k hlin χ) (x y z : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :=
  readComp (OppEnd.readAssoc k (algModule MB μ η) ((alphaPseudo H k hlin).obj x)
      ((alphaPseudo H k hlin).obj y) ((alphaPseudo H k hlin).obj z) m)
    (readComp (OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo H k hlin).obj x) (χ.app (y, z)) m
        ≪≫ ((alphaPseudo H k hlin).obj x).1.map₂Iso (hχ.appIso y z m))
      (hχ.appIso x (MB.tensorObj y z) m)) ≪≫
  λ_ ((algModule MB μ η).actHom (𝟙 x) (actInvApp (algModule MB μ η) y z m) ≫
    actInvApp (algModule MB μ η) x (MB.tensorObj y z) m)

variable {x y z x' y' z' : B} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z')
  (m : (endMonad MB.toTensorAssociator μ η).Alg)

/-- The squares at the source of the associativity cells, read at an object. -/
theorem JoinSquares.source_squareComm (hχ : JoinSquares H k hlin χ) :
    SquareComm
      (pasteNat
        (cellIso k (algModule MB μ η) ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorNat
          (tensorComparisonNat (S := MB.toTensorAssociator) χ f g)
          (idNat ((alphaPseudo H k hlin).map h))) m)
        (pasteNat
          (cellIso k (algModule MB μ η) (tensorComparisonNat (S := MB.toTensorAssociator)
            (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χ (MB.tensorHom f g) h) m)
          (cellIso k (algModule MB μ η)
            ((alphaPseudo H k hlin).mapSquare (MB.assocNat f g h)) m)))
      (pasteNat (sqVPaste (assocInvIdNat (algModule MB μ η) x y
            ((algModule MB μ η).actHom h (𝟙 m)))
          (joinNat (algModule MB μ η) f g ((algModule MB μ η).actObj z' m)))
        (pasteNat (joinNat (algModule MB μ η) (MB.tensorHom f g) h m)
          ((algModule MB μ η).actNat (MB.assocNat f g h) (idNat (𝟙 m)))))
      (hχ.readSource x y z m).hom (hχ.readSource x' y' z' m).hom := by
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  have a₁ := squareComm_of_reads
    (n := cellIso k A ((OppEnd.tensorAssociator k A).tensorNat (tensorComparisonNat χ f g)
      (idNat (α.map h))) m)
    (OppEnd.reads_tensorNat_idRight k A (tensorComparisonNat χ f g) (α.map h) m)
  have a₂ : SquareComm ((χ.app (x, y)).hom.trans.naturality ((α.map h).hom.trans.app m))
      (assocInvIdNat A x y (A.actHom h (𝟙 m)))
      (hχ.appIso x y (A.actObj z m)).hom (hχ.appIso x y (A.actObj z' m)).hom :=
    squareComm_eqToIso (hχ.trans_eq x y) (A.actHom h (𝟙 m))
  have a₄ : SquareComm (cellIso k A (α.mapSquare (MB.assocNat f g h)) m)
      (A.actNat (MB.assocNat f g h) (idNat (𝟙 m))) (𝟙 _) (𝟙 _) := by
    rw [← A.free_mapSquare]
    exact SquareComm.refl _
  exact squareComm_readPaste
    (e := OppEnd.readRight k A (χ.app (x, y)) (α.obj z) m ≪≫ hχ.appIso x y (A.actObj z m))
    (e' := OppEnd.readRight k A (χ.app (x', y')) (α.obj z') m ≪≫
      hχ.appIso x' y' (A.actObj z' m))
    (a₁.comp (a₂.sqVPaste (hχ.squareComm f g (A.actObj z' m))))
    (squareComm_readPaste (hχ.squareComm (MB.tensorHom f g) h m) (i := Iso.refl _)
      (i' := Iso.refl _) a₄)

/-- The squares at the target of the associativity cells, read at an object. -/
theorem JoinSquares.target_squareComm (hχ : JoinSquares H k hlin χ) :
    SquareComm
      (pasteNat
        (cellIso k (algModule MB μ η) ((OppEnd.tensorAssociator k (algModule MB μ η)).assocNat
          ((alphaPseudo H k hlin).map f) ((alphaPseudo H k hlin).map g)
          ((alphaPseudo H k hlin).map h)) m)
        (pasteNat
          (cellIso k (algModule MB μ η) ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorNat
            (idNat ((alphaPseudo H k hlin).map f))
            (tensorComparisonNat (S := MB.toTensorAssociator) χ g h)) m)
          (cellIso k (algModule MB μ η) (tensorComparisonNat (S := MB.toTensorAssociator)
            (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χ f (MB.tensorHom g h)) m)))
      (whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso (((algModule MB μ η).actBy x).mapComp
            ((algModule MB μ η).actHom (𝟙 y) ((algModule MB μ η).actHom h (𝟙 m)))
            ((algModule MB μ η).actHom g (𝟙 ((algModule MB μ η).actObj z' m)))).symm _) _ ≪≫
        pasteNat
          (sqVPaste (((algModule MB μ η).actBy x).mapSquare (joinNat (algModule MB μ η) g h m))
            ((actTrans (algModule MB μ η) f).naturality
              (actInvApp (algModule MB μ η) y' z' m)).symm)
          (joinNat (algModule MB μ η) f (MB.tensorHom g h) m))
      (hχ.readTarget x y z m).hom (hχ.readTarget x' y' z' m).hom := by
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  have b₁ := squareComm_of_reads
    (n := cellIso k A ((OppEnd.tensorAssociator k A).tensorNat (idNat (α.map f))
      (tensorComparisonNat χ g h)) m)
    (OppEnd.reads_tensorNat_idLeft k A (α.map f) (tensorComparisonNat χ g h) m)
  have b₂ : SquareComm
      ((α.map f).hom.trans.naturality ((χ.app (y', z')).hom.trans.app m)).symm
      ((actTrans A f).naturality (actInvApp A y' z' m)).symm
      ((α.obj x).1.map₂ (hχ.appIso y' z' m).hom) ((α.obj x').1.map₂ (hχ.appIso y' z' m).hom) :=
    SquareComm.of_legsComm ((α.map f).hom.trans.naturality_naturality (hχ.appIso y' z' m).hom)
  have b₃ := squareComm_readPaste
    (e := OppEnd.readLeft k A (α.obj x) (χ.app (y, z)) m ≪≫
      (α.obj x).1.map₂Iso (hχ.appIso y z m))
    (e' := OppEnd.readLeft k A (α.obj x') (χ.app (y', z')) m ≪≫
      (α.obj x').1.map₂Iso (hχ.appIso y' z' m))
    (b₁.comp (((hχ.squareComm g h m).map (α.obj x).1.toPseudofunctor).sqVPaste b₂))
    (hχ.squareComm f (MB.tensorHom g h) m)
  let φ := OppEnd.assocRebracket k A (α.map f) (α.map g) (α.map h) m
  have ea : cellIso k A
      ((OppEnd.tensorAssociator k A).assocNat (α.map f) (α.map g) (α.map h)) m =
      ρ_ _ ≪≫ φ ≪≫ (λ_ _).symm :=
    Iso.ext (OppEnd.cellApp_assocNat_eq k A (α.map f) (α.map g) (α.map h) m)
  exact (squareComm_readPaste (e := OppEnd.readAssoc k A (α.obj x) (α.obj y) (α.obj z) m)
    (e' := OppEnd.readAssoc k A (α.obj x') (α.obj y') (α.obj z') m)
    (ea.symm ▸ SquareComm.refl (ρ_ _ ≪≫ φ ≪≫ (λ_ _).symm)) b₃).comp (squareComm_dropFirst φ _)

/-- **The associativity cells of alpha induction are natural.** -/
theorem assocCellNatural_alphaPseudo (hχ : JoinSquares H k hlin χ)
    (ω : ∀ x y z, TensorComparison.AssocCell (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χ x y z)
    (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
      (hχ.readSource x y z m) (hχ.readTarget x y z m)
      (joinCell (algModule MB μ η) x y z m).hom) :
    TensorComparison.AssocCellNatural χ ω := by
  intro x y z x' y' z' f g h
  refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
  exact squareComm_conj (hχ.source_squareComm f g h m) (hχ.target_squareComm f g h m)
    (hω x y z m) (hω x' y' z' m) (joinCell_squareComm_split (algModule MB μ η) f g h m)

end FarTopology.Fusion

end
