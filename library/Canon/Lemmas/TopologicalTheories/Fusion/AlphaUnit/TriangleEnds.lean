/-
The data of the unit axiom of alpha induction and its ends at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.CellsNatural
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.TriangleLegs
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.TriangleReads
import Canon.Lemmas.Bicategory.CompositeEnds
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Threefold

/-!
# The ends of the open triangle, read at an object

Joining, the unit and the two unit cells are the data of a monoidal homomorphism short of its two
axioms. The two threefold ends of its unit axiom read as the two ends of the open triangle, and
so do their rebracketings.

* `FarTopology.Fusion.JoinSquares.unitData`: the data.
* `FarTopology.Fusion.JoinSquares.readEndLeft`, `FarTopology.Fusion.JoinSquares.readEndRight`:
  the ends.
* `FarTopology.Fusion.JoinSquares.reads_splitLeft`,
  `FarTopology.Fusion.JoinSquares.reads_splitRight`: the rebracketings.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u} [Bicategory.{w, v} Q] {o p q : Q}

/-- Replacing a doubled identity factor behind reads as an identity. -/
theorem core_readDoubled {z : o ⟶ p} {φ : z ⟶ z} (hφ : φ = 𝟙 z) {y : o ⟶ q} {y' : q ⟶ p}
    (mc : z ≅ y ≫ y') :
    Reads (φ ▷ (𝟙 p ≫ 𝟙 p) ≫ z ◁ (ρ_ (𝟙 p)).hom) (whiskerLeftIso z (λ_ (𝟙 p)) ≪≫ ρ_ z ≪≫ mc)
      (ρ_ z ≪≫ mc) (𝟙 (y ≫ y')) := by
  subst hφ
  simp [Reads, unitors_equal]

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

namespace JoinSquares

/-- Alpha induction with joining and its unit cells, as data. -/
abbrev unitData :
    MonoidalHomomorphismData MB.tensorUnit (OppEnd.tensorUnit k (algModule MB μ η)) where
  toPseudofunctor := alphaPseudo H k hlin
  χ := χe
  ι := hχ.unitEquivalence
  ω := ω
  ω_naturality := assocCellNatural_alphaPseudo hχ ω hω
  γ := hχ.leftUnitCellAt hJ
  γ_naturality := hχ.leftUnitCellNatural hJ
  δ := hχ.rightUnitCellAt hJ
  δ_naturality := hχ.rightUnitCellNatural hJ

variable (a c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg)

/-- The end `((1 ⊗ ι, χ) ⊗ 1, χ)` at an object. -/
def readEndLeft :
    ((hχ.unitData hω hJ).tensorEnd ((hχ.unitData hω hJ).tensorEnd
        (𝟙 ((alphaPseudo H k hlin).obj a)) hχ.unitHom)
      (𝟙 ((alphaPseudo H k hlin).obj c))).hom.trans.app m ≅
      unitEndLeft (algModule MB μ η) a c m :=
  readComp
    (OppEnd.readRight k (algModule MB μ η)
        ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom
            (𝟙 ((alphaPseudo H k hlin).obj a)) hχ.unitHom ≫ χe.hom.app (a, MB.tensorUnit.unit))
        ((alphaPseudo H k hlin).obj c) m ≪≫
      readComp
        (OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo H k hlin).obj a) hχ.unitHom
          ((algModule MB μ η).actObj c m))
        (hχ.appIso a MB.tensorUnit.unit ((algModule MB μ η).actObj c m)))
    (hχ.appIso (MB.tensorObj a MB.tensorUnit.unit) c m)

/-- The end `(1 ⊗ (ι ⊗ 1, χ), χ)` at an object. -/
def readEndRight :
    ((hχ.unitData hω hJ).tensorEnd (𝟙 ((alphaPseudo H k hlin).obj a))
      ((hχ.unitData hω hJ).tensorEnd hχ.unitHom
        (𝟙 ((alphaPseudo H k hlin).obj c)))).hom.trans.app m ≅
      unitEndRight (algModule MB μ η) a c m :=
  readComp
    ((OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo H k hlin).obj a)
        ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom hχ.unitHom
            (𝟙 ((alphaPseudo H k hlin).obj c)) ≫ χe.hom.app (MB.tensorUnit.unit, c)) m ≪≫
        ((alphaPseudo H k hlin).obj a).1.mapComp _ _) ≪≫
      readComp
        (((alphaPseudo H k hlin).obj a).1.map₂Iso
          (OppEnd.readRight k (algModule MB μ η) hχ.unitHom ((alphaPseudo H k hlin).obj c) m))
        (((alphaPseudo H k hlin).obj a).1.map₂Iso (hχ.appIso MB.tensorUnit.unit c m)))
    (hχ.appIso a (MB.tensorObj MB.tensorUnit.unit c) m)

/-- The rebracketing of the left end reads as an associator. -/
theorem reads_splitLeft :
    Reads ((cellIso k (algModule MB μ η) ((hχ.unitData hω hJ).splitLeft
          (𝟙 ((alphaPseudo H k hlin).obj a)) hχ.unitHom (𝟙 ((alphaPseudo H k hlin).obj c))) m).hom)
      (readComp
        (OppEnd.readRight k (algModule MB μ η)
            ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom
              (𝟙 ((alphaPseudo H k hlin).obj a)) hχ.unitHom) ((alphaPseudo H k hlin).obj c) m ≪≫
          OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo H k hlin).obj a) hχ.unitHom
            ((algModule MB μ η).actObj c m))
        (readComp
          (OppEnd.readRight k (algModule MB μ η) (χe.hom.app (a, MB.tensorUnit.unit))
              ((alphaPseudo H k hlin).obj c) m ≪≫
            hχ.appIso a MB.tensorUnit.unit ((algModule MB μ η).actObj c m))
          (hχ.appIso (MB.tensorObj a MB.tensorUnit.unit) c m)))
      (hχ.readEndLeft hω hJ a c m) (α_ _ _ _).inv := by
  let A := algModule MB μ η
  let X := (alphaPseudo (μ := μ) (η := η) H k hlin).obj a
  let Y := (alphaPseudo (μ := μ) (η := η) H k hlin).obj c
  let f := (OppEnd.tensorAssociator k A).tensorHom (𝟙 X) hχ.unitHom
  let g := χe.hom.app (a, MB.tensorUnit.unit)
  have hθ : Reads (cellApp k A
      ((OppEnd.tensorAssociator k A).tensorHomIso (Iso.refl (f ≫ g)) (ρ_ (𝟙 Y))).hom m)
      (OppEnd.readRightTwice k A (f ≫ g) Y m) (OppEnd.readRight k A (f ≫ g) Y m) (𝟙 _) := by
    rw [← OppEnd.readRightVia_refl k A (f ≫ g) Y m]
    refine OppEnd.reads_tensorHomIso_right k A (f ≫ g) (ρ_ (𝟙 Y)) m
      (λ_ (𝟙 (Y.1.obj m))) (Iso.refl _) ?_
    exact (Category.comp_id _).trans unitors_equal.symm
  exact core_readSplit (OppEnd.reads_tensorator_right k A f g Y m) hθ
    (OppEnd.readLeft k A X hχ.unitHom (A.actObj c m))
    (hχ.appIso a MB.tensorUnit.unit (A.actObj c m))
    (hχ.appIso (MB.tensorObj a MB.tensorUnit.unit) c m)

/-- The rebracketing of the right end reads as an associator. -/
theorem reads_splitRight :
    Reads ((cellIso k (algModule MB μ η) ((hχ.unitData hω hJ).splitRight
          (𝟙 ((alphaPseudo H k hlin).obj a)) hχ.unitHom (𝟙 ((alphaPseudo H k hlin).obj c))) m).hom)
      (readComp
        (OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo H k hlin).obj a)
            ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom hχ.unitHom
              (𝟙 ((alphaPseudo H k hlin).obj c))) m ≪≫
          ((alphaPseudo H k hlin).obj a).1.map₂Iso
            (OppEnd.readRight k (algModule MB μ η) hχ.unitHom ((alphaPseudo H k hlin).obj c) m))
        (readComp
          (OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo H k hlin).obj a)
              (χe.hom.app (MB.tensorUnit.unit, c)) m ≪≫
            ((alphaPseudo H k hlin).obj a).1.map₂Iso (hχ.appIso MB.tensorUnit.unit c m))
          (hχ.appIso a (MB.tensorObj MB.tensorUnit.unit c) m)))
      (hχ.readEndRight hω hJ a c m) (α_ _ _ _).inv := by
  let A := algModule MB μ η
  let X := (alphaPseudo (μ := μ) (η := η) H k hlin).obj a
  let Y := (alphaPseudo (μ := μ) (η := η) H k hlin).obj c
  let f := (OppEnd.tensorAssociator k A).tensorHom hχ.unitHom (𝟙 Y)
  let g := χe.hom.app (MB.tensorUnit.unit, c)
  have hθ : Reads (cellApp k A
      ((OppEnd.tensorAssociator k A).tensorHomIso (ρ_ (𝟙 X)) (Iso.refl (f ≫ g))).hom m)
      (whiskerLeftIso (X.1.map (f.hom.trans.app m ≫ g.hom.trans.app m))
          (λ_ (𝟙 _)) ≪≫ ρ_ _ ≪≫ X.1.mapComp (f.hom.trans.app m) (g.hom.trans.app m))
      (OppEnd.readLeft k A X (f ≫ g) m ≪≫ X.1.mapComp _ _) (𝟙 _) := by
    rw [OppEnd.cellApp_tensorHomIso]
    exact core_readDoubled (X.1.map₂_id _) _
  exact core_readSplit (OppEnd.reads_tensorator_left k A X f g m) hθ
    (X.1.map₂Iso (OppEnd.readRight k A hχ.unitHom Y m))
    (X.1.map₂Iso (hχ.appIso MB.tensorUnit.unit c m))
    (hχ.appIso a (MB.tensorObj MB.tensorUnit.unit c) m)

end JoinSquares

end FarTopology.Fusion

end
