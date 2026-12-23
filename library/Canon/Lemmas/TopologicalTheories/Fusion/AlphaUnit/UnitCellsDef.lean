/-
The unit and the two unit cells of alpha induction.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaNatural
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.UnitComparison
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.Evaluation

/-!
# The unit cells of alpha induction

The unit of alpha induction is the transformation with components the sections of the unit. The
two unit cells are the 2-morphisms whose values at a detecting object are the cancellations by
the triangles `lambda` and `mu`.

* `FarTopology.Fusion.JoinSquares.unitHom`: the unit.
* `FarTopology.Fusion.JoinSquares.unitEquivalence`: it is an equivalence.
* `FarTopology.Fusion.JoinSquares.leftUnitCellAt`,
  `FarTopology.Fusion.JoinSquares.rightUnitCellAt`: the cells.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {d : e ⟶ e}
  {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)] [∀ p q : B, Linear k (p ⟶ q)]
  {hlin : MB.IsLinear k}
  {χ : ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
    MB.tensor.comp (alphaPseudo H k hlin)}
  (hχ : JoinSquares H k hlin χ)

/-- An isomorphism of read cells gives the reading of its conjugate. -/
theorem reads_of_conj {Q : Type*} [Bicategory Q] {p q : Q} {f g f' g' : p ⟶ q} {θ : f ⟶ g}
    (ef : f ≅ f') (τ : f' ≅ g') (eg : g ≅ g') (h : θ = (ef ≪≫ τ ≪≫ eg.symm).hom) :
    Reads θ ef eg τ.hom := by
  subst h
  simp [Reads]

/-- The component of the comparison at the unit, as a module transformation. -/
abbrev unitPairHom :
    (algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit).comp
        (algActFunctor H MB.tensorUnit.unit) ⟶
      algActFunctor H (MB.tensorObj MB.tensorUnit.unit MB.tensorUnit.unit) :=
  (χ.app (MB.tensorUnit.unit, MB.tensorUnit.unit)).hom

namespace JoinSquares

/-- The unit of alpha induction. -/
def unitHom :
    (OppEnd.tensorUnit k (algModule MB μ η)).unit ⟶
      (alphaPseudo (μ := μ) (η := η) H k hlin).obj MB.tensorUnit.unit :=
  InducedBicategory.mkHom (unitComparison H (unitPairHom (χ := χ))
    (hχ.trans_eq MB.tensorUnit.unit MB.tensorUnit.unit))

/-- The unit of alpha induction is an equivalence. -/
theorem isEquivalence_unitHom : Bicategory.IsEquivalence hχ.unitHom := by
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := isEquivalence_unitComparison H (unitPairHom (χ := χ))
    (hχ.trans_eq MB.tensorUnit.unit MB.tensorUnit.unit)
  exact ⟨InducedBicategory.mkHom g, ⟨InducedBicategory.isoMk u⟩, ⟨InducedBicategory.isoMk c⟩⟩

/-- The unit of alpha induction as an adjoint equivalence. -/
def unitEquivalence :
    Bicategory.Equivalence (OppEnd.tensorUnit k (algModule MB μ η)).unit
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj MB.tensorUnit.unit) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit hχ.isEquivalence_unitHom.choose_spec.1.some
    hχ.isEquivalence_unitHom.choose_spec.2.some

/-- The source of a left unit cell, read at an object. -/
def readUnitLeft (c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom hχ.unitHom
          (𝟙 ((alphaPseudo H k hlin).obj c)) ≫ χ.app (MB.tensorUnit.unit, c) ≫
        (alphaPseudo H k hlin).map (MB.tensorUnit.lApp c)).hom.trans.app m ≅
      unitSection (algModule MB μ η) ((algModule MB μ η).actObj c m) ≫
        actInvApp (algModule MB μ η) MB.tensorUnit.unit c m ≫
        (algModule MB μ η).actHom (MB.tensorUnit.lApp c) (𝟙 m) :=
  readComp (OppEnd.readRight k (algModule MB μ η) hχ.unitHom ((alphaPseudo H k hlin).obj c) m)
    (readComp (hχ.appIso MB.tensorUnit.unit c m) (Iso.refl _))

/-- The source of a right unit cell, read at an object. -/
def readUnitRight (a : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom
          (𝟙 ((alphaPseudo H k hlin).obj a)) hχ.unitHom ≫ χ.app (a, MB.tensorUnit.unit) ≫
        (alphaPseudo H k hlin).map (MB.tensorUnit.rApp a)).hom.trans.app m ≅
      (algModule MB μ η).actHom (𝟙 a) (unitSection (algModule MB μ η) m) ≫
        actInvApp (algModule MB μ η) a MB.tensorUnit.unit m ≫
        (algModule MB μ η).actHom (MB.tensorUnit.rApp a) (𝟙 m) :=
  readComp (OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo H k hlin).obj a) hχ.unitHom m)
    (readComp (hχ.appIso a MB.tensorUnit.unit m) (Iso.refl _))

end JoinSquares

/-- The left unitor of the opposite tensor product at an object. -/
def readLeftUnitor (X : LinearModuleEnd k (algModule MB μ η))
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((OppEnd.tensorUnit k (algModule MB μ η)).lApp X).hom.trans.app m ≅ 𝟙 (X.1.obj m) :=
  Iso.refl _

/-- The right unitor of the opposite tensor product at an object. -/
def readRightUnitor (X : LinearModuleEnd k (algModule MB μ η))
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((OppEnd.tensorUnit k (algModule MB μ η)).rApp X).hom.trans.app m ≅ 𝟙 (X.1.obj m) :=
  Iso.refl _

variable {J : (endMonad MB.toTensorAssociator μ η).Alg}
  (hJ : ∀ (X Y : LinearModuleEnd k (algModule MB μ η)) (t t' : X ⟶ Y),
    Function.Bijective ((endEval X Y J).map : (t ⟶ t') → _))

/-- Evaluation at a detecting object is fully faithful. -/
def detectFullyFaithful (X Y : LinearModuleEnd k (algModule MB μ η)) :
    (endEval X Y J).FullyFaithful where
  preimage {t t'} f := (Equiv.ofBijective _ (hJ X Y t t')).symm f
  map_preimage {t t'} f := (Equiv.ofBijective _ (hJ X Y t t')).apply_symm_apply f
  preimage_map {t t'} f := (Equiv.ofBijective _ (hJ X Y t t')).symm_apply_apply f

include hJ in
/-- 2-morphisms with the same value at a detecting object are equal. -/
theorem detect_ext {X Y : LinearModuleEnd k (algModule MB μ η)} {t t' : X ⟶ Y} {s s' : t ⟶ t'}
    (h : cellApp k (algModule MB μ η) s J = cellApp k (algModule MB μ η) s' J) : s = s' :=
  (hJ X Y t t').injective h

namespace JoinSquares

/-- The left unit cell of alpha induction. -/
def leftUnitCellAt (c : B) :
    TensorComparison.LeftUnitCell (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η)) (U := MB.tensorUnit)
      (U' := OppEnd.tensorUnit k (algModule MB μ η)) χ hχ.unitHom c :=
  (detectFullyFaithful hJ _ _).preimageIso
    (readLeftUnitor ((alphaPseudo H k hlin).obj c) J ≪≫
      (unitLeftCell (algModule MB μ η) c J).symm ≪≫ (hχ.readUnitLeft c J).symm)

/-- The right unit cell of alpha induction. -/
def rightUnitCellAt (a : B) :
    TensorComparison.RightUnitCell (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η)) (U := MB.tensorUnit)
      (U' := OppEnd.tensorUnit k (algModule MB μ η)) χ hχ.unitHom a :=
  (detectFullyFaithful hJ _ _).preimageIso
    (hχ.readUnitRight a J ≪≫ unitRightCell (algModule MB μ η) a J ≪≫
      (readRightUnitor ((alphaPseudo H k hlin).obj a) J).symm)

/-- The left unit cell reads as the inverse of the left cancellation at the detecting object. -/
theorem reads_leftUnitCellAt (c : B) :
    Reads (cellApp k (algModule MB μ η) (hχ.leftUnitCellAt hJ c).hom J)
      (readLeftUnitor ((alphaPseudo H k hlin).obj c) J) (hχ.readUnitLeft c J)
      (unitLeftCell (algModule MB μ η) c J).inv := by
  exact reads_of_conj (readLeftUnitor _ J) (unitLeftCell (algModule MB μ η) c J).symm
    (hχ.readUnitLeft c J) ((detectFullyFaithful hJ _ _).map_preimage _)

/-- The right unit cell reads as the middle cancellation at the detecting object. -/
theorem reads_rightUnitCellAt (a : B) :
    Reads (cellApp k (algModule MB μ η) (hχ.rightUnitCellAt hJ a).hom J)
      (hχ.readUnitRight a J) (readRightUnitor ((alphaPseudo H k hlin).obj a) J)
      (unitRightCell (algModule MB μ η) a J).hom := by
  exact reads_of_conj (hχ.readUnitRight a J) (unitRightCell (algModule MB μ η) a J)
    (readRightUnitor _ J) ((detectFullyFaithful hJ _ _).map_preimage _)

end JoinSquares

end FarTopology.Fusion

end
