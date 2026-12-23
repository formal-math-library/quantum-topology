import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SheafOperations
import Canon.Lemmas.MainEquivalence.SlotReadings.ModuleReading
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.RelabelledLevels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation

/-!
# Modules read as tuples of sheaves

Let the objects over operators of Hecke actions with labels be read as tuples of sheaves on local
systems with points, covariantly in the labels, such that the colours are read as the restrictions
of their readings to the neighbourhoods of the points, and a sheaf is a module whose reading it is.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SystemReading`: the readings.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k)

/-- The tuples of sheaves on the local systems with `n` points. -/
abbrev systemTuples (n : ℕ) :=
  homotopyIndex (qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))).proj

/-- Pullback of tuples of sheaves along a map of labels. -/
def systemTuples.relabel {m n : ℕ} (φ : Fin m → Fin n) :
    OperatorMap (systemTuples hm X W m) (systemTuples hm X W n) :=
  ofSymMon (C := qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin m))))
    (D := qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
    (isSymMonFunctor_pullback hm (tupleChange X W fun i => ⟨φ i.down⟩))

/-- Restriction of tuples of sheaves to the neighbourhoods of the points. -/
def systemTuples.restrict (n : ℕ) :
    OperatorMap (sheafTuples hm X W n) (systemTuples hm X W (n + 1)) :=
  ofSymMon (C := qcohMonoidal hm (spreadPrestack X W (Labels.{u} n)))
    (D := qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin (n + 1)))))
    (isSymMonFunctor_pullback hm (restrictToTuple X W (Labels.{u} n)))

variable {𝒴 : Type*} [Category* 𝒴]

/-- The operators with labels, at both levels. -/
abbrev bothSlots (n : ℕ) : Fin 2 × CommonSlots.{u + 1} (Fin n) ⥤ HeckeActionOperad.{u + 1} :=
  CategoryTheory.Prod.snd (Fin 2) _ ⋙ forget (Fin n)

/-- The functor of a map of labels. -/
abbrev relabelActions (P : 𝒴 ⥤ HeckeActionOperad.{u + 1}) {m n : ℕ} (φ : Fin m → Fin n) :
    BaseChange (bothSlots m) P ⥤ BaseChange (bothSlots n) P :=
  BaseChange.lift _ P (BaseChange.toBase _ _ ⋙ relabelBoth φ)
    (BaseChange.toTotal (bothSlots m) P) fun f => f.isHomLift

/-- Objects over operators with labels, at one level. -/
abbrev levelObjects (P : 𝒴 ⥤ HeckeActionOperad.{u + 1}) (i : Fin 2) (n : ℕ) :
    BaseChange (forget.{u + 1} (Fin n)) P ⥤ BaseChange (bothSlots n) P :=
  BaseChange.lift _ P (BaseChange.toBase _ _ ⋙ Prod.sectR i _)
    (BaseChange.toTotal (forget (Fin n)) P) fun f => f.isHomLift

variable {𝒳 : Type*} [Category* 𝒳]

/-- The colours of objects over operators with labels. -/
abbrev colourObjects {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}}
    {c : 𝒴 ⥤ 𝒳} (hc : KeepsLifts P P' algebraPart c) (n : ℕ) :
    BaseChange (forget.{u + 1} (Fin n)) P ⥤ BaseChange (CommonLabels.forget (Fin n)) P' :=
  BaseChange.lift _ P' (BaseChange.toBase _ _ ⋙ CommonSlots.colours)
    (BaseChange.toTotal (forget (Fin n)) P ⋙ c) fun f => hc.isHomLift f.isHomLift

variable {hm X W} {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P' O)
  (P : 𝒴 ⥤ HeckeActionOperad.{u + 1}) (c : 𝒴 ⥤ 𝒳) {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  (Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1})

/-- The objects of `𝒴` with `n` labels are read as tuples of sheaves on the local systems with `n`
points, at all positions or at the colours alone. -/
structure SystemReading where
  keepsLifts : KeepsLifts P P' algebraPart c
  exists_lift {S T : HeckeActionOperad.{u + 1}} (f : S ⟶ T) {a : 𝒴} (_ : P.obj a = S) :
    ∃ (b : 𝒴) (φ : a ⟶ b), P.IsStronglyCocartesian f φ
  /-- The reading. -/
  read (n : ℕ) : BaseChange (bothSlots n) P ⥤ ℰ n
  read_comp (n : ℕ) : read n ⋙ Z n = BaseChange.toBase _ _ ⋙ (colourPositions (Fin n)).levels
  isUniversalArrow_read {n : ℕ} {x y : BaseChange (bothSlots n) P} (f : x ⟶ y)
    (_ : P.IsStronglyCocartesian ((bothSlots n).map f.base) f.total) :
    IsUniversalArrow (Z n) ((read n).map f)
  /-- The pullback of tuples along a map of labels. -/
  pull {m n : ℕ} (φ : Fin m → Fin n) : OperatorMap (Z m) (Z n)
  relabel_read {m n : ℕ} (φ : Fin m → Fin n) :
    relabelActions P φ ⋙ read n = read m ⋙ (pull φ).functor
  isOperatorCategory (n : ℕ) : IsOperatorCategory (Z n)
  /-- Tuples of sheaves. -/
  sheaf (n : ℕ) : OperatorMap (systemTuples hm X W n) (Z n)
  sheaf_pull {m n : ℕ} (φ : Fin m → Fin n) : (sheaf m).functor ⋙ (pull φ).functor =
    (systemTuples.relabel hm X W φ).functor ⋙ (sheaf n).functor
  bijective_sheaf {n : ℕ} {A B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))} :
    Function.Bijective fun f : A ⟶ B => (colourFunctor (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory n) (sheaf n)).map f
  /-- The restriction of tuples to the neighbourhoods of the points. -/
  restrict (n : ℕ) : OperatorMap (O n) (Z (n + 1))
  restrict_pull {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    (R.pull φ).functor ⋙ (restrict n).functor = (restrict m).functor ⋙ (pull φ).functor
  sheaf_restrict (n : ℕ) : (R.sheaf n).functor ⋙ (restrict n).functor =
    (systemTuples.restrict hm X W n).functor ⋙ (sheaf (n + 1)).functor
  /-- The colours are read as the restrictions of their readings. -/
  colours_read (n : ℕ) : levelObjects P 1 (n + 1) ⋙ read (n + 1) =
    colourObjects keepsLifts (n + 1) ⋙ R.read n ⋙ (restrict n).functor
  /-- A sheaf, as a module. -/
  module (n : ℕ) : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n))) ⥤ 𝒴
  isHomLift_module {n : ℕ} {A B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    (f : A ⟶ B) : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) ((module n).map f)
  module_read (n : ℕ) : BaseChange.lift (forget (Fin n)) P
      ((Functor.const _).obj (moduleAlone n)) (module n) isHomLift_module ⋙ levelObjects P 0 n ⋙
        read n = Functor.Fiber.fiberInclusion ⋙ (sheaf n).functor
  existsUnique {n : ℕ} {A B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    {φ : (module n).obj A ⟶ (module n).obj B}
    (_ : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) φ) : ∃! f, (module n).map f = φ
  exists_iso {n : ℕ} {T : 𝒴} (_ : P.obj T = moduleObject.{u + 1} n) :
    ∃ A, ∃ i : T ≅ (module n).obj A, P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) i.hom

end SatakeTheory.MainEquivalence

end
