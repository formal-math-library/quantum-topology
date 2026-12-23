import Canon.LanglandsStatement.HeckeActionOperad.ScalarPart
import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.SatakeTheory.Existence.StrictOnTuples
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure
import Canon.Lemmas.SatakeTheory.Tori.Scalars.BaseReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan
import Canon.Lemmas.SatakeTheory.Tori.Scalars.OutputReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ScalarFibration

/-!
# Representations at base colours restricted to a rational point

Over a base colour with one label the representations are the crystals on the curve.  Restricting
them to a rational point gives complexes, so that the base colours that stand for scalars become
scalars again.

## Main definitions

* `SatakeTheory.basesAtPoint`: the restriction, at any base colours.
* `SatakeTheory.scalarsAtPoint`: the same at those that stand for scalars, with `scalarsAtPoint_proj`.
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- The colours of an operator whose scalars are base colours. -/
abbrev coloursWithBase : HeckeActionOperad.{w} ⥤ FactorisationOperad.{w} :=
  scalarsAsColours ⋙ PlainOperator.colours

/-- The operations of base colours that are read. -/
abbrev BaseOperation : Type (u + 1) :=
  KeptOperation BaseReading.positions.{u + 1}

/-- The operation of the factorisation operad. -/
abbrev BaseOperation.whole : BaseOperation.{u} ⥤ FactorisationOperation.{u + 1} :=
  KeptOperation.toWhole _ ⋙ Operation.along BaseReading.source FactorisationOperad.toFinPtd

lemma BaseOperation.colour_whole (κ : BaseOperation.{u}) :
    FactorisationOperation.colour (whole.obj κ) = FactorisationColour.whole 0 false :=
  κ.tgt.colour_eq κ.root

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The rational point as a tuple over such an operation. -/
def baseTuple (p : BaseOperation.{u} × CommAlgCat.{u} k) :
    OperationTuple X (BaseOperation.whole.obj p.1, p.2) :=
  ⟨fun _ => pointOver x₀ p.2, fun i j h => by
    rw [WithBase.eq_of_base (BaseOperation.colour_whole p.1) i j] at h
    exact absurd (Setoid.refl' _ j) h⟩

/-- These tuples, functorial in the operation and the algebra. -/
def baseTupleFunctor :
    BaseOperation.{u} × CommAlgCat.{u} k ⥤ (operationTupleFunctor X).Elements where
  obj p := ⟨(BaseOperation.whole.obj p.1, p.2), ⟨baseTuple x₀ p⟩⟩
  map f := ⟨(BaseOperation.whole.map f.1, f.2),
    congrArg ULift.up (Subtype.ext (funext fun _ => comp_pointOver x₀ _))⟩

/-- The rational point as a tuple over the operations and the animated algebras. -/
def baseTuples : nerve BaseOperation.{u} ⊗ animatedAlgebras k ⟶ (operationTuples X).left :=
  pullback.lift (nerveMap BaseOperation.whole ▷ animatedAlgebras k)
    (reducedChainsOver k ≫ nerveMap (baseTupleFunctor x₀))
    ((Category.assoc _ _ _).trans (whiskerLeft_comp_eq (c := chainsOver k) _
      (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))).symm

/-- The operation and the algebra of these tuples. -/
theorem baseTuples_hom : baseTuples x₀ ≫ (operationTuples X).hom =
    nerveMap BaseOperation.whole ▷ animatedAlgebras k :=
  pullback.lift_fst _ _ _

/-- There is no neighbourhood over base colours. -/
theorem not_incidence_baseTuples (e : (operationTuples X).left _⦋1⦌)
    (t : (nerve BaseOperation.{u} ⊗ animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (z : (operationIncidence X).left _⦋0⦌) (h₀ : vertexOf e (0 : Fin 2) = (baseTuples x₀).app _ t)
    (h₁ : vertexOf e (1 : Fin 2) = (operationIncidence X).hom.app _ z) : False := by
  refine not_incidence_of_base X e z ?_ h₁
  have h : baseTuples x₀ ≫ operationTuples.toOperation X = fst _ _ ≫ nerveMap BaseOperation.whole :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) (baseTuples_hom x₀)).trans
      (whiskerRight_fst _ _))
  rw [h₀]
  refine (congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 0 =>
    (FactorisationOperation.colour (c.obj 0)).isHecke)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) t)).trans ?_
  exact congrArg FactorisationColour.isHecke (BaseOperation.colour_whole (t.1.obj 0))

variable (W : Prestack k)

/-- The points over the operations of the base colours: the rational point, and nothing else. -/
def basePoints : nerve BaseOperation.{u} ⊗ animatedAlgebras k ⟶ (representationPoints X W).left :=
  (mappingFibration.ofNoSupport (baseTuples x₀) (not_incidence_baseTuples x₀)
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left

/-- They lie over the tuples. -/
theorem basePoints_hom : basePoints x₀ W ≫ (representationPoints X W).hom = baseTuples x₀ :=
  Over.w (mappingFibration.ofNoSupport (baseTuples x₀) (not_incidence_baseTuples x₀)
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj))

/-- They lie over the operations. -/
theorem basePoints_toOperation : basePoints x₀ W ≫ representationPoints.toOperation X W =
    fst _ _ ≫ nerveMap BaseOperation.whole := by
  rw [representationPoints.toOperation, reassoc_of% basePoints_hom, reassoc_of% baseTuples_hom]
  exact whiskerRight_fst _ _

/-- They lie over the algebras. -/
theorem basePoints_toAlgebras : basePoints x₀ W ≫ representationPoints.toAlgebras X W =
    snd _ _ := by
  rw [representationPoints.toAlgebras, reassoc_of% basePoints_hom, reassoc_of% baseTuples_hom]
  exact whiskerRight_snd _ _

variable [CharZero k]

/-- These points with a dg algebra. -/
def baseDGPoints : pullback (nerveMap (KeptOperation.toKept BaseReading.positions.{u + 1}))
      (dgScalarsToOperation k) ⟶ pullback (representationPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift
    (lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _) ≫ basePoints x₀ W)
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (by rw [Category.assoc, basePoints_toAlgebras, lift_snd, Category.assoc, pullback.condition])

omit [CharZero k] in
/-- They lie over the operations of the base colours. -/
theorem baseDGPoints_toOperation :
    baseDGPoints x₀ W ≫ pullback.fst _ _ ≫ representationPoints.toOperation X W =
      pullback.fst _ _ ≫ nerveMap BaseOperation.whole := by
  rw [baseDGPoints, pullback.lift_fst_assoc, Category.assoc, basePoints_toOperation, lift_fst_assoc]

/-- **Representations at base colours restricted to a rational point.** -/
def basesAtPoint :
    pullback (nerveMap BaseReading.source.{u + 1}) (representationFamily.proj X W) ⟶
      scalarFamily k :=
  correspondenceFamily.span BaseReading.positions (moduleFamilyProj k) (baseDGPoints x₀ W)
    (baseDGPoints_toOperation x₀ W) (pullback.lift_snd _ _ _)

variable (X) in
/-- Representations over the operators whose scalars are base colours, with these colours. -/
def toScalarBases : pullback (representationFamily.proj X W) (nerveMap coloursWithBase.{u + 1}) ⟶
    pullback (nerveMap BaseReading.source.{u + 1}) (representationFamily.proj X W) :=
  pullback.lift (pullback.snd _ _ ≫ nerveMap scalarBases) (pullback.fst _ _)
    ((Category.assoc _ _ _).trans pullback.condition.symm)

/-- **Representations at the base colours that stand for scalars, restricted to a rational
point.** -/
def scalarsAtPoint :
    pullback (representationFamily.proj X W) (nerveMap coloursWithBase.{u + 1}) ⟶ scalarFamily k :=
  toScalarBases X W ≫ basesAtPoint x₀ W

omit [CharZero k] in
/-- The restriction lies over the positions that are read. -/
theorem basesAtPoint_proj : basesAtPoint x₀ W ≫ scalarFamily.proj k =
    pullback.fst _ _ ≫ nerveMap BaseReading.target :=
  correspondenceFamily.span_proj _ _ _ _ _

omit [CharZero k] in
/-- The restriction lies over the scalars. -/
theorem scalarsAtPoint_proj : scalarsAtPoint x₀ W ≫ scalarFamily.proj k =
    pullback.snd _ _ ≫ nerveMap scalarPart :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (basesAtPoint_proj x₀ W)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap BaseReading.target)
      (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))))

end SatakeTheory
