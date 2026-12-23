import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ConstantColours

/-!
# Constant sheaves on the curve

A complex of vector spaces gives a constant sheaf on the curve.  So a tuple of complexes gives a
tuple of sheaves over base colours with one label, with all operations between them.

## Main definitions

* `SatakeTheory.constantTuples`: the constant sheaves as sheaves on tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry SSet
  InfinityCat CartesianMonoidalCategory LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- All positions of a tuple of scalars are base colours. -/
def constantEmbedding : PositionEmbedding constantColours.{u} (𝟭 FinPtd.{u})
    FactorisationOperad.toFinPtd where
  toFun _ := id
  strictMono _ := strictMono_id
  map_eq_some f p b := ⟨fun h => ⟨p, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The operation of scalars and the dg algebra of a tuple of points of the curve. -/
def constantPoints : pullback (nerveMap (KeptOperation.toKept constantEmbedding.{u + 1}))
    (pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫ operationTuples.toOperation X) ⟶
      pullback (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) (toAnimated k) :=
  pullback.lift
    (lift (pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole constantEmbedding))
      (pullback.snd _ _ ≫ pullback.fst _ _ ≫ operationTuples.toAlgebras X))
    (pullback.snd _ _ ≫ pullback.snd _ _)
    ((lift_snd _ _).trans ((congrArg (pullback.snd _ _ ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm))

lemma constantPoints_toOperation : constantPoints X ≫ pullback.fst _ _ ≫ fst _ _ =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole constantEmbedding) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) (pullback.lift_fst _ _ _)).trans
    (lift_fst _ _))

/-- **Constant sheaves on tuples**, among all of them. -/
def constantSheaves [CharZero k] : scalarFamily k ⟶
    sheafFamily (operationTuples.toOperation X) (operationTuples.toAlgebras X) :=
  correspondenceFamily.keep constantEmbedding (moduleFamilyProj k) (constantPoints X)
    (constantPoints_toOperation X) (pullback.lift_snd _ _ _)

/-- **Constant sheaves on the curve** over base colours with one label. -/
def constantTuples [CharZero k] [IsProper X.hom] : scalarFamily k ⟶ tupleSheaves X :=
  Subcomplex.lift (constantSheaves X) (range_le_fullSubcomplex _ fun _ _ => rfl)

lemma constantTuples_ι [CharZero k] [IsProper X.hom] :
    constantTuples X ≫ (tupleSheaves X).ι = constantSheaves X :=
  Subcomplex.lift_ι _ _

end SatakeTheory
