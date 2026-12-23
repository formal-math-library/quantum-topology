import Canon.Other.Proofs.AlgebraicGroup.Representation

/-!
# Representations of a power indexed by one element

A power of a group functor indexed by a type with one element has the same representations as the
group functor.
-/

open CategoryTheory

noncomputable section

namespace Canon.AlgebraicRep

universe u

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (ι : Type u)

/-- Evaluation of a power of a group functor at an index. -/
def powerEval (i : ι) : groupFunctorPi k G ι ⟶ G where
  app R := GrpCat.ofHom (Pi.evalMonoidHom (fun _ : ι ↦ G.obj R) i)

/-- The diagonal map into a power of a group functor. -/
def powerDiag : G ⟶ groupFunctorPi k G ι where
  app R := GrpCat.ofHom (MonoidHom.pi fun _ : ι ↦ MonoidHom.id (G.obj R))

/-- Representations of a group functor are those of its power indexed by one element. -/
def powerUniqueEquivalence [Unique ι] : AlgebraicRep G ≌ AlgebraicRep (groupFunctorPi k G ι) :=
  CategoryTheory.Equivalence.mk (restrict (powerEval G ι default)) (restrict (powerDiag G ι))
    (eqToIso (show 𝟭 _ = restrict (powerDiag G ι ≫ powerEval G ι default) from rfl))
    (eqToIso (show restrict (powerEval G ι default ≫ powerDiag G ι) = 𝟭 _ by
      rw [show powerEval G ι default ≫ powerDiag G ι = 𝟙 _ from NatTrans.ext (funext fun R ↦
        GrpCat.hom_ext
            (MonoidHom.ext fun g ↦ funext fun i ↦ congrArg g (Subsingleton.elim default i)))]
      rfl))

end Canon.AlgebraicRep

end
