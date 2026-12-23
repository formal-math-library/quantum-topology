import Canon.Lemmas.MainEquivalence.Covectors.BaseChange
import Canon.Lemmas.MainEquivalence.Nilpotency.TangentSpan
import Canon.Lemmas.MainEquivalence.Uniformisation.CovectorValues

/-!
# The values of covectors on loops under maps of points

The image of a covector of a glued bundle under a map of the torsors off the point has the images of
its values on loops.

## Main result

* `ClassicalLanglands.Glueing.loopValue_of_isMap`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack HopfAlgebra
open scoped MonObj

namespace ClassicalLanglands.Glueing

open OffPoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [QuasiCompact X.hom] {P Q R : OffPoint (LanglandsStatement.hopfGroup k H) C} {E : Glueing P}
  {F : Glueing Q} {φ : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E.toBun}
  {φ' : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) F.toBun} {m : P ⟶ Q}

variable (g : C.meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H)
  (w : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1)

/-- **The values on loops of the image of a covector** are the images of its values. -/
theorem loopValue_of_isMap (h : φ.IsMap (E.hom F m) φ')
    (w' : C.meet.map (ofDualNumbers Q.algebra).op ≫
      C.meet.map (CommAlgCat.ofHom (dualNumberMap m.map.hom)).op ≫ g = 1) :
    loopValue φ' _ w' = m.map.hom (loopValue φ g w) := by
  let d : dualNumbers P.algebra ⟶ dualNumbers Q.algebra :=
    CommAlgCat.ofHom (dualNumberMap m.map.hom)
  have hd : m.map ≫ toDualNumbers Q.algebra = toDualNumbers P.algebra ≫ d :=
    CommAlgCat.hom_ext (AlgHom.ext fun a =>
      ((dualNumberMap_apply m.map.hom (.inl a)).trans (by simp)).symm)
  have hd' : d ≫ ofDualNumbers Q.algebra = ofDualNumbers P.algebra ≫ m.map :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => (congrArg TrivSqZeroExt.fst
      (dualNumberMap_apply m.map.hom a)).trans (by simp))
  let u : P.push (toDualNumbers P.algebra) ⟶ Q.push (toDualNumbers Q.algebra) :=
    factor (P.toPush _) (m ≫ Q.toPush _) d hd
  have hu : u ≫ Q.ofConstant = P.ofConstant ≫ m := hom_ext_of_factor (P.toPush _) hd' (by
    rw [toPush_ofConstant_assoc]
    refine (comp_factor_assoc _ _ _ _ _).trans ?_
    rw [Category.assoc, toPush_ofConstant, Category.comp_id])
  let G := (nonempty ((P.push (toDualNumbers P.algebra)).move g)).some
  let G' := (nonempty ((Q.push (toDualNumbers Q.algebra)).move (C.meet.map d.op ≫ g))).some
  have hu' : moveHom u rfl ≫ moveTo Q.ofConstant w' = moveTo P.ofConstant w ≫ m :=
    OffPoint.Hom.ext (congrArg (·.map) hu) (congrArg (·.torsor.hom) hu)
  have hG : G.hom G' (moveHom u rfl) ≫ G'.hom F (moveTo Q.ofConstant w') =
      G.hom E (moveTo P.ofConstant w) ≫ E.hom F m :=
    (hom_comp _ _ _ _ _).trans ((congrArg _ hu').trans (hom_comp _ _ _ _ _).symm)
  refine Eq.trans ?_ (h (G.hom E (moveTo P.ofConstant w)) (dualVector P.algebra))
  exact (φ'.toFun_eq hG fun a => ((congrArg TrivSqZeroExt.snd
    (dualNumberMap_apply m.map.hom a)).trans (by simp; rfl)).symm).symm

end ClassicalLanglands.Glueing

end
