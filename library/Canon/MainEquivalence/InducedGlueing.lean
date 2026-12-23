import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing

/-!
# Induced bundles of glued bundles

A homomorphism of groups sends a torsor on an open part with a point near its complement to the
induced torsor with the image of the point. The bundles glued from them correspond. If a loop
becomes trivial, the induced bundle does not change when the point is moved by the loop.

## Main definitions

* `ClassicalLanglands.OffPoint.induce`, `ClassicalLanglands.Glueing.induce`: the induced torsors and
  bundles.
* `ClassicalLanglands.OffPoint.toInducedMove`, `ClassicalLanglands.Glueing.toInducedMove`: the
  induced torsors and bundles after a move of the point.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard LanglandsStatement
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k] {J : Type v} [Category.{w} J] {Φ : J ⥤ CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))} {C : DiscFamily Φ X}

section

variable {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G'] (π : G ⟶ G') [IsMonHom π]
  [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- The induced torsor on the open part, with the image of the point. -/
abbrev OffPoint.induce (P : OffPoint G C) : OffPoint G' C where
  algebra := P.algebra
  torsor := inducedAlong π P.torsor
  point := P.point ≫ toInducedAlong π P.torsor
  point_proj := by rw [Category.assoc, toInducedAlong_proj, P.point_proj]

/-- The map of the induced torsors to those after a change of the algebra and a move of the point by
a loop that becomes trivial. -/
def OffPoint.toInducedMove (P : OffPoint G C) {A : J} (f : P.algebra ⟶ A)
    {g : C.meet.obj (op A) ⟶ G} (hg : g ≫ π = 1) : P.induce π ⟶ ((P.push f).move g).induce π where
  map := f
  torsor := inducedMapOver π (P.toPush f).torsor
  point := by
    have h : ((P.push f).move g).point ≫ toInducedAlong π (P.push f).torsor =
        (P.push f).point ≫ toInducedAlong π (P.push f).torsor := by
      show (lift (P.push f).point g ≫ (P.push f).torsor.act) ≫ toInducedAlong π _ = _
      rw [Category.assoc, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, hg]
      exact (inducedAlong π (P.push f).torsor).action.act_one_point _
    refine (congrArg (· ≫ (inducedMapOver π (P.toPush f).torsor).hom) h).trans ?_
    rw [Category.assoc, toInducedAlong_inducedMapOver, reassoc_of% (P.toPush f).point]
    rfl

end

variable {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  (π : hopfGroup k H ⟶ hopfGroup k L) [IsMonHom π] [IsAffineHom (hopfGroup k L).hom]
  [Flat (hopfGroup k L).hom] [LocallyOfFinitePresentation (hopfGroup k L).hom]
  {P : OffPoint (hopfGroup k H) C}

/-- The induced bundle of a glued bundle is glued from the induced torsor. -/
@[simps]
def Glueing.induce (F : Glueing P) : Glueing (P.induce π) where
  torsor := inducedAlong π F.torsor
  off := inducedMapOver π F.off
  frame := F.frame ≫ toInducedAlong π F.torsor
  frame_proj := by rw [Category.assoc, toInducedAlong_proj, F.frame_proj]
  comm := by rw [Category.assoc, toInducedAlong_inducedMapOver, reassoc_of% F.comm]

/-- The map from the induced bundle of a glued bundle to that after a change of the algebra and a
move of the point by a loop that becomes trivial. -/
def Glueing.toInducedMove [Algebra.FiniteType k H] [Algebra.FiniteType k L]
    (E : Glueing P) {A : J} {f : P.algebra ⟶ A} {g : C.meet.obj (op A) ⟶ hopfGroup k H}
    (hg : g ≫ π = 1) (F : Glueing ((P.push f).move g)) :
    (inducedFunctor X π).obj E.toBun ⟶ (inducedFunctor X π).obj F.toBun :=
  (E.induce π).hom (F.induce π) (P.toInducedMove π f hg)

end ClassicalLanglands

end
