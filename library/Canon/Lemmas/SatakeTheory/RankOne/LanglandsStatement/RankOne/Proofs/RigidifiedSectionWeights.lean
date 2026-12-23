import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.DiscreteCoverings
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Multiplication
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.Proofs.FirstClauses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DegreeWeight
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.LocalSystemsSplit
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The weight of a Poincaré bundle at every rigidified local system

Over an algebraically closed field every torsor of `pt/G` is trivial, so in the rigidification
splitting of the local systems of a commutative group the copy of `pt/G` over a rigidified local
system is evaluated by the identity at every rational point of the curve. Hence at every
rigidified local system the part of degree `d` of a Poincaré bundle pairs with the weight `d`.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open Opposite SSet DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat
  InfinityCat.pathFibreProduct InfinityCat.Operators

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement
open _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

variable [IsSmoothProjectiveCurve X.hom]

omit [IsSmoothProjectiveCurve X.hom] in
/-- A family of local systems at a constant point of the curve is its value at the section. -/
theorem points_lift_toPoint_universalLocalSystem {W : Prestack k} (h : W ⟶
    LanglandsStatement.localSystems X Z)
    (x : Prestack.point k ⟶ schemeDeRham X) :
    Prestack.Hom.points (Prestack.prod.lift h (Prestack.toPoint W ≫ x) ≫
      (ObjectProperty.homMk (universalLocalSystem X Z) :
        Prestack.prod (LanglandsStatement.localSystems X Z) (schemeDeRham X) ⟶ Z)) =
      (h.hom ≫ mappingFibration.evalSection x.hom Z.obj).left := by
  refine Eq.trans ?_ ((mappingFibration.comp_evalSection_left x.hom h.hom).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ (universalLocalSystem X Z).left) (pullback.hom_ext ?_ ?_)
  · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ h.hom.left) (pullback.lift_fst _ _ _)).trans (Category.id_comp _))))).symm
  · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm

end SatakeTheory.RankOne.LanglandsStatement

end
