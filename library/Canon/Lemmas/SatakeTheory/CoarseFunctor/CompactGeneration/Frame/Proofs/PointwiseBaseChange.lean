import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.BaseChange
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SmoothBaseChangeDeRham

/-!
# Base change of universal arrows of crystals

The de Rham prestacks of a pushout of algebras form a strict pullback of spaces of dg points.  So
if pushforward of crystals along `A → A'` exists pointwise, an arrow of crystals universal to
inverse image along any map `A → C` stays universal after the change of base to `A'`, whatever the
crystals are.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.isKeptUniversal_deRhamSpec_of_pointwise`.
-/

universe u

open CategoryTheory Limits Opposite InfinityCat AlgebraicGeometry

noncomputable section

namespace SatakeTheory.CoarseFunctor.Frame

open DerivedGeometry DerivedGeometry.Prestack

section

variable {k : Type u} [CommRing k] {A A' C C' : CommAlgCat.{u} k} {f : A ⟶ A'} {g : A ⟶ C}
  {i : A' ⟶ C'} {j : C ⟶ C'}

/-- The functors of points of a pushout of algebras form a pullback. -/
theorem isPullback_schemePoints (hP : IsPushout f g i j) :
    IsPullback ((algSpec (CommRingCat.of k) ⋙ Scheme.schemePoints (CommRingCat.of k)).map i.op)
      ((algSpec (CommRingCat.of k) ⋙ Scheme.schemePoints (CommRingCat.of k)).map j.op)
      ((algSpec (CommRingCat.of k) ⋙ Scheme.schemePoints (CommRingCat.of k)).map f.op)
      ((algSpec (CommRingCat.of k) ⋙ Scheme.schemePoints (CommRingCat.of k)).map g.op) :=
  have := preservesLimitsOfSize_algSpec.{0, 0, u} (R := CommRingCat.of k)
  (((hP.op.map (algSpec (CommRingCat.of k))).map yoneda).map
    ((Functor.whiskeringLeft _ _ _).obj (algSpec (CommRingCat.of k)).rightOp)).flip

/-- Maps of de Rham prestacks of functors of points are left fibrations. -/
theorem leftFibrations_points_functorDeRham {G H : CommAlgCat.{u} k ⥤ Type u} (α : H ⟶ G) :
    SSet.leftFibrations (Hom.points ((functorDeRham k).map α)) :=
  (isDiscreteLeftFibration_functorDeRham G).leftFibrations_of_comp (Hom.points_proj _)
    ((functorDeRham k).obj H).property

end

variable {k : Type u} [Field k] [CharZero k] {A A' C C' : CommAlgCat.{u} k} {f : A ⟶ A'}
  {g : A ⟶ C} {i : A' ⟶ C'} {j : C ⟶ C'}

/-- **Universal arrows of crystals are kept by changes of base with pointwise pushforward.** -/
theorem isKeptUniversal_deRhamSpec_of_pointwise (hP : IsPushout f g i j)
    (hf : HasPointwisePushforward ((deRhamSpec k).map f.op))
    (hsq : (deRhamSpec k).map j.op ≫ (deRhamSpec k).map g.op =
      (deRhamSpec k).map i.op ≫ (deRhamSpec k).map f.op)
    {M : qcohHo.obj (op ((deRhamSpec k).obj (op C)))}
    {N : qcohHo.obj (op ((deRhamSpec k).obj (op A)))}
    {η : M ⟶ (sheafPullback ((deRhamSpec k).map g.op)).obj N}
    (hη : (sheafPullback ((deRhamSpec k).map g.op)).IsUniversalArrowTo η) :
    IsKeptUniversal hsq η := by
  have := quasicategory_dgAlgebra k
  have hg : SSet.leftFibrations (Hom.points ((deRhamSpec k).map g.op)) :=
    leftFibrations_points_functorDeRham _
  exact LanglandsTheory.isUniversalArrowTo_push_of_pointwise hf (leftFibrations_dgPointsMap _ hg)
    (isPullback_dgPointsMap_of_points (isPullback_functorDeRham (isPullback_schemePoints hP))
      hsq.symm) hsq.symm hη

end SatakeTheory.CoarseFunctor.Frame
