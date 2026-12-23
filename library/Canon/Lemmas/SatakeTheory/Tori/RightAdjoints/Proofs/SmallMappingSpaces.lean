import Canon.LanglandsStatement.Hecke.Twist
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TuplesPresentable
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.DescendedPoints
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SchemePresentable

/-!
# Half-twisted crystals on bundles with a tuple of points have small mapping spaces

Roots of a line on the stack of bundles of a connected reductive group on a curve and tuples of
points of the curve descend to subalgebras of finite type, so crystals on their product have small
mapping spaces, and so do the half-twisted ones.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `SatakeTheory.hasSmallFillers_halfTwistedProd`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- Tuples of points of a separated scheme locally of finite type descend. -/
theorem hasDescent_pointsStack (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] (ι : Type u) [Finite ι] (y : (pointsStack X ι).obj)
    (hy : IsReduced ((pointsStack X ι).p.obj y)) : HasDescent (pointsStack X ι) y :=
  have : IsReduced y.1 := hy
  .ofFunctor y.2 (let ⟨S, s, hs⟩ := exists_tuple_descends X y.1 y.2; ⟨S, s, funext hs⟩)
    (injective_pointsStack_map X ι y.1)

variable [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- Roots of a line on the stack of bundles of a reductive group descend. -/
theorem hasDescent_squareRootGerbe (hG : HopfAlgebra.IsReductive k (A := H))
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (L : StackLine (bunStack X (hopfGroup k H))) (P : (squareRootGerbe L).obj) :
    HasDescent (squareRootGerbe L) P :=
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  { exists_point := P.exists_descended (BunG.exists_descend_bunStack X hG P.point)
    exists_pair := P.exists_descended_pair fun φ ψ ha hc _ _ =>
      BunPoint.exists_descended_pair φ ψ ha hc
    eq_of_comp_eq := SquareRootPoint.eq_of_comp_eq BunPoint.eq_of_comp_eq }

/-- **Half-twisted crystals on bundles with a tuple of points have small mapping spaces.** -/
theorem hasSmallFillers_halfTwistedProd (hG : HopfAlgebra.IsReductive k (A := H))
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (L : StackLine (bunStack X (hopfGroup k H))) (ι : Type u) [Finite ι] :
    HasSmallFillers.{u} (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  refine HasSmallFillers.fullSubcomplex (ClassicalPrestack.hasSmallFillers_qcoh_deRham _
    (fun R => ?_) fun S _ hy => ReducedPoints.isContractible_conePoints_pointsProjection _
      (fun z hz => ?_) (ReducedPoints.sliceTarget S) hy) _
  · have := essentiallySmall_fiber_bunStack (X := X) (H := H) R
    have := essentiallySmall_fiber_squareRootGerbe L R
    have := essentiallySmall_fiber_ofFunctor
      ((algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X ι) R
    exact essentiallySmall_fiber_prod R
  · exact (HasDescent.prod (hasDescent_squareRootGerbe hG L _) (hasDescent_pointsStack X ι _
      (z.base_eq ▸ hz))).isFiltered

end SatakeTheory

end
