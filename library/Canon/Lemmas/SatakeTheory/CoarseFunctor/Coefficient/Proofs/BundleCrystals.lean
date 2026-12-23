import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BundleObjects
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.LabelChange

/-!
# Half-twisted crystals on bundles with tuples of points

Half-twisted crystals on bundles pull back to bundles with a tuple of points.  These pullbacks are
objects of the family of crystals with Hecke operators, and maps of labels carry them to each other.

## Main results

* `SatakeTheory.CoarseFunctor.carries_halfTwistedFst`: transport along maps of labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Among all crystals the pullback to a product is the pullback. -/
theorem halfTwistedFst_ι {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k}
    (L : StackLine W) (T : ClassicalPrestack k) :
    halfTwistedFst L T ≫ (halfTwistedProd L T).ι = (halfTwisted L).ι ≫
      ClassicalPrestack.dmodPullback
        (ClassicalPrestack.fiberProductFst (squareRootGerbe L).toFinal T.toFinal) :=
  Subcomplex.lift_ι _ _

/-- **Half-twisted crystals on bundles with tuples of points** are carried along maps of labels. -/
theorem carries_halfTwistedFst {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {m n : ℕ}
    (f : HeckeActionOperad.moduleObject.{u + 1} m ⟶ HeckeActionOperad.moduleObject n) :
    Carries (globalAutomorphicFamily.proj χ hχ) f
      (halfTwistedFst L (pointsStack X (ULift.{u} (Fin m))) ≫ crystalsToFibre hG m)
      (halfTwistedFst L (pointsStack X (ULift.{u} (Fin n))) ≫ crystalsToFibre hG n) := by
  refine carries_crystalsToFibre hG hA f ((congrArg₂ AreNaturallyEquivalent ?_
    (halfTwistedFst_ι L _)).mpr (areNaturallyEquivalent_refl _))
  rw [reassoc_of% halfTwistedFst_ι, ← dmodPullback_comp_eq]
  rfl

end SatakeTheory.CoarseFunctor

end
