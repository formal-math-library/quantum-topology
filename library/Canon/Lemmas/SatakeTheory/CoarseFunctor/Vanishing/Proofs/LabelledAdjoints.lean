import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ProductPresentable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.AdjointGeneration

/-!
# Colours act by left adjoints

One colour over the tuples of points acts on half-twisted crystals on the bundles with a tuple of
points.  The action preserves small colimits, so it has a right adjoint.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.preservesSmallColimits_of_isAction`
* `SatakeTheory.CoarseFunctor.isLeftAdjoint_map_halfTwistedProd`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral DerivedGeometry.Prestack
  SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m n : ℕ} {K : SSet.{u + 1}}
  {y a : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1})}

/-- **The action of one colour preserves small colimits**, at any labels. -/
theorem preservesSmallColimits_of_isAction [Quasicategory K] (hH : HopfAlgebra.IsReductive k H)
    (hy : SSet.PreservesSmallColimits.{u} y) {e : Fin (m + 1) → Fin (n + 1)}
    {C : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (ha : IsAction χ hχ e (SSet.const C ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (y ≫ crystalsToFibre hG (n + 1)) (a ≫ crystalsToFibre hG (n + 1))) :
    SSet.PreservesSmallColimits.{u} a := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hE := isEquivalence_crystalsToFibre (hχ := hχ) hG (n + 1)
  obtain ⟨_, _, -⟩ := id hE
  rw [const_comp] at ha
  obtain ⟨g, hg, hga⟩ := ha
  exact preservesSmallColimits_of_comp_isEquivalence hE (preservesSmallColimits_of_constantColour
    hL hG hA (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG
      (ComposableArrows.mk₁ (colourAction m e)) (tuplePosition.{u} (n + 1)))
    (PresentableObj.preservesSmallColimits_comp hy hE.preservesSmallColimits) hg hga)

/-- **Functors to half-twisted crystals that preserve small colimits have right adjoints.** -/
theorem isLeftAdjoint_map_halfTwistedProd (hH : HopfAlgebra.IsReductive k H)
    (hK : IsStableCategory K) {hK₀ : Quasicategory K} (hK' : InfinityCat.IsPresentable.{u} K)
    (ha : SSet.PreservesSmallColimits.{u} a) :
    (StableHomotopy.map hK (isStableCategory_halfTwistedProd L _) a).IsLeftAdjoint := by
  obtain ⟨_, hP⟩ := exists_isPresentable_halfTwistedProd hH L (Labels.{u} n)
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects (C := ⟨K, hK₀⟩)
    (D := ⟨halfTwistedProd L (pointsStack X (Labels.{u} n)), inferInstance⟩)
    (ObjectProperty.homMk a) (exists_isStronglyFinal_overObjects hK'
      (hasSmallFillers_of_locallySmall hP.2.1) a ((preservesSmallColimits_iff _).1 ha))
  exact ⟨_, ⟨adj.homotopyCategoryAdjunction⟩⟩

end SatakeTheory.CoarseFunctor

end
