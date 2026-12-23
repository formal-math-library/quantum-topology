import Canon.Lemmas.LanglandsTheory.HeckeAction.ColouredTriples
import Canon.Lemmas.LanglandsTheory.HeckeAction.SplitsTuple
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SplitTuples
import Canon.Lemmas.SatakeTheory.HeckeAction.ColourSegal
import Canon.Lemmas.SatakeTheory.HeckeAction.Laws
import Canon.Lemmas.SatakeTheory.HeckeAction.ScalarsMonoidal
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.KeepIsofibration

/-!
# The Hecke action of the sources of a Satake functor

The automorphic family with the sources of a Satake functor as colours is a monoidal
infinity-category over the operad of Hecke actions: its operations are those of the automorphic
family, and an object over a tuple is a tuple of sources, a tuple of scalars and a crystal on
bundles.

## Main results

* `SatakeTheory.isHeckeAction_satakeFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite InfinityCat DerivedGeometry
  LanglandsStatement LanglandsStatement.HeckeActionOperad ClassicalLanglands LanglandsSpectral
  LanglandsTheory

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hC : ∀ e, IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e →
    IsCoCartesianEdge (scalarFamily.proj k) ((globalAutomorphicFamily.keepScalars χ hχ).app _ e))

include hS hG hL hA hC in
/-- **The sources of a Satake functor act** on the crystals on bundles, with the units `U`, if these
lie over one Hecke colour and act as the projection. -/
theorem isHeckeAction_satakeFamily {U : ℕ → (representationFamily X BG) _⦋0⦌ → Prop}
    (hc : ∀ (n : ℕ) (v : (representationFamily X BG) _⦋0⦌), U n v →
      (representationFamily.proj X BG).app _ v = nerveEquiv.symm (heckeObject.{u + 1} n).points)
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U) :
    IsHeckeAction (satakeFamily.proj hχ S) (representationFamily.proj X BG)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U := by
  have hK := globalAutomorphicFamily.keepColours_proj χ hχ
  have hR := isCoCartesianFibration_representationFamily X BG
  have hB := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := innerFibration_keepColours_of_leftFibrations χ hχ hG hL
  have hS' := isLocallyCoCartesianEdge_map_representation hS
  have hiso := isIsofibration_fibreMap_keepColours_of_leftFibrations χ hχ hG hL
  have hK' := isLocallyCoCartesianEdge_keepColours χ hχ
  have hq := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  refine ⟨rfl, rfl, hS.choose,
    fun e he => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hB _).2 (hS' e he),
    satakeFamily_colours_proj hχ hS, ?_, hR, fun f hf => SplitsFibre.of_isOperatorTuple hR
      ((hasSheafTuples_representations X BG).splitsFibre _) hf, hq, fun e he =>
        (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR _).2
          (isLocallyCoCartesianEdge_colour hK hS.choose hA hB hR hK' hS' hiso e he),
    ⟨scalarFamily k, scalarFamily.proj k,
      pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ, rfl,
      isSymmetricMonoidal_scalarFamily k, fun e he => hC _
        (isCoCartesianEdge_fst_colourPullback hK hS.choose hA hB hR hK' hS' hiso e he),
      fun {Y n} f hact hscalars hlabel => ?_⟩, hc, hU⟩
  · have := (hR.of_isPullback (IsPullback.of_hasPullback (representationFamily.proj X BG)
      (nerveMap algebraPart))).1
    have : Quasicategory (pullback (representationFamily.proj X BG)
        (nerveMap algebraPart.{u + 1})) := quasicategory_of_innerFibration (pullback.snd _ _)
    exact (isIsofibration_keepColours hχ hG hL hA).of_isPullback (isPullback_toColours hK hS.choose)
  · obtain ⟨F, hF, h⟩ := exists_isEquivalence_forgettingScalars hχ hG hL hA f hact hscalars hlabel
    obtain ⟨G, hG'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (nerve.edgeMk f)
    have : IsIso (fibreMap (p := representationFamily.proj X BG)
        (q := automorphicFamily.proj k H X) S hS.choose ((nerveMap algebraPart).app (op ⦋0⦌)
          (nerveEquiv.symm (moduleObject.{u + 1} n)))) := by
      rw [show (nerveMap algebraPart).app (op ⦋0⦌) (nerveEquiv.symm (moduleObject.{u + 1} n)) =
        nerveEquiv.symm (moduleObject.{u + 1} n).points from ComposableArrows.ext₀ rfl]
      exact isIso_fibreMap_of_isEmpty_colours hS.choose rfl
    have := (isCoCartesianFibration_scalarFamily k).1
    have : Quasicategory (fibre (scalarFamily.proj k) ((nerveMap scalarPart).app (op ⦋0⦌)
        (nerveEquiv.symm Y)) : SSet.{u + 1}) := quasicategory_fibre _ _
    exact ⟨G, hG', isEquivalence_lift_colourMap_lift_colourPullback hK hS.choose hA hB hR hK' hS'
      hiso hF h hG'⟩

end SatakeTheory
